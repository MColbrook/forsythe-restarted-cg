module

public import ProofProject.TwoStepExternalMass
public import ProofProject.FourNodeRetractedConvergence
public import ProofProject.FourNodeWeightReconstruction

@[expose] public section


/-!
# Restart-two convergence in the four-cluster branch

The true orbit is shifted once so that all weights outside the resonant
four-node face have one geometric envelope.  Its normalized face retraction
is a regular geometric pseudo-orbit.  The retracted parameter converges by the
orientation theorem, the weights are reconstructed from the limiting
quadratic and energy, and geometric closeness transfers convergence back to
the true orbit.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1800000

/-- A restart-two orbit with an even cluster point supported at exactly four
injectively indexed nodes converges on both parities. -/
theorem twoStepOrbit_even_odd_tendsto_of_four_cluster
    {lam : ι → ℝ} (hlamPos : ∀ i, 0 < lam i)
    (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {uStar : ι → ℝ}
    (huStar : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds uStar))
    (hcard : (activeIndices uStar).card = 4) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let S := activeIndices uStar
  have hS : S.card = 4 := by simpa [S] using hcard
  obtain ⟨aE, bE, aO, bO, hq, haE, hbE, haO, hbO⟩ :=
    twoStepOrbit_twoBlockProduct_tendsto hblock
  obtain ⟨h, hh, hH⟩ := twoStepOrbit_exists_energy_limit hblock
  have hprod : ∀ i ∈ S,
      twoStepLimitEval aE bE (lam i) *
        twoStepLimitEval aO bO (lam i) = h := by
    have hres := twoStepOrbit_evenCluster_active_resonant
      hblock hq hH hφ huStar
    intro i hi
    have hui : uStar i ≠ 0 := by
      rw [← mem_activeIndices]
      simpa [S] using hi
    have hiValue : lam i ∈ activeSpectralValues lam uStar := by
      rw [activeSpectralValues, Finset.mem_image]
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩, rfl⟩
    have hiRes := hres hiValue
    rw [twoStepResonantValues, Finset.mem_image] at hiRes
    obtain ⟨j, hj, hji⟩ := hiRes
    have hjEq := (Finset.mem_filter.mp hj).2
    simpa [hji] using hjEq
  have hcomplete := fourNode_complete_resonant_support hlam hS hprod
  obtain ⟨theta, C, N₀, hthetaPos, htheta1, hC, hout⟩ :=
    twoStepOrbit_external_even_mass_geometric
      hlam hS hblock hq haE hbE haO hbO hh hH hprod hcomplete
      hφ huStar (by rfl : activeIndices uStar = S)
  let z : ℕ → ι → ℝ := fun k ↦ y (2 * N₀ + k)
  have hzblock : ∀ k, IsTwoStepSpectralBlock lam (z k) (z (k + 1)) := by
    intro k
    simpa [z, Nat.add_assoc] using hblock (2 * N₀ + k)
  have hzout (n : ℕ) :
      weightOutsideMass S (spectralWeight (z (2 * n))) ≤ C * theta ^ n := by
    have hn := hout n
    simpa [z, weightOutsideMass, spectralWeightOutsideMass,
      Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
  obtain ⟨delta, energy, N₁, D, hdelta, henergy, hD,
      hwTail, hvTail, hGvTail, hclose, hpseudo⟩ :=
    exists_twoStepOrbit_retracted_geometric_regular_tail
      hzblock hC hthetaPos.le htheta1 hzout
  let wTail : ℕ → ι → ℝ := fun n ↦
    spectralWeight (z (2 * (N₁ + n)))
  let vTail : ℕ → ι → ℝ := fun n ↦ faceRetraction S (wTail n)
  change ∀ n, wTail n ∈ twoStepTransitionCompact lam delta energy at hwTail
  change ∀ n, vTail n ∈ twoStepTransitionCompact lam delta energy at hvTail
  change ∀ n, twoStepWeightReturn lam (vTail n) ∈
    twoStepTransitionCompact lam delta energy at hGvTail
  change ∀ n, dist (vTail n) (wTail n) ≤ 2 * C * theta ^ n at hclose
  change ∀ n, dist (vTail (n + 1))
    (twoStepWeightReturn lam (vTail n)) ≤ D * theta ^ n at hpseudo
  let M : ℕ := N₀ + N₁
  have haW : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (wTail n)) atTop (nhds aE) := by
    have ht := haE.comp (tendsto_add_atTop_nat M)
    simpa [wTail, z, M, Function.comp_def, Nat.mul_add, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using ht
  have hbW : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (wTail n)) atTop (nhds bE) := by
    have ht := hbE.comp (tendsto_add_atTop_nat M)
    simpa [wTail, z, M, Function.comp_def, Nat.mul_add, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using ht
  have hcurrentW : Tendsto
      (fun n ↦ twoMonicCoefficients lam (wTail n))
      atTop (nhds (aE, bE)) := by
    simpa [twoMonicCoefficients] using haW.prodMk_nhds hbW
  have haMapW : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (twoStepWeightMap lam (wTail n)))
      atTop (nhds aO) := by
    have ht := haO.comp (tendsto_add_atTop_nat M)
    have ht' : Tendsto
        (fun n ↦ twoMonicLinearCoeff lam
          (spectralWeight (z (2 * (N₁ + n) + 1))))
        atTop (nhds aO) := by
      simpa [z, M, Function.comp_def, Nat.mul_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ht
    apply ht'.congr'
    exact Eventually.of_forall fun n ↦ by
      simpa [wTail] using congrArg (twoMonicLinearCoeff lam)
        (spectralWeight_eq_twoStepWeightMap (hzblock (2 * (N₁ + n))))
  have hbMapW : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (twoStepWeightMap lam (wTail n)))
      atTop (nhds bO) := by
    have ht := hbO.comp (tendsto_add_atTop_nat M)
    have ht' : Tendsto
        (fun n ↦ twoMonicConstantCoeff lam
          (spectralWeight (z (2 * (N₁ + n) + 1))))
        atTop (nhds bO) := by
      simpa [z, M, Function.comp_def, Nat.mul_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ht
    apply ht'.congr'
    exact Eventually.of_forall fun n ↦ by
      simpa [wTail] using congrArg (twoMonicConstantCoeff lam)
        (spectralWeight_eq_twoStepWeightMap (hzblock (2 * (N₁ + n))))
  have hmappedW : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightMap lam (wTail n)))
      atTop (nhds (aO, bO)) := by
    simpa [twoMonicCoefficients] using haMapW.prodMk_nhds hbMapW
  obtain ⟨hcurrentV, hmappedV⟩ :=
    twoMonicCoefficients_tendsto_current_and_map_of_geometric_close
      hdelta henergy (by positivity : 0 ≤ 2 * C) hthetaPos.le htheta1
      hwTail hvTail (fun n ↦ by simpa [dist_comm] using hclose n)
      hcurrentW hmappedW
  have hcurrentVShift : Tendsto
      (fun n ↦ twoMonicCoefficients lam (vTail (n + 1)))
      atTop (nhds (aE, bE)) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hcurrentV.comp (tendsto_add_atTop_nat 1)
  have hreturnedV : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightReturn lam (vTail n)))
      atTop (nhds (aE, bE)) :=
    twoMonicCoefficients_tendsto_of_geometric_close_on_regularCompact
      hdelta hD hthetaPos.le htheta1
      (fun n ↦ (hvTail (n + 1)).1) (fun n ↦ (hGvTail n).1)
      hpseudo hcurrentVShift
  obtain ⟨alpha, halpha⟩ := fourNode_retracted_geometric_alpha_tendsto
    hlamPos hlam hS hdelta henergy hD hthetaPos.le htheta1
    hvTail hGvTail (fun n ↦ faceRetraction_supported S (wTail n))
    hpseudo hh hprod hcurrentV hmappedV hreturnedV
  have henergyW : Tendsto (fun n ↦ twoMonicEnergy lam (wTail n))
      atTop (nhds h) := by
    change Tendsto (fun n ↦ twoStepOrbitEnergy lam y
      (2 * N₀ + 2 * (N₁ + n))) atTop (nhds h)
    have hindex : StrictMono (fun n : ℕ ↦ 2 * N₀ + 2 * (N₁ + n)) := by
      intro m n hmn
      change 2 * N₀ + 2 * (N₁ + m) < 2 * N₀ + 2 * (N₁ + n)
      have h₁ : N₁ + m < N₁ + n := by omega
      have h₂ : 2 * (N₁ + m) < 2 * (N₁ + n) := by omega
      omega
    exact hH.comp hindex.tendsto_atTop
  have henergyV : Tendsto (fun n ↦ twoMonicEnergy lam (vTail n))
      atTop (nhds h) :=
    twoMonicEnergy_tendsto_of_geometric_close_on_regularCompact
      hdelta (by positivity : 0 ≤ 2 * C) hthetaPos.le htheta1
      (fun n ↦ (hwTail n).1) (fun n ↦ (hvTail n).1)
      (fun n ↦ by simpa [dist_comm] using hclose n) henergyW
  have hnode (i : ι) (hi : i ∈ S) :
      twoStepLimitEval aE bE (lam i) ≠ 0 := by
    intro hz
    have hp := hprod i hi
    rw [hz, zero_mul] at hp
    linarith
  have hvWeight : Tendsto vTail atTop
      (nhds (reconstructedFourNodeWeight lam S alpha h aE bE)) :=
    tendsto_supported_fourNodeWeight_of_alpha_coefficients_energy
      hlam hS (fun n ↦ faceRetraction_supported S (wTail n))
      (fun n ↦ twoStepRegularCompact_det_ne hdelta (hvTail n).1)
      (fun n ↦ twoStepRegularCompact_energy_ne henergy (hvTail n).1)
      halpha hcurrentV henergyV hnode
  have hpow : Tendsto (fun n : ℕ ↦ theta ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hthetaPos.le htheta1
  have hdist : Tendsto (fun n ↦ dist (vTail n) (wTail n))
      atTop (nhds 0) := by
    apply squeeze_zero (fun n ↦ dist_nonneg) hclose
    simpa [mul_assoc] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 2 * C) atTop
        (nhds (2 * C))).mul hpow
  have hwWeight : Tendsto wTail atTop
      (nhds (reconstructedFourNodeWeight lam S alpha h aE bE)) :=
    hvWeight.congr_dist hdist
  have hzEvenWeight : Tendsto
      (fun n ↦ spectralWeight (z (2 * n))) atTop
      (nhds (reconstructedFourNodeWeight lam S alpha h aE bE)) := by
    apply (tendsto_add_atTop_iff_nat N₁).mp
    simpa [wTail, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hwWeight
  obtain ⟨uz, vz, huz, hvz⟩ :=
    twoStepOrbit_even_odd_tendsto_of_weight_tendsto hzblock hzEvenWeight
  refine ⟨uz, vz, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat N₀).mp
    simpa [z, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using huz
  · apply (tendsto_add_atTop_iff_nat N₀).mp
    simpa [z, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hvz

end

end ProofProject
