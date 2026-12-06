module

public import ProofProject.GeneralMinimalSupportRigidity
public import ProofProject.ThreeStepContinuity
public import ProofProject.ThreeStepLimitLocalization
public import ProofProject.TwoStepThreeConvergence

@[expose] public section


/-!
# Restart-three convergence on a four-node face

On the minimal regular support of four distinct nodes, the limiting cubic
orthogonality equations and limiting energy determine all squared weights.
The finite signed-support argument then turns asymptotic regularity into
convergence.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hasAtMostThreeActiveSpectralValues_of_activeIndices_card_le_three
    (lam u : ι → ℝ) (hcard : (activeIndices u).card ≤ 3) :
    HasAtMostThreeActiveSpectralValues lam u := by
  classical
  let A := activeIndices u
  change A.card ≤ 3 at hcard
  by_cases hA : A.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hA
    let T := A.erase i₀
    have hTcard : T.card ≤ 2 := by
      rw [show T.card = A.card - 1 by
        exact Finset.card_erase_of_mem hi₀]
      omega
    by_cases hT : T.Nonempty
    · obtain ⟨i₁, hi₁⟩ := hT
      let U := T.erase i₁
      have hUcard : U.card ≤ 1 := by
        rw [show U.card = T.card - 1 by
          exact Finset.card_erase_of_mem hi₁]
        omega
      letI : Nonempty ι := ⟨i₀⟩
      obtain ⟨i₂, hUsub⟩ :=
        Finset.card_le_one_iff_subset_singleton.mp hUcard
      refine ⟨lam i₀, lam i₁, lam i₂, ?_⟩
      intro i hi
      by_cases hiEq₀ : i = i₀
      · exact Or.inl (congrArg lam hiEq₀)
      · have hiT : i ∈ T := by
          simpa [T, A, hiEq₀] using (mem_activeIndices.mpr hi)
        by_cases hiEq₁ : i = i₁
        · exact Or.inr (Or.inl (congrArg lam hiEq₁))
        · right
          right
          have hiU : i ∈ U := by simpa [U, hiEq₁] using hiT
          exact congrArg lam (Finset.mem_singleton.mp (hUsub hiU))
    · refine ⟨lam i₀, lam i₀, lam i₀, ?_⟩
      intro i hi
      by_cases hiEq : i = i₀
      · exact Or.inl (congrArg lam hiEq)
      · have hiT : i ∈ T := by
          simpa [T, A, hiEq] using (mem_activeIndices.mpr hi)
        exact False.elim (hT ⟨i, hiT⟩)
  · refine ⟨0, 0, 0, ?_⟩
    intro i hi
    exact False.elim (hA ⟨i, mem_activeIndices.mpr hi⟩)

/-- Two even cluster points on the same four-node support have the same
squared coordinates. -/
theorem threeStepOrbit_evenCluster_four_support_weight_rigid
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hHpos : 0 < H)
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (nhds cEven))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {u v : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u))
    (hv : Tendsto (fun n ↦ y (2 * ψ n)) atTop (nhds v))
    (hsupp : activeIndices u = activeIndices v)
    (hcard : (activeIndices u).card = 4) :
    spectralWeight u = spectralWeight v := by
  let φe : ℕ → ℕ := fun n ↦ 2 * φ n
  let ψe : ℕ → ℕ := fun n ↦ 2 * ψ n
  have hφe : StrictMono φe := hφ.const_mul (by omega)
  have hψe : StrictMono ψe := hψ.const_mul (by omega)
  have huunit : ∑ i, u i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦
      isThreeStepSpectralBlock_source_unit (hblock (φe n))) hu
  have hvunit : ∑ i, v i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦
      isThreeStepSpectralBlock_source_unit (hblock (ψe n))) hv
  have hunot : ¬ HasAtMostThreeActiveSpectralValues lam u :=
    threeStepOrbit_cluster_not_atMostThree hblock hφe hu
  have hvnot : ¬ HasAtMostThreeActiveSpectralValues lam v :=
    threeStepOrbit_cluster_not_atMostThree hblock hψe hv
  have hudet : (finiteMomentGram 3 lam (spectralWeight u)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_not_atMostThree huunit hunot
  have hvdet : (finiteMomentGram 3 lam (spectralWeight v)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_not_atMostThree hvunit hvnot
  have hcuLim : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * φ n))) atTop
      (nhds (threeStepCoefficients lam u)) := by
    simpa [threeStepCoefficients, Function.comp_def] using
      ((continuousAt_generalMonicCoefficients_spectralWeight 3 lam hudet).tendsto.comp hu)
  have hcvLim : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * ψ n))) atTop
      (nhds (threeStepCoefficients lam v)) := by
    simpa [threeStepCoefficients, Function.comp_def] using
      ((continuousAt_generalMonicCoefficients_spectralWeight 3 lam hvdet).tendsto.comp hv)
  have hcu : threeStepCoefficients lam u = cEven :=
    tendsto_nhds_unique hcuLim (hcEven.comp hφ.tendsto_atTop)
  have hcv : threeStepCoefficients lam v = cEven :=
    tendsto_nhds_unique hcvLim (hcEven.comp hψ.tendsto_atTop)
  have huH : threeStepEnergy lam u = H := by
    exact tendsto_nhds_unique (tendsto_threeStepEnergy hu lam hudet)
      (by simpa [threeStepOrbitEnergy, φe, Function.comp_def] using
        hH.comp hφe.tendsto_atTop)
  have hvH : threeStepEnergy lam v = H := by
    exact tendsto_nhds_unique (tendsto_threeStepEnergy hv lam hvdet)
      (by simpa [threeStepOrbitEnergy, ψe, Function.comp_def] using
        hH.comp hψe.tendsto_atTop)
  have hcu' :
      generalMonicCoefficients 3 lam (spectralWeight u) = cEven := by
    simpa [threeStepCoefficients] using hcu
  have hcv' :
      generalMonicCoefficients 3 lam (spectralWeight v) = cEven := by
    simpa [threeStepCoefficients] using hcv
  have huorth : ∀ j : Fin 3,
      ∑ i, spectralWeight u i * threeStepLimitEval cEven (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    have hj :=
      generalMonicCoefficients_orthogonal 3 lam (spectralWeight u) hudet j
    rw [hcu'] at hj
    simpa [threeStepLimitEval] using hj
  have hvorth : ∀ j : Fin 3,
      ∑ i, spectralWeight v i * threeStepLimitEval cEven (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    have hj :=
      generalMonicCoefficients_orthogonal 3 lam (spectralWeight v) hvdet j
    rw [hcv'] at hj
    simpa [threeStepLimitEval] using hj
  have huenergy :
      ∑ i, spectralWeight u i * threeStepLimitEval cEven (lam i) ^ 2 = H := by
    unfold threeStepEnergy cubicMonicEnergy at huH
    rw [hcu] at huH
    simpa [threeStepLimitEval] using huH
  have hvenergy :
      ∑ i, spectralWeight v i * threeStepLimitEval cEven (lam i) ^ 2 = H := by
    unfold threeStepEnergy cubicMonicEnergy at hvH
    rw [hcv] at hvH
    simpa [threeStepLimitEval] using hvH
  have hnonzero : ∀ i ∈ activeIndices u,
      threeStepLimitEval cEven (lam i) ≠ 0 := by
    intro i hi hzero
    have hui : u i ≠ 0 := mem_activeIndices.mp hi
    have hq : Tendsto
        (fun n ↦ threeStepBlockProduct lam (y (φe n))
          (y (φe n + 1)) (lam i)) atTop
        (nhds (threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i))) := by
      simpa [φe, Function.comp_def] using
        (hqEven (lam i)).comp hφ.tendsto_atTop
    have hprod := threeStepOrbit_cluster_active_twoBlockProduct_eq_energy
      hblock hHpos hH hφe.tendsto_atTop hu i hui hq
    rw [hzero, zero_mul] at hprod
    linarith
  apply cubicMonic_four_support_weight_rigidity hlam hcard
    (fun i hi ↦ spectralWeight_eq_zero_of_not_mem_activeIndices hi)
    (fun i hi ↦ by
      apply spectralWeight_eq_zero_of_not_mem_activeIndices
      simpa [hsupp] using hi)
    cEven H huorth hvorth huenergy hvenergy hnonzero

theorem threeStepOrbit_evenClusterSet_finite_of_four_support
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hfour : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ι → ℝ},
      Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u) →
      (activeIndices u).card = 4) :
    (sequentialClusterSet (fun n ↦ y (2 * n))).Finite := by
  obtain ⟨cEven, cOdd, H, hHpos, hcEven, -, hH, hqEven, -⟩ :=
    threeStepOrbit_exists_limit_factors hblock
  apply Set.Finite.of_finite_image
    (f := signedSupportCode)
    (Set.toFinite (signedSupportCode ''
      sequentialClusterSet (fun n ↦ y (2 * n))))
  intro u hu v hv hcode
  obtain ⟨φ, hφ, huLim⟩ := hu
  obtain ⟨ψ, hψ, hvLim⟩ := hv
  have huLim' : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u) := by
    simpa [Function.comp_def] using huLim
  have hvLim' : Tendsto (fun n ↦ y (2 * ψ n)) atTop (nhds v) := by
    simpa [Function.comp_def] using hvLim
  have hsupp : activeIndices u = activeIndices v := congrArg Prod.fst hcode
  have hsq : spectralWeight u = spectralWeight v :=
    threeStepOrbit_evenCluster_four_support_weight_rigid hlam hblock
      hHpos hcEven hH hqEven hφ hψ huLim' hvLim' hsupp
      (hfour hφ huLim')
  exact eq_of_sq_eq_of_signedSupportCode_eq hsq hcode

theorem threeStepOrbit_even_tendsto_of_four_support
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hfour : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ι → ℝ},
      Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u) →
      (activeIndices u).card = 4) :
    ∃ u : ι → ℝ, Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) := by
  let z : ℕ → ι → ℝ := fun n ↦ y (2 * n)
  have hzunit : ∀ n, ∑ i, z n i ^ 2 = 1 := by
    intro n
    exact isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have hdiff : Tendsto (fun n ↦ z (n + 1) - z n) atTop (nhds 0) := by
    have ht := (threeStepOrbit_sameParity_difference_tendsto_zero hblock).comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
    simpa [z, Pi.sub_apply, Nat.mul_add, Nat.add_assoc,
      Function.comp_def] using ht
  have hstep : Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop
      (nhds 0) := by
    have hn := (continuous_norm.tendsto 0).comp hdiff
    simpa [dist_eq_norm, Function.comp_def] using hn
  exact unitSequence_tendsto_of_finite_clusterSet hzunit hstep
    (threeStepOrbit_evenClusterSet_finite_of_four_support hlam hblock hfour)

theorem threeStepOrbit_even_odd_tendsto_of_four_support
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hfour : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ι → ℝ},
      Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u) →
      (activeIndices u).card = 4) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨cEven, cOdd, H, hHpos, hcEven, -, hH, -, -⟩ :=
    threeStepOrbit_exists_limit_factors hblock
  obtain ⟨u, hu⟩ := threeStepOrbit_even_tendsto_of_four_support
    hlam hblock hfour
  let v : ι → ℝ := fun i ↦
    -(threeStepLimitEval cEven (lam i) * u i) / Real.sqrt H
  have hv : Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
    apply tendsto_pi_nhds.2
    intro i
    have heval : Tendsto (fun n ↦ threeStepEval lam (y (2 * n)) (lam i))
        atTop (nhds (threeStepLimitEval cEven (lam i))) := by
      simpa [threeStepEval] using
        tendsto_threeStepLimitEval_of_coefficients hcEven (lam i)
    have henergy : Tendsto (fun n ↦ threeStepEnergy lam (y (2 * n)))
        atTop (nhds H) := by
      simpa [threeStepOrbitEnergy, Function.comp_def] using hH.comp
        ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
    have ht := (heval.mul (tendsto_pi_nhds.1 hu i)).neg.div
      ((Real.continuous_sqrt.tendsto H).comp henergy)
      (Real.sqrt_pos.2 hHpos).ne'
    apply ht.congr'
    filter_upwards [] with n
    symm
    simpa [v] using isThreeStepSpectralBlock_eq (hblock (2 * n)) i
  exact ⟨u, v, hu, hv⟩

/-- A restart-three orbit confined to at most four injectively indexed nodes
converges on both parities. -/
theorem threeStepOrbit_even_odd_tendsto_of_support_subset_card_le_four
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hScard : S.card ≤ 4)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hout : ∀ k i, i ∉ S → spectralWeight (y k) i = 0) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  apply threeStepOrbit_even_odd_tendsto_of_four_support hlam hblock
  intro φ hφ u hu
  have huSub : activeIndices u ⊆ S := by
    intro i hi
    by_contra hiS
    have hweightLimit : Tendsto
        (fun n ↦ spectralWeight (y (2 * φ n)) i) atTop
        (nhds (spectralWeight u i)) :=
      (tendsto_pi_nhds.1 hu i).pow 2
    have hweightZero : Tendsto
        (fun n ↦ spectralWeight (y (2 * φ n)) i) atTop (nhds 0) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n ↦ (hout (2 * φ n) i hiS).symm
    have huiWeight : spectralWeight u i = 0 :=
      tendsto_nhds_unique hweightLimit hweightZero
    have hui : u i ≠ 0 := mem_activeIndices.mp hi
    exact hui (sq_eq_zero_iff.mp (by simpa [spectralWeight] using huiWeight))
  have hle4 : (activeIndices u).card ≤ 4 :=
    (Finset.card_le_card huSub).trans hScard
  have φe : StrictMono (fun n ↦ 2 * φ n) := hφ.const_mul (by omega)
  have hnot : ¬ HasAtMostThreeActiveSpectralValues lam u :=
    threeStepOrbit_cluster_not_atMostThree hblock φe hu
  have hnle3 : ¬ (activeIndices u).card ≤ 3 := by
    intro hle3
    exact hnot
      (hasAtMostThreeActiveSpectralValues_of_activeIndices_card_le_three
        lam u hle3)
  omega

end

end ProofProject
