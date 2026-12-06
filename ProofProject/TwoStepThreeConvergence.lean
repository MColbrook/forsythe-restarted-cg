module

public import ProofProject.AsymptoticFinite

@[expose] public section


/-!
# Convergence in the three-node omega alternative
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite combinatorial data which, together with squared-weight rigidity,
separates signed cluster states. -/
def signedSupportCode (u : ι → ℝ) : Finset ι × (ι → Bool) :=
  (activeIndices u, fun i ↦ decide (0 ≤ u i))

theorem activeSpectralValues_card_eq_activeIndices_card
    {lam u : ι → ℝ} (hlam : Function.Injective lam) :
    (activeSpectralValues lam u).card = (activeIndices u).card := by
  unfold activeSpectralValues activeIndices
  exact Finset.card_image_of_injective _ hlam

theorem hasAtMostTwoActiveSpectralValues_of_activeIndices_card_le_two
    (lam u : ι → ℝ) (hcard : (activeIndices u).card ≤ 2) :
    HasAtMostTwoActiveSpectralValues lam u := by
  classical
  by_cases hS : (activeIndices u).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    letI : Nonempty ι := ⟨i₀⟩
    let T := (activeIndices u).erase i₀
    have hTcard : T.card ≤ 1 := by
      rw [show T.card = (activeIndices u).card - 1 by
        exact Finset.card_erase_of_mem hi₀]
      omega
    obtain ⟨i₁, hTsub⟩ := Finset.card_le_one_iff_subset_singleton.mp hTcard
    refine ⟨lam i₀, lam i₁, fun i hi ↦ ?_⟩
    by_cases hii : i = i₀
    · exact Or.inl (congrArg lam hii)
    · right
      have hiS : i ∈ activeIndices u := mem_activeIndices.mpr hi
      have hiT : i ∈ T := by simpa [T, hii] using hiS
      exact congrArg lam (Finset.mem_singleton.mp (hTsub hiT))
  · refine ⟨0, 0, fun i hi ↦ ?_⟩
    exact False.elim (hS ⟨i, mem_activeIndices.mpr hi⟩)

theorem eq_of_sq_eq_of_signedSupportCode_eq {u v : ι → ℝ}
    (hsq : spectralWeight u = spectralWeight v)
    (hcode : signedSupportCode u = signedSupportCode v) : u = v := by
  funext i
  have hsqi := congrFun hsq i
  have hsign := congrFun (congrArg Prod.snd hcode) i
  dsimp [spectralWeight, signedSupportCode] at hsqi hsign
  by_cases hu : 0 ≤ u i <;> by_cases hv : 0 ≤ v i
  · nlinarith [sq_nonneg (u i - v i), sq_nonneg (u i + v i)]
  · simp [hu, hv] at hsign
  · simp [hu, hv] at hsign
  · have hu' : u i < 0 := lt_of_not_ge hu
    have hv' : v i < 0 := lt_of_not_ge hv
    nlinarith [sq_nonneg (u i - v i), sq_nonneg (u i + v i)]

theorem twoStepOrbit_evenClusterSet_finite_of_three_support
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hthree : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ι → ℝ},
      Tendsto (fun n ↦ y (2 * φ n)) atTop (𝓝 u) →
      (activeIndices u).card = 3) :
    (sequentialClusterSet (fun n ↦ y (2 * n))).Finite := by
  obtain ⟨aE, bE, aO, bO, hq, haE, hbE, haO, hbO⟩ :=
    twoStepOrbit_twoBlockProduct_tendsto hblock
  obtain ⟨h, hh, hH⟩ := twoStepOrbit_exists_energy_limit hblock
  apply Set.Finite.of_finite_image
    (f := signedSupportCode)
    (Set.toFinite (signedSupportCode ''
      sequentialClusterSet (fun n ↦ y (2 * n))))
  intro u hu v hv hcode
  obtain ⟨φ, hφ, huLim⟩ := hu
  obtain ⟨ψ, hψ, hvLim⟩ := hv
  have huLim' : Tendsto (fun n ↦ y (2 * φ n)) atTop (𝓝 u) := by
    simpa [Function.comp_def] using huLim
  have hvLim' : Tendsto (fun n ↦ y (2 * ψ n)) atTop (𝓝 v) := by
    simpa [Function.comp_def] using hvLim
  have hsupp : activeIndices u = activeIndices v := congrArg Prod.fst hcode
  have hsq : spectralWeight u = spectralWeight v :=
    twoStepOrbit_evenCluster_three_support_weight_rigid hlam hblock
      haE hbE hH hφ hψ huLim' hvLim' hsupp (hthree hφ huLim')
  exact eq_of_sq_eq_of_signedSupportCode_eq hsq hcode

theorem twoStepOrbit_even_tendsto_of_three_support
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hthree : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ι → ℝ},
      Tendsto (fun n ↦ y (2 * φ n)) atTop (𝓝 u) →
      (activeIndices u).card = 3) :
    ∃ u : ι → ℝ, Tendsto (fun n ↦ y (2 * n)) atTop (𝓝 u) := by
  let z : ℕ → ι → ℝ := fun n ↦ y (2 * n)
  have hzunit : ∀ n, ∑ i, z n i ^ 2 = 1 := by
    intro n
    exact (hblock (2 * n)).1
  have hdiffsq : Tendsto
      (fun n ↦ ∑ i, (z (n + 1) i - z n i) ^ 2) atTop (𝓝 0) := by
    have ht := (twoStepOrbit_sameParity_sqDistance_tendsto_zero hblock).comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
    simpa [z, Function.comp_def, Nat.mul_add, Nat.add_assoc] using ht
  have hdiff : Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 0) := by
    apply tendsto_zero_of_sum_sq_tendsto_zero
    simpa [Pi.sub_apply] using hdiffsq
  have hstep : Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop (𝓝 0) := by
    have hn := (continuous_norm.tendsto 0).comp hdiff
    simpa [dist_eq_norm, Function.comp_def] using hn
  exact unitSequence_tendsto_of_finite_clusterSet hzunit hstep
    (twoStepOrbit_evenClusterSet_finite_of_three_support hlam hblock hthree)

theorem twoStepOrbit_even_odd_tendsto_of_three_support
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hthree : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ι → ℝ},
      Tendsto (fun n ↦ y (2 * φ n)) atTop (𝓝 u) →
      (activeIndices u).card = 3) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 v) := by
  obtain ⟨u, hu⟩ := twoStepOrbit_even_tendsto_of_three_support hlam hblock hthree
  let φe : ℕ → ℕ := fun n ↦ 2 * n
  have hφe : StrictMono φe := strictMono_id.const_mul (by omega)
  have huunit : ∑ i, u i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ (hblock (φe n)).1) hu
  have hunot : ¬ HasAtMostTwoActiveSpectralValues lam u :=
    twoStepOrbit_cluster_not_atMostTwo hblock hφe hu
  have hudet : twoMomentDet lam (spectralWeight u) ≠ 0 :=
    twoMomentDet_ne_zero_of_not_atMostTwo huunit hunot
  have huenergy : 0 < twoMonicEnergy lam (spectralWeight u) :=
    twoMonicEnergy_pos_of_not_atMostTwo huunit hunot
  let v := twoStepSignedMap lam u
  have hv : Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 v) := by
    have hm := tendsto_twoStepSignedMap hu lam hudet huenergy
    apply hm.congr'
    filter_upwards [] with n
    symm
    simpa [v] using isTwoStepSpectralBlock_eq_signedMap (hblock (2 * n))
  exact ⟨u, v, hu, hv⟩

/-- The three-node alternative, phrased by exclusion of a four-node even
cluster state. -/
theorem twoStepOrbit_even_odd_tendsto_of_no_four_cluster
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hnoFour : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ι → ℝ},
      Tendsto (fun n ↦ y (2 * φ n)) atTop (𝓝 u) →
      (activeIndices u).card ≠ 4) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 v) := by
  apply twoStepOrbit_even_odd_tendsto_of_three_support hlam hblock
  intro φ hφ u hu
  let φe : ℕ → ℕ := fun n ↦ 2 * φ n
  have hφe : StrictMono φe := hφ.const_mul (by omega)
  obtain ⟨_, hcycle⟩ := twoStepOrbit_cluster_is_twoCycle hblock hφe hu
  have huunit : ∑ i, u i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ (hblock (φe n)).1) hu
  have hunot : ¬ HasAtMostTwoActiveSpectralValues lam u :=
    twoStepOrbit_cluster_not_atMostTwo hblock hφe hu
  have hle4values : (activeSpectralValues lam u).card ≤ 4 :=
    twoCycle_activeSpectralValues_card_le_four huunit hunot hcycle
  have hle4 : (activeIndices u).card ≤ 4 := by
    rw [← activeSpectralValues_card_eq_activeIndices_card hlam]
    exact hle4values
  have hnle2 : ¬ (activeIndices u).card ≤ 2 := by
    intro hle2
    exact hunot
      (hasAtMostTwoActiveSpectralValues_of_activeIndices_card_le_two lam u hle2)
  have hne4 := hnoFour hφ hu
  omega

end

end ProofProject
