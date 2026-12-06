module

public import ProofProject.TwoStepContinuity

@[expose] public section


/-!
# Two-cycle equation at restart-two omega limits
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem tendsto_zero_of_sum_sq_tendsto_zero {z : ℕ → ι → ℝ}
    (hsum : Tendsto (fun k ↦ ∑ i, z k i ^ 2) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  apply tendsto_pi_nhds.2
  intro i
  have hsq : Tendsto (fun k ↦ z k i ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ sq_nonneg (z k i))
    · intro k
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z k j)) (Finset.mem_univ i)
    · exact hsum
  have habs : Tendsto (fun k ↦ |z k i|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    change Tendsto (fun k ↦ Real.sqrt (z k i ^ 2)) atTop
      (𝓝 (Real.sqrt 0)) at hsqrt
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

theorem twoStepOrbit_cluster_is_twoCycle
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {yStar : ι → ℝ}
    (hyStar : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 yStar)) :
    let zStar := twoStepSignedMap lam yStar
    Tendsto (fun k ↦ y (φ k + 1)) atTop (𝓝 zStar) ∧
      twoStepSignedMap lam zStar = yStar := by
  have hynot := twoStepOrbit_cluster_not_atMostTwo hblock hφ hyStar
  have hyunit : ∑ i, yStar i ^ 2 = 1 := by
    apply sum_sq_eq_one_of_tendsto (z := fun k ↦ y (φ k))
    · intro k
      exact (hblock (φ k)).1
    · exact hyStar
  have hydet := twoMomentDet_ne_zero_of_not_atMostTwo hyunit hynot
  have hyenergy := twoMonicEnergy_pos_of_not_atMostTwo hyunit hynot
  let zStar := twoStepSignedMap lam yStar
  have hzlim : Tendsto (fun k ↦ y (φ k + 1)) atTop (𝓝 zStar) := by
    have hm := tendsto_twoStepSignedMap hyStar lam hydet hyenergy
    apply hm.congr'
    filter_upwards [] with k
    symm
    exact isTwoStepSpectralBlock_eq_signedMap (hblock (φ k))
  have hφone : StrictMono (fun k ↦ φ k + 1) :=
    (strictMono_id.add_const 1).comp hφ
  have hznot : ¬ HasAtMostTwoActiveSpectralValues lam zStar :=
    twoStepOrbit_cluster_not_atMostTwo hblock hφone hzlim
  have hzunit : ∑ i, zStar i ^ 2 = 1 := by
    apply sum_sq_eq_one_of_tendsto (z := fun k ↦ y (φ k + 1))
    · intro k
      exact isTwoStepSpectralBlock_unit (hblock (φ k))
    · exact hzlim
  have hzdet := twoMomentDet_ne_zero_of_not_atMostTwo hzunit hznot
  have hzenergy := twoMonicEnergy_pos_of_not_atMostTwo hzunit hznot
  have htwoMap : Tendsto (fun k ↦ twoStepSignedMap lam (y (φ k + 1))) atTop
      (𝓝 (twoStepSignedMap lam zStar)) :=
    tendsto_twoStepSignedMap hzlim lam hzdet hzenergy
  have htwoActual : Tendsto (fun k ↦ y (φ k + 2)) atTop
      (𝓝 (twoStepSignedMap lam zStar)) := by
    apply htwoMap.congr'
    filter_upwards [] with k
    have heq := isTwoStepSpectralBlock_eq_signedMap (hblock (φ k + 1))
    simpa [Nat.add_assoc] using heq.symm
  have hdiffsq : Tendsto
      (fun k ↦ ∑ i, (y (φ k + 2) i - y (φ k) i) ^ 2) atTop (𝓝 0) := by
    have ht :=
      (twoStepOrbit_sameParity_sqDistance_tendsto_zero hblock).comp hφ.tendsto_atTop
    change Tendsto
      (fun k ↦ ∑ i, (y (φ k + 2) i - y (φ k) i) ^ 2) atTop (𝓝 0) at ht
    exact ht
  have hdiff : Tendsto (fun k ↦ y (φ k + 2) - y (φ k)) atTop (𝓝 0) := by
    apply tendsto_zero_of_sum_sq_tendsto_zero
    simpa [Pi.sub_apply] using hdiffsq
  have htwoStar : Tendsto (fun k ↦ y (φ k + 2)) atTop (𝓝 yStar) := by
    have hadd := hdiff.add hyStar
    convert hadd using 1 <;> simp [sub_add_cancel]
  refine ⟨hzlim, ?_⟩
  exact tendsto_nhds_unique htwoActual htwoStar

def twoMonicPolynomial (lam w : ι → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C (twoMonicLinearCoeff lam w) * Polynomial.X +
    Polynomial.C (twoMonicConstantCoeff lam w)

@[simp]
theorem twoMonicPolynomial_eval (lam w : ι → ℝ) (t : ℝ) :
    (twoMonicPolynomial lam w).eval t = twoMonicEval lam w t := by
  simp [twoMonicPolynomial, twoMonicEval]

theorem twoMonicPolynomial_isMonicOfDegree (lam w : ι → ℝ) :
    Polynomial.IsMonicOfDegree (twoMonicPolynomial lam w) 2 := by
  exact Polynomial.isMonicOfDegree_add_add_two _ _

def twoCycleRootPolynomial (lam y z : ι → ℝ) : Polynomial ℝ :=
  twoMonicPolynomial lam (spectralWeight y) *
      twoMonicPolynomial lam (spectralWeight z) -
    Polynomial.C
      (Real.sqrt (twoMonicEnergy lam (spectralWeight y)) *
        Real.sqrt (twoMonicEnergy lam (spectralWeight z)))

theorem twoCycleRootPolynomial_isMonicOfDegree (lam y z : ι → ℝ) :
    Polynomial.IsMonicOfDegree (twoCycleRootPolynomial lam y z) 4 := by
  unfold twoCycleRootPolynomial
  apply (twoMonicPolynomial_isMonicOfDegree lam (spectralWeight y) |>.mul
    (twoMonicPolynomial_isMonicOfDegree lam (spectralWeight z))).sub
  rw [Polynomial.natDegree_C]
  norm_num

theorem twoCycle_product_eq_on_active {lam y : ι → ℝ}
    (hyunit : ∑ i, y i ^ 2 = 1)
    (hynot : ¬ HasAtMostTwoActiveSpectralValues lam y)
    (hcycle : twoStepSignedMap lam (twoStepSignedMap lam y) = y)
    {i : ι} (hi : y i ≠ 0) :
    let z := twoStepSignedMap lam y
    twoMonicEval lam (spectralWeight y) (lam i) *
        twoMonicEval lam (spectralWeight z) (lam i) =
      Real.sqrt (twoMonicEnergy lam (spectralWeight y)) *
        Real.sqrt (twoMonicEnergy lam (spectralWeight z)) := by
  have hyH := twoMonicEnergy_pos_of_not_atMostTwo hyunit hynot
  let z := twoStepSignedMap lam y
  have hzunit : ∑ j, z j ^ 2 = 1 := by
    unfold z twoStepSignedMap
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    have hnum :
        (∑ j, (twoMonicEval lam (spectralWeight y) (lam j) * y j) ^ 2) =
          twoMonicEnergy lam (spectralWeight y) := by
      unfold twoMonicEnergy
      apply Finset.sum_congr rfl
      intro j _
      unfold spectralWeight
      ring
    rw [hnum, Real.sq_sqrt hyH.le]
    exact div_self hyH.ne'
  have hznot : ¬ HasAtMostTwoActiveSpectralValues lam z := by
    intro hzsmall
    apply hynot
    rcases hzsmall with ⟨a, b, hab⟩
    refine ⟨a, b, ?_⟩
    intro j hj
    have hzj : z j ≠ 0 := by
      intro hz0
      have hcj := congrFun hcycle j
      change twoStepSignedMap lam z j = y j at hcj
      have hzmap : twoStepSignedMap lam z j = 0 := by
        simp [twoStepSignedMap, hz0]
      rw [hzmap] at hcj
      exact hj hcj.symm
    exact hab j hzj
  have hzH := twoMonicEnergy_pos_of_not_atMostTwo hzunit hznot
  have hzcoord : z i =
      twoMonicEval lam (spectralWeight y) (lam i) * y i /
        Real.sqrt (twoMonicEnergy lam (spectralWeight y)) := rfl
  have hycoord := congrFun hcycle i
  change twoMonicEval lam (spectralWeight z) (lam i) * z i /
      Real.sqrt (twoMonicEnergy lam (spectralWeight z)) = y i at hycoord
  rw [hzcoord] at hycoord
  have hysqrt := (Real.sqrt_pos.2 hyH).ne'
  have hzsqrt := (Real.sqrt_pos.2 hzH).ne'
  field_simp [hysqrt, hzsqrt] at hycoord
  simpa [z, mul_comm] using hycoord

def activeSpectralValues (lam y : ι → ℝ) : Finset ℝ :=
  (Finset.univ.filter fun i ↦ y i ≠ 0).image lam

theorem twoCycle_activeSpectralValues_card_le_four {lam y : ι → ℝ}
    (hyunit : ∑ i, y i ^ 2 = 1)
    (hynot : ¬ HasAtMostTwoActiveSpectralValues lam y)
    (hcycle : twoStepSignedMap lam (twoStepSignedMap lam y) = y) :
    (activeSpectralValues lam y).card ≤ 4 := by
  let z := twoStepSignedMap lam y
  let p := twoCycleRootPolynomial lam y z
  have hpdeg : p.natDegree = 4 :=
    (twoCycleRootPolynomial_isMonicOfDegree lam y z).natDegree_eq
  have hpne : p ≠ 0 :=
    (twoCycleRootPolynomial_isMonicOfDegree lam y z).monic.ne_zero
  have hsubset : activeSpectralValues lam y ⊆ p.roots.toFinset := by
    intro t ht
    rw [activeSpectralValues, Finset.mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hyi : y i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne]
    unfold Polynomial.IsRoot p twoCycleRootPolynomial
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      twoMonicPolynomial_eval]
    exact sub_eq_zero.mpr
      (twoCycle_product_eq_on_active hyunit hynot hcycle hyi)
  calc
    (activeSpectralValues lam y).card ≤ p.roots.toFinset.card :=
      Finset.card_le_card hsubset
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ = 4 := hpdeg

end

end ProofProject
