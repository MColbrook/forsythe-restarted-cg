module

public import ProofProject.TwoStepExternalVanishing

@[expose] public section


/-!
# Rigidity of signed measures on at most three distinct nodes
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem three_point_moments_zero
    {lam x : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 3)
    (hxout : ∀ i ∉ S, x i = 0)
    (hmom : ∀ j : Fin 3, ∑ i, x i * lam i ^ (j : ℕ) = 0) :
    x = 0 := by
  let e : Fin 3 ≃ S := Fintype.equivOfCardEq (by simpa [hS])
  let nodes : Fin 3 → ℝ := fun j ↦ lam (e j)
  let coeff : Fin 3 → ℝ := fun j ↦ x (e j)
  have hnodes : Function.Injective nodes := by
    intro p q hpq
    exact e.injective (Subtype.ext (hlam hpq))
  have hcoeff : coeff = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hnodes
    intro j
    calc
      ∑ k : Fin 3, coeff k * nodes k ^ (j : ℕ) =
          ∑ u : S, x u * lam u ^ (j : ℕ) := by
        simpa [coeff, nodes] using
          e.sum_comp (fun u : S ↦ x u * lam u ^ (j : ℕ))
      _ = ∑ i ∈ S, x i * lam i ^ (j : ℕ) := by
        symm
        exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
      _ = ∑ i, x i * lam i ^ (j : ℕ) := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        rw [hxout i hi, zero_mul]
      _ = 0 := hmom j
  funext i
  by_cases hi : i ∈ S
  · let u : S := ⟨i, hi⟩
    let j : Fin 3 := e.symm u
    have hj := congrFun hcoeff j
    change x (e j) = 0 at hj
    simpa [j, u] using hj
  · exact hxout i hi

theorem three_point_weight_rigidity
    {lam w v : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 3)
    (hwout : ∀ i ∉ S, w i = 0) (hvout : ∀ i ∉ S, v i = 0)
    (a b h : ℝ)
    (horthw0 : ∑ i, w i * twoStepLimitEval a b (lam i) = 0)
    (horthw1 : ∑ i, w i * twoStepLimitEval a b (lam i) * lam i = 0)
    (horthv0 : ∑ i, v i * twoStepLimitEval a b (lam i) = 0)
    (horthv1 : ∑ i, v i * twoStepLimitEval a b (lam i) * lam i = 0)
    (henergyw : ∑ i, w i * twoStepLimitEval a b (lam i) ^ 2 = h)
    (henergyv : ∑ i, v i * twoStepLimitEval a b (lam i) ^ 2 = h)
    (hnonzero : ∀ i ∈ S, twoStepLimitEval a b (lam i) ≠ 0) :
    w = v := by
  let d : ι → ℝ := fun i ↦
    (w i - v i) * twoStepLimitEval a b (lam i)
  have hdout : ∀ i ∉ S, d i = 0 := by
    intro i hi
    simp [d, hwout i hi, hvout i hi]
  have hm0 : ∑ i, d i * lam i ^ 0 = 0 := by
    calc
      ∑ i, d i * lam i ^ 0 =
          (∑ i, w i * twoStepLimitEval a b (lam i)) -
            ∑ i, v i * twoStepLimitEval a b (lam i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [pow_zero, mul_one, d]
        ring
      _ = 0 := by rw [horthw0, horthv0]; ring
  have hm1 : ∑ i, d i * lam i ^ 1 = 0 := by
    calc
      ∑ i, d i * lam i ^ 1 =
          (∑ i, w i * twoStepLimitEval a b (lam i) * lam i) -
            ∑ i, v i * twoStepLimitEval a b (lam i) * lam i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [pow_one, d]
        ring
      _ = 0 := by rw [horthw1, horthv1]; ring
  have hmP : ∑ i, d i * twoStepLimitEval a b (lam i) = 0 := by
    calc
      ∑ i, d i * twoStepLimitEval a b (lam i) =
          (∑ i, w i * twoStepLimitEval a b (lam i) ^ 2) -
            ∑ i, v i * twoStepLimitEval a b (lam i) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [d]
        ring
      _ = 0 := by rw [henergyw, henergyv]; ring
  have hm2 : ∑ i, d i * lam i ^ 2 = 0 := by
    have hm0' : ∑ i, d i = 0 := by simpa using hm0
    have hm1' : ∑ i, d i * lam i = 0 := by simpa using hm1
    have hexpand :
        (∑ i, d i * twoStepLimitEval a b (lam i)) =
          (∑ i, d i * lam i ^ 2) + a * (∑ i, d i * lam i) + b * (∑ i, d i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold twoStepLimitEval
      ring
    rw [hexpand, hm0', hm1'] at hmP
    simpa using hmP
  have hd : d = 0 := three_point_moments_zero hlam hS hdout (fun j ↦ by
    fin_cases j
    · exact hm0
    · exact hm1
    · exact hm2)
  funext i
  by_cases hi : i ∈ S
  · have hdi := congrFun hd i
    change (w i - v i) * twoStepLimitEval a b (lam i) = 0 at hdi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdi).resolve_right (hnonzero i hi))
  · rw [hwout i hi, hvout i hi]

end

end ProofProject
