module

public import ProofProject.GeneralMonic

@[expose] public section


/-!
# Rigidity on the minimal regular support

For a monic degree-`r` orthogonal polynomial, its `r` orthogonality moments
and its squared norm determine the weights on any fixed support of `r+1`
distinct nodes.  This is the common minimal-face argument for restart lengths
two and three.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem four_point_moments_zero
    {lam x : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hxout : ∀ i ∉ S, x i = 0)
    (hmom : ∀ j : Fin 4, ∑ i, x i * lam i ^ (j : ℕ) = 0) :
    x = 0 := by
  let e : Fin 4 ≃ S := Fintype.equivOfCardEq (by simpa [hS])
  let nodes : Fin 4 → ℝ := fun j ↦ lam (e j)
  let coeff : Fin 4 → ℝ := fun j ↦ x (e j)
  have hnodes : Function.Injective nodes := by
    intro p q hpq
    exact e.injective (Subtype.ext (hlam hpq))
  have hcoeff : coeff = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hnodes
    intro j
    calc
      ∑ k : Fin 4, coeff k * nodes k ^ (j : ℕ) =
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
    let j : Fin 4 := e.symm u
    have hj := congrFun hcoeff j
    change x (e j) = 0 at hj
    simpa [j, u] using hj
  · exact hxout i hi

theorem cubicMonic_four_support_weight_rigidity
    {lam w v : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hwout : ∀ i ∉ S, w i = 0) (hvout : ∀ i ∉ S, v i = 0)
    (a : Fin 3 → ℝ) (H : ℝ)
    (horthw : ∀ j : Fin 3,
      ∑ i, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (horthv : ∀ j : Fin 3,
      ∑ i, v i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (henergyw :
      ∑ i, w i * generalMonicEval 3 a (lam i) ^ 2 = H)
    (henergyv :
      ∑ i, v i * generalMonicEval 3 a (lam i) ^ 2 = H)
    (hnonzero : ∀ i ∈ S, generalMonicEval 3 a (lam i) ≠ 0) :
    w = v := by
  let d : ι → ℝ := fun i ↦
    (w i - v i) * generalMonicEval 3 a (lam i)
  have hdout : ∀ i ∉ S, d i = 0 := by
    intro i hi
    simp [d, hwout i hi, hvout i hi]
  have hmomLower (j : Fin 3) :
      ∑ i, d i * lam i ^ (j : ℕ) = 0 := by
    calc
      ∑ i, d i * lam i ^ (j : ℕ) =
          (∑ i, w i * generalMonicEval 3 a (lam i) *
            lam i ^ (j : ℕ)) -
          ∑ i, v i * generalMonicEval 3 a (lam i) *
            lam i ^ (j : ℕ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring
      _ = 0 := by rw [horthw j, horthv j]; ring
  have hlower : ∑ i, d i * lowerPolynomialEval a (lam i) = 0 := by
    unfold lowerPolynomialEval
    calc
      (∑ i, d i * ∑ j, a j * lam i ^ (j : ℕ)) =
          ∑ i, ∑ j, d i * (a j * lam i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ j, ∑ i, d i * (a j * lam i ^ (j : ℕ)) :=
        Finset.sum_comm
      _ = ∑ j, a j * (∑ i, d i * lam i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hmomLower j, mul_zero]
  have hmonic : ∑ i, d i * generalMonicEval 3 a (lam i) = 0 := by
    calc
      ∑ i, d i * generalMonicEval 3 a (lam i) =
          (∑ i, w i * generalMonicEval 3 a (lam i) ^ 2) -
          ∑ i, v i * generalMonicEval 3 a (lam i) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring
      _ = 0 := by rw [henergyw, henergyv]; ring
  have hmomTop : ∑ i, d i * lam i ^ 3 = 0 := by
    have hexpand :
        (∑ i, d i * generalMonicEval 3 a (lam i)) =
          (∑ i, d i * lam i ^ 3) +
            ∑ i, d i * lowerPolynomialEval a (lam i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold generalMonicEval
      ring
    rw [hexpand, hlower, add_zero] at hmonic
    exact hmonic
  have hmomAll (j : Fin 4) :
      ∑ i, d i * lam i ^ (j : ℕ) = 0 := by
    fin_cases j
    · simpa using hmomLower 0
    · simpa using hmomLower 1
    · simpa using hmomLower 2
    · simpa using hmomTop
  have hd : d = 0 :=
    four_point_moments_zero hlam hS hdout hmomAll
  funext i
  by_cases hi : i ∈ S
  · have hdi := congrFun hd i
    change (w i - v i) * generalMonicEval 3 a (lam i) = 0 at hdi
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hdi).resolve_right (hnonzero i hi))
  · rw [hwout i hi, hvout i hi]

end

end ProofProject
