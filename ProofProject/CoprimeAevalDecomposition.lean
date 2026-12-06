module

public import ProofProject.LinearPicardExplicitModes
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section


/-!
# Coprime polynomial kernels of a linear endomorphism

Small reusable Chinese-remainder lemmas for decomposing a vector annihilated
by a product of two coprime polynomials.
-/

namespace ProofProject

noncomputable section

open Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `Q(A)` kills a vector, then `(P Q)(A)` kills it as well. -/
theorem aeval_mul_apply_eq_zero_of_right
    (A : Module.End ℝ E) (P Q : Polynomial ℝ) (x : E)
    (hx : aeval A Q x = 0) :
    aeval A (P * Q) x = 0 := by
  rw [map_mul]
  change aeval A P (aeval A Q x) = 0
  rw [hx, map_zero]

/-- If `P(A)` kills a vector, then `(P Q)(A)` kills it as well. -/
theorem aeval_mul_apply_eq_zero_of_left
    (A : Module.End ℝ E) (P Q : Polynomial ℝ) (x : E)
    (hx : aeval A P x = 0) :
    aeval A (P * Q) x = 0 := by
  rw [mul_comm]
  exact aeval_mul_apply_eq_zero_of_right A Q P x hx

/-- Coprime polynomial kernels have zero intersection. -/
theorem eq_zero_of_coprime_aeval_eq_zero
    (A : Module.End ℝ E) {P Q : Polynomial ℝ}
    (hcoprime : IsCoprime P Q) {x : E}
    (hP : aeval A P x = 0) (hQ : aeval A Q x = 0) :
    x = 0 := by
  rcases hcoprime with ⟨U, V, hbezout⟩
  have hop := congrArg (fun L : Module.End ℝ E ↦ L x)
    (congrArg (aeval A) hbezout)
  simpa [hP, hQ] using hop.symm

/-- Directness of two coprime polynomial kernels. -/
theorem eq_zero_and_eq_zero_of_coprime_aeval_add_eq_zero
    (A : Module.End ℝ E) {P Q : Polynomial ℝ}
    (hcoprime : IsCoprime P Q) {xP xQ : E}
    (hP : aeval A P xP = 0) (hQ : aeval A Q xQ = 0)
    (hsum : xP + xQ = 0) :
    xP = 0 ∧ xQ = 0 := by
  have hxQ : xQ = -xP := by
    exact eq_neg_of_add_eq_zero_right hsum
  have hQxP : aeval A Q xP = 0 := by
    rw [hxQ] at hQ
    simpa using congrArg Neg.neg hQ
  have hxP : xP = 0 :=
    eq_zero_of_coprime_aeval_eq_zero A hcoprime hP hQxP
  exact ⟨hxP, by rw [hxQ, hxP, neg_zero]⟩

/-- Chinese-remainder decomposition of a vector annihilated by `P Q`. -/
theorem exists_coprime_aeval_decomposition
    (A : Module.End ℝ E) {P Q : Polynomial ℝ}
    (hcoprime : IsCoprime P Q) {x : E}
    (hx : aeval A (P * Q) x = 0) :
    ∃ xP xQ : E,
      x = xP + xQ ∧ aeval A P xP = 0 ∧ aeval A Q xQ = 0 := by
  rcases hcoprime with ⟨U, V, hbezout⟩
  let xP : E := aeval A (V * Q) x
  let xQ : E := aeval A (U * P) x
  refine ⟨xP, xQ, ?_, ?_, ?_⟩
  · have hop := congrArg (fun L : Module.End ℝ E ↦ L x)
      (congrArg (aeval A) hbezout)
    simpa [add_comm, xP, xQ] using hop.symm
  · change aeval A P (aeval A (V * Q) x) = 0
    calc
      _ = aeval A (P * (V * Q)) x := by
        symm
        simp
      _ = aeval A (V * (P * Q)) x := by ring
      _ = 0 := by
        rw [map_mul]
        change aeval A V (aeval A (P * Q) x) = 0
        rw [hx, map_zero]
  · change aeval A Q (aeval A (U * P) x) = 0
    calc
      _ = aeval A (Q * (U * P)) x := by
        symm
        simp
      _ = aeval A (U * (P * Q)) x := by ring
      _ = 0 := by
        rw [map_mul]
        change aeval A U (aeval A (P * Q) x) = 0
        rw [hx, map_zero]

/-- A linear factor is coprime to a polynomial that does not vanish at its
root. -/
theorem isCoprime_X_sub_C_of_eval_ne_zero
    (a : ℝ) (Q : Polynomial ℝ) (hQ : Q.eval a ≠ 0) :
    IsCoprime (X - C a) Q := by
  rw [(irreducible_X_sub_C a).coprime_iff_not_dvd]
  intro hdvd
  exact hQ (dvd_iff_isRoot.mp hdvd)

end

end ProofProject
