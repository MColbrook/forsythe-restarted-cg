module

public import ProofProject.RestartFourPhaseCoprime
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-!
# Positive-moment injectivity for restart-four phase variations

This is the coordinate-nondegeneracy argument. It is
stated independently of a particular chart: a cubic variation orthogonal to
the first four monomials for a positive six-node measure must vanish.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Equations: positivity converts the four linearized
orthogonality equations into six pointwise zeroes, and the strict degree
bound then forces the polynomial itself to be zero. -/
theorem degreeLT_four_eq_zero_of_positive_weighted_moments
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (v : Polynomial.degreeLT ℝ 4)
    (hmoment : ∀ j : Fin 4,
      ∑ i : Fin 6, w i * v.1.eval (lam i) * lam i ^ (j : ℕ) = 0) :
    v.1 = 0 := by
  have heval (i : Fin 6) :
      v.1.eval (lam i) =
        ∑ j : Fin 4,
          (Polynomial.degreeLTEquiv ℝ 4 v) j * lam i ^ (j : ℕ) :=
    Polynomial.eval_eq_sum_degreeLTEquiv v.2 (lam i)
  have hsquare :
      ∑ i : Fin 6, w i * (v.1.eval (lam i)) ^ 2 = 0 := by
    calc
      (∑ i : Fin 6, w i * (v.1.eval (lam i)) ^ 2) =
          ∑ i : Fin 6, ∑ j : Fin 4,
            (Polynomial.degreeLTEquiv ℝ 4 v) j *
              (w i * v.1.eval (lam i) * lam i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          w i * (v.1.eval (lam i)) ^ 2 =
              v.1.eval (lam i) * (w i * v.1.eval (lam i)) := by ring
          _ = (∑ j : Fin 4,
                (Polynomial.degreeLTEquiv ℝ 4 v) j *
                  lam i ^ (j : ℕ)) *
                (w i * v.1.eval (lam i)) := by rw [heval i]
          _ = ∑ j : Fin 4,
              (Polynomial.degreeLTEquiv ℝ 4 v) j *
                (w i * v.1.eval (lam i) * lam i ^ (j : ℕ)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ j : Fin 4,
          (Polynomial.degreeLTEquiv ℝ 4 v) j *
            (∑ i : Fin 6,
              w i * v.1.eval (lam i) * lam i ^ (j : ℕ)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      _ = 0 := by simp [hmoment]
  have hevalZero : ∀ i : Fin 6, v.1.eval (lam i) = 0 := by
    intro i
    have hterm : w i * (v.1.eval (lam i)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _))).mp hsquare
          i (Finset.mem_univ i)
    have hsquareZero : (v.1.eval (lam i)) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (hw i).ne'
    exact sq_eq_zero_iff.mp hsquareZero
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero v.1 hlam
    hevalZero
  have hvdegree : v.1.degree < 4 := Polynomial.mem_degreeLT.mp v.2
  by_cases hvzero : v.1 = 0
  · simp [hvzero]
  · have hnat : v.1.natDegree < 4 :=
      (Polynomial.natDegree_lt_iff_degree_lt hvzero).2 hvdegree
    simpa using hnat.trans_le (by norm_num : 4 ≤ Fintype.card (Fin 6))

end

end ProofProject
