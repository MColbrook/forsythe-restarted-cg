module

public import ProofProject.DegreeFourSixNodeRecovery
public import ProofProject.RestartFourPhasePartnerFactor

@[expose] public section


/-!
# Explicit recovered coefficient coordinates on six nodes

For a six-node weight, the incoming canonical quartic and the four
orthogonality equations recover one affine factor.  Its slope and constant
are finite sums, so the recovery root is explicit and later analytic work
does not need a second inverse-function theorem for `(a,A)`.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

def degreeFourRecoveredPolynomial
    (lam w : Fin 6 → ℝ) : ℝ[X] :=
  canonicalMonicPolynomial 4 lam w

def degreeFourRecoveredScale
    (lam w : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6,
    w i * (degreeFourRecoveredPolynomial lam w).eval (lam i) * lam i ^ 4

def degreeFourRecoveredConstant
    (lam w : Fin 6 → ℝ) : ℝ :=
  (∑ i : Fin 6,
      w i * (degreeFourRecoveredPolynomial lam w).eval (lam i) * lam i ^ 5) -
    degreeFourRecoveredScale lam w *
      ∑ i : Fin 6, sixNodeNodalWeight lam i * lam i ^ 6

def degreeFourRecoveredRoot
    (lam w : Fin 6 → ℝ) : ℝ :=
  -degreeFourRecoveredConstant lam w / degreeFourRecoveredScale lam w

/-- The finite-sum recovered affine factor represents every nodal value
`w_i A(x_i)`. -/
theorem degreeFourRecovered_affine_identity
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0)
    (i : Fin 6) :
    w i * (degreeFourRecoveredPolynomial lam w).eval (lam i) =
      sixNodeNodalWeight lam i *
        (degreeFourRecoveredScale lam w * lam i +
          degreeFourRecoveredConstant lam w) := by
  have hmoment : ∀ j : Fin 4,
      ∑ i : Fin 6,
        (w i * (degreeFourRecoveredPolynomial lam w).eval (lam i)) *
          lam i ^ (j : ℕ) = 0 := by
    intro j
    have horth := canonicalMonicPolynomial_orthogonal_polynomial
      hdet (q := X ^ (j : ℕ)) (by simpa using j.isLt)
    simpa [degreeFourRecoveredPolynomial] using horth
  obtain ⟨b, hb⟩ := six_point_annihilator_affine hlam hmoment
  have hmoment5 :
      (∑ i : Fin 6,
        w i * (degreeFourRecoveredPolynomial lam w).eval (lam i) *
          lam i ^ 5) =
        degreeFourRecoveredScale lam w *
            (∑ i : Fin 6, sixNodeNodalWeight lam i * lam i ^ 6) + b := by
    calc
      (∑ i : Fin 6,
          w i * (degreeFourRecoveredPolynomial lam w).eval (lam i) *
            lam i ^ 5) =
          ∑ i : Fin 6,
            sixNodeNodalWeight lam i *
                (degreeFourRecoveredScale lam w * lam i + b) *
              lam i ^ 5 := by
            apply Finset.sum_congr rfl
            intro k _hk
            rw [hb k]
            rfl
      _ = ∑ i : Fin 6,
          (degreeFourRecoveredScale lam w *
              (sixNodeNodalWeight lam i * lam i ^ 6) +
            b * (sixNodeNodalWeight lam i * lam i ^ 5)) := by
            apply Finset.sum_congr rfl
            intro k _hk
            ring
      _ = degreeFourRecoveredScale lam w *
            (∑ i : Fin 6, sixNodeNodalWeight lam i * lam i ^ 6) +
          b * (∑ i : Fin 6, sixNodeNodalWeight lam i * lam i ^ 5) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = degreeFourRecoveredScale lam w *
            (∑ i : Fin 6, sixNodeNodalWeight lam i * lam i ^ 6) + b := by
            rw [lagrange_six_moment_five hlam]
            ring
  have hbconstant : b = degreeFourRecoveredConstant lam w := by
    rw [degreeFourRecoveredConstant]
    linarith
  simpa only [hbconstant, degreeFourRecoveredScale] using hb i

/-- On the regular locus, the recovered affine factor is the scale times
the monic factor at the recovered root. -/
theorem degreeFourRecovered_root_identity
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0)
    (hscale : degreeFourRecoveredScale lam w ≠ 0)
    (i : Fin 6) :
    w i * (degreeFourRecoveredPolynomial lam w).eval (lam i) =
      sixNodeNodalWeight lam i * degreeFourRecoveredScale lam w *
        (lam i - degreeFourRecoveredRoot lam w) := by
  rw [degreeFourRecovered_affine_identity hlam hdet]
  unfold degreeFourRecoveredRoot
  field_simp [hscale]
  ring

end

end ProofProject
