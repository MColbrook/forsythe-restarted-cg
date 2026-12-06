module

public import ProofProject.SixNodeCubicGcdQuadraticObstruction

@[expose] public section


/-!
# First-order cancellation at a cubic-gcd collision

The first derivative of the exact factor identity has a very rigid form at
a self-dual cubic.  If the current quadratic is fixed and the affine normal
has zero first jet, the outgoing cubic jet is the negative of the incoming
one and the next-energy first jet vanishes.  This is the first-order input
needed before applying the half-second obstruction identity.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- At three distinct roots of the common cubic, the low-degree right side
of the first factor identity vanishes.  This forces the two cubic first jets
to be opposite; its top coefficient then forces the energy first jet to
vanish. -/
theorem sixNodeCubicGcd_firstFactorIdentity_forces_opposite
    {G K p q kNext : ℝ[X]} {C₀ eta : ℝ}
    {r₀ r₁ r₂ : ℝ}
    (hidentity :
      K * p * G + K * G * q = C eta * K + C C₀ * kNext)
    (hKmonic : K.IsMonicOfDegree 2)
    (hkNext : kNext.natDegree ≤ 1)
    (hG₀ : G.eval r₀ = 0) (hG₁ : G.eval r₁ = 0)
    (hG₂ : G.eval r₂ = 0)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hGne : G ≠ 0) :
    q = -p ∧ eta = 0 := by
  let R : ℝ[X] := C eta * K + C C₀ * kNext
  have hRdeg : R.natDegree ≤ 2 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le eta K).trans
        hKmonic.natDegree_eq.le
    · exact (Polynomial.natDegree_C_mul_le C₀ kNext).trans
        (hkNext.trans (by omega))
  have hR₀ : R.eval r₀ = 0 := by
    have he := congrArg (fun F : ℝ[X] ↦ F.eval r₀) hidentity
    simp only [eval_add, eval_mul, eval_C, hG₀, mul_zero,
      zero_mul, add_zero] at he
    simpa [R] using he.symm
  have hR₁ : R.eval r₁ = 0 := by
    have he := congrArg (fun F : ℝ[X] ↦ F.eval r₁) hidentity
    simp only [eval_add, eval_mul, eval_C, hG₁, mul_zero,
      zero_mul, add_zero] at he
    simpa [R] using he.symm
  have hR₂ : R.eval r₂ = 0 := by
    have he := congrArg (fun F : ℝ[X] ↦ F.eval r₂) hidentity
    simp only [eval_add, eval_mul, eval_C, hG₂, mul_zero,
      zero_mul, add_zero] at he
    simpa [R] using he.symm
  have hRzero : R = 0 :=
    polynomial_eq_zero_of_natDegree_le_two_of_three_eval_eq_zero
      hRdeg hr₀r₁ hr₀r₂ hr₁r₂ hR₀ hR₁ hR₂
  have hpq : K * G * (p + q) = 0 := by
    calc
      K * G * (p + q) = K * p * G + K * G * q := by ring
      _ = R := by simpa only [R] using hidentity
      _ = 0 := hRzero
  have hKne : K ≠ 0 := hKmonic.ne_zero
  have hpqZero : p + q = 0 := by
    rcases mul_eq_zero.mp hpq with hKG | hpq
    · rcases mul_eq_zero.mp hKG with hK | hG
      · exact (hKne hK).elim
      · exact (hGne hG).elim
    · exact hpq
  have hq : q = -p := eq_neg_of_add_eq_zero_right hpqZero
  have hcoeff := congrArg (fun F : ℝ[X] ↦ F.coeff 2) hRzero
  have hKtop : K.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff K 2).mp hKmonic |>.2
  have hkNextTop : kNext.coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hkNext.trans_lt (by omega))
  simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    hKtop, hkNextTop, mul_one, mul_zero, add_zero,
    Polynomial.coeff_zero] at hcoeff
  exact ⟨hq, hcoeff⟩

end

end ProofProject
