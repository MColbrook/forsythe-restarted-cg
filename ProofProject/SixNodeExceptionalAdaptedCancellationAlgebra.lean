module

public import ProofProject.SixNodeCompletionExceptionalAdaptedCocycle

@[expose] public section


/-!
# Exact algebra behind the exceptional adapted transverse coordinate

This module treats the cancellation in the product estimate. It is
independent of the completion chart. The analytic argument
only has to identify the two displayed increments and bound the residual
terms; the cancellation of the whole `v q^2` monomial is then exact.
-/

namespace ProofProject

noncomputable section

/-- The exact product-increment identity. -/
theorem exceptional_vq_increment_identity
    (v vPlus q qPlus : ℝ) :
    vPlus * qPlus - v * q =
      (vPlus - v) * q + v * (qPlus - q) +
        (vPlus - v) * (qPlus - q) := by
  ring

/-- The exact change-of-coefficient identity. -/
theorem exceptional_adapted_increment_identity
    (v vPlus q qPlus kappa kappaPlus : ℝ) :
    (qPlus + kappaPlus * vPlus * qPlus) -
        (q + kappa * v * q) =
      (qPlus - q) +
        kappa * ((vPlus - v) * q + v * (qPlus - q) +
          (vPlus - v) * (qPlus - q)) +
        (kappaPlus - kappa) * vPlus * qPlus := by
  ring

/-- Exact cancellation of the sign-indefinite `v q^2 f₂` term.

`qRemainder` is everything in the transverse increment except
`v q^2 f₂`; `vRemainder` is everything in the mass increment except
`v ell q`.  The hypothesis `f₂ + kappa * ell = 0` is the algebraic form
of the choice `kappa = -f₂ / ell`.
-/
theorem exceptional_adapted_increment_eq_after_vq2_cancellation
    {v vPlus q qPlus kappa kappaPlus ell f₂
      qRemainder vRemainder : ℝ}
    (hq : qPlus - q = v * q ^ 2 * f₂ + qRemainder)
    (hv : vPlus - v = v * ell * q + vRemainder)
    (hcancel : f₂ + kappa * ell = 0) :
    (qPlus + kappaPlus * vPlus * qPlus) -
        (q + kappa * v * q) =
      qRemainder +
        kappa * (vRemainder * q + v * (qPlus - q) +
          (vPlus - v) * (qPlus - q)) +
        (kappaPlus - kappa) * vPlus * qPlus := by
  rw [exceptional_adapted_increment_identity]
  rw [hq, hv]
  linear_combination v * q ^ 2 * hcancel

/-- Triangle-inequality envelope for the terms left after the exact
`v q²` cancellation. Keeping the bound factored this way matches the
three groups in the product estimate. -/
theorem abs_exceptional_adapted_correction_le
    (v vPlus q qPlus dq dv kappa kappaPlus vRemainder : ℝ) :
    |kappa * (vRemainder * q + v * dq + dv * dq) +
        (kappaPlus - kappa) * vPlus * qPlus| ≤
      |kappa| *
          (|vRemainder| * |q| + |v| * |dq| + |dv| * |dq|) +
        |kappaPlus - kappa| * |vPlus| * |qPlus| := by
  calc
    |kappa * (vRemainder * q + v * dq + dv * dq) +
        (kappaPlus - kappa) * vPlus * qPlus| ≤
        |kappa * (vRemainder * q + v * dq + dv * dq)| +
          |(kappaPlus - kappa) * vPlus * qPlus| := abs_add_le _ _
    _ = |kappa| * |vRemainder * q + v * dq + dv * dq| +
          |kappaPlus - kappa| * |vPlus| * |qPlus| := by
      simp only [abs_mul]
    _ ≤ |kappa| *
          ((|vRemainder| * |q| + |v| * |dq|) + |dv| * |dq|) +
        |kappaPlus - kappa| * |vPlus| * |qPlus| := by
      gcongr
      calc
        |vRemainder * q + v * dq + dv * dq| ≤
            |vRemainder * q + v * dq| + |dv * dq| := abs_add_le _ _
        _ ≤ (|vRemainder * q| + |v * dq|) + |dv * dq| := by
          gcongr
          exact abs_add_le _ _
        _ = (|vRemainder| * |q| + |v| * |dq|) +
            |dv| * |dq| := by simp only [abs_mul]
    _ = |kappa| *
          (|vRemainder| * |q| + |v| * |dq| + |dv| * |dq|) +
        |kappaPlus - kappa| * |vPlus| * |qPlus| := by ring

/-- One-line inequality form of the adapted cancellation. The first
hypothesis is the signed part of the exceptional-face coefficient; the explicit right-hand
remainder is precisely what the chart estimates must absorb. -/
theorem exceptional_adapted_increment_le_after_vq2_cancellation
    {v vPlus q qPlus kappa kappaPlus ell f₂
      qRemainder vRemainder c dissipation residual : ℝ}
    (hq : qPlus - q = v * q ^ 2 * f₂ + qRemainder)
    (hv : vPlus - v = v * ell * q + vRemainder)
    (hcancel : f₂ + kappa * ell = 0)
    (hqRemainder : qRemainder ≤ -c * dissipation + residual) :
    (qPlus + kappaPlus * vPlus * qPlus) -
        (q + kappa * v * q) ≤
      -c * dissipation + residual +
        |kappa| *
          (|vRemainder| * |q| + |v| * |qPlus - q| +
            |vPlus - v| * |qPlus - q|) +
        |kappaPlus - kappa| * |vPlus| * |qPlus| := by
  rw [exceptional_adapted_increment_eq_after_vq2_cancellation
    hq hv hcancel]
  have hcorrection := abs_exceptional_adapted_correction_le
    v vPlus q qPlus (qPlus - q) (vPlus - v) kappa kappaPlus vRemainder
  have hself := le_abs_self
    (kappa * (vRemainder * q + v * (qPlus - q) +
        (vPlus - v) * (qPlus - q)) +
      (kappaPlus - kappa) * vPlus * qPlus)
  linarith

/-- Weighted Young inequality in the exact form used to absorb the mixed
`v d_theta |a q|` term of the product estimate. It avoids square roots and remains
valid when the endpoint factor `d` vanishes. -/
theorem two_mul_weighted_mixed_le_sq_add_sq
    {epsilon v d a q : ℝ}
    (hd : 0 ≤ d) :
    2 * epsilon * (v * d * |a * q|) ≤
      epsilon ^ 2 * (d * a ^ 2) + d * v ^ 2 * q ^ 2 := by
  have hsquare :
      0 ≤ d * (epsilon * |a| - v * |q|) ^ 2 :=
    mul_nonneg hd (sq_nonneg _)
  rw [abs_mul]
  have hdiff :
      0 ≤ epsilon ^ 2 * (d * a ^ 2) + d * v ^ 2 * q ^ 2 -
        2 * epsilon * (v * d * (|a| * |q|)) := by
    calc
      0 ≤ d * (epsilon * |a| - v * |q|) ^ 2 := hsquare
      _ = epsilon ^ 2 * (d * a ^ 2) + d * v ^ 2 * q ^ 2 -
          2 * epsilon * (v * d * (|a| * |q|)) := by
        rw [← sq_abs a, ← sq_abs q]
        ring
  exact sub_nonneg.mp hdiff

/-- The quotient choice made in satisfies the exact cancellation
equation whenever `ell` is nonzero. -/
theorem exceptional_kappa_mul_ell_cancels
    {f₂ ell : ℝ} (hell : ell ≠ 0) :
    f₂ + (-f₂ / ell) * ell = 0 := by
  field_simp [hell]
  ring

end

end ProofProject
