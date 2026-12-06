module

public import ProofProject.PairSquareCoefficientAtBase

@[expose] public section


/-!
# The first coefficient of a pair-square germ

`PairSquareCoefficientAtBase` extracts the coefficient of the second square.
The endpoint sign needed in exceptional-face coefficient is the symmetric first-square statement.
This module gives that orientation explicitly so the later bridge
cannot accidentally attach the curvature sign to the wrong generator.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In a smooth pair-square factorization, the first-square coefficient is
the intrinsic half-second coefficient along a direction normalized for the
first normal and tangent to the second. -/
theorem pair_sq_primary_eq_secondOrderHadamardCoefficient
    {normalZ normalS f a b c : E → ℝ} {x₀ v : E}
    (hnormalZ : ContDiffAt ℝ 2 normalZ x₀)
    (hnormalS : ContDiffAt ℝ 2 normalS x₀)
    (hf : ContDiffAt ℝ 2 f x₀)
    (ha : ContDiffAt ℝ 2 a x₀)
    (hb : ContDiffAt ℝ 2 b x₀)
    (hc : ContDiffAt ℝ 2 c x₀)
    (hnormalZ0 : normalZ x₀ = 0)
    (hnormalS0 : normalS x₀ = 0)
    (hZv : fderiv ℝ normalZ x₀ v = 1)
    (hSv : fderiv ℝ normalS x₀ v = 0)
    (hfactor : ∀ᶠ x in nhds x₀,
      f x = normalZ x ^ 2 * a x +
        normalZ x * normalS x * b x + normalS x ^ 2 * c x) :
    a x₀ = secondOrderHadamardCoefficient f x₀ v 0 := by
  apply pair_sq_residual_eq_secondOrderHadamardCoefficient
    (normalZ := normalS) (normalS := normalZ)
    (a := c) (b := b) (c := a)
    hnormalS hnormalZ hf hc hb ha hnormalS0 hnormalZ0 hSv hZv
  filter_upwards [hfactor] with x hx
  rw [hx]
  ring

/-- A negative intrinsic half-second jet therefore fixes the sign of the
first pair-square coefficient. -/
theorem pair_sq_primary_neg_of_secondOrderHadamardCoefficient_neg
    {normalZ normalS f a b c : E → ℝ} {x₀ v : E}
    (hnormalZ : ContDiffAt ℝ 2 normalZ x₀)
    (hnormalS : ContDiffAt ℝ 2 normalS x₀)
    (hf : ContDiffAt ℝ 2 f x₀)
    (ha : ContDiffAt ℝ 2 a x₀)
    (hb : ContDiffAt ℝ 2 b x₀)
    (hc : ContDiffAt ℝ 2 c x₀)
    (hnormalZ0 : normalZ x₀ = 0)
    (hnormalS0 : normalS x₀ = 0)
    (hZv : fderiv ℝ normalZ x₀ v = 1)
    (hSv : fderiv ℝ normalS x₀ v = 0)
    (hfactor : ∀ᶠ x in nhds x₀,
      f x = normalZ x ^ 2 * a x +
        normalZ x * normalS x * b x + normalS x ^ 2 * c x)
    (hnegative : secondOrderHadamardCoefficient f x₀ v 0 < 0) :
    a x₀ < 0 := by
  rw [pair_sq_primary_eq_secondOrderHadamardCoefficient
    hnormalZ hnormalS hf ha hb hc hnormalZ0 hnormalS0 hZv hSv hfactor]
  exact hnegative

end

end ProofProject
