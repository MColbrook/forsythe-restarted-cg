module

public import ProofProject.SixNodeExactChordNormal
public import ProofProject.SixNodeRootValueCoordinates

@[expose] public section


/-!
# Endpoint algebra for the exact six-node chord

This module gives the sharp two-point variance estimate and the exact
partial-fraction identities for an affine remainder divided by a split monic
quadratic. The formulas are purely algebraic and do not use a signed local
chart or a polynomial divisibility argument.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Exact weighted-variance decomposition at two points. -/
theorem weightedTwoPointVariance_decomposition
    {p q c A B : ℝ} (hpq : p + q ≠ 0) :
    p * (c - A) ^ 2 + q * (c - B) ^ 2 =
      (p + q) * (c - (p * A + q * B) / (p + q)) ^ 2 +
        p * q / (p + q) * (A - B) ^ 2 := by
  field_simp [hpq]
  ring

/-- Sharp weighted two-point variance lower bound.  Equality is attained at
the weighted mean `(p A + q B)/(p+q)`. -/
theorem weightedTwoPointVariance_lowerBound
    {p q c A B : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * q / (p + q) * (A - B) ^ 2 ≤
      p * (c - A) ^ 2 + q * (c - B) ^ 2 := by
  have hpq : p + q ≠ 0 := (add_pos hp hq).ne'
  rw [weightedTwoPointVariance_decomposition hpq]
  have hnonneg : 0 ≤
      (p + q) * (c - (p * A + q * B) / (p + q)) ^ 2 :=
    mul_nonneg (add_pos hp hq).le (sq_nonneg _)
  linarith

/-- Partial-fraction expansion of the affine polynomial with prescribed
values at the two roots of a split quadratic. -/
theorem sixNodeAffineFromRootValues_div_splitQuadratic_eval
    {rho sigma t : ℝ} (z : Fin 2 → ℝ)
    (hrs : rho ≠ sigma) (htr : t ≠ rho) (hts : t ≠ sigma) :
    (sixNodeAffineFromRootValues rho sigma z).eval t /
          (((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)).eval t) =
      z 0 / ((rho - sigma) * (t - rho)) +
        z 1 / ((sigma - rho) * (t - sigma)) := by
  unfold sixNodeAffineFromRootValues
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
  field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm,
    sub_ne_zero.mpr htr, sub_ne_zero.mpr hts]

/-- Partial fractions for an arbitrary affine polynomial, expressed through
its two root values. -/
theorem affinePolynomial_div_splitQuadratic_eval
    {R : Polynomial ℝ} (hR : R.natDegree ≤ 1)
    {rho sigma t : ℝ}
    (hrs : rho ≠ sigma) (htr : t ≠ rho) (hts : t ≠ sigma) :
    R.eval t /
          (((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)).eval t) =
      R.eval rho / ((rho - sigma) * (t - rho)) +
        R.eval sigma / ((sigma - rho) * (t - sigma)) := by
  rw [← sixNodeAffineFromRootValues_evals_eq hrs hR]
  simpa only [sixNodeAffineFromRootValues_eval_rho hrs,
    sixNodeAffineFromRootValues_eval_sigma hrs] using
      (sixNodeAffineFromRootValues_div_splitQuadratic_eval
        (![R.eval rho, R.eval sigma] : Fin 2 → ℝ) hrs htr hts)

/-- Difference of two affine-over-quadratic evaluations.  The two summands
separate the contributions of the prescribed values at `rho` and `sigma`. -/
theorem affinePolynomial_div_splitQuadratic_eval_sub
    {R : Polynomial ℝ} (hR : R.natDegree ≤ 1)
    {rho sigma a b : ℝ}
    (hrs : rho ≠ sigma)
    (har : a ≠ rho) (has : a ≠ sigma)
    (hbr : b ≠ rho) (hbs : b ≠ sigma) :
    R.eval a /
          (((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)).eval a) -
        R.eval b /
          (((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)).eval b) =
      (b - a) / (rho - sigma) *
        (R.eval rho / ((a - rho) * (b - rho)) -
          R.eval sigma / ((a - sigma) * (b - sigma))) := by
  rw [affinePolynomial_div_splitQuadratic_eval hR hrs har has,
    affinePolynomial_div_splitQuadratic_eval hR hrs hbr hbs]
  field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm,
    sub_ne_zero.mpr har, sub_ne_zero.mpr has,
    sub_ne_zero.mpr hbr, sub_ne_zero.mpr hbs]
  ring

/-- Fully denominator-cleared difference identity.  This is safe before any
endpoint limit is taken. -/
theorem affinePolynomial_div_splitQuadratic_eval_sub_cleared
    {R : Polynomial ℝ} (hR : R.natDegree ≤ 1)
    {rho sigma a b : ℝ}
    (hrs : rho ≠ sigma)
    (har : a ≠ rho) (has : a ≠ sigma)
    (hbr : b ≠ rho) (hbs : b ≠ sigma) :
    (rho - sigma) * ((a - rho) * (b - rho)) *
          ((a - sigma) * (b - sigma)) *
        (R.eval a /
            (((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)).eval a) -
          R.eval b /
            (((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)).eval b)) =
      (b - a) *
        (R.eval rho * ((a - sigma) * (b - sigma)) -
          R.eval sigma * ((a - rho) * (b - rho))) := by
  rw [affinePolynomial_div_splitQuadratic_eval_sub
    hR hrs har has hbr hbs]
  field_simp [sub_ne_zero.mpr hrs]

/-- `rho`-endpoint scaling of the quotient difference.  The leading term is
exactly `R(rho)` and the other root value appears only through the displayed
cross ratio. -/
theorem affinePolynomial_div_splitQuadratic_eval_sub_rhoScaled
    {R : Polynomial ℝ} (hR : R.natDegree ≤ 1)
    {rho sigma a b : ℝ}
    (hrs : rho ≠ sigma) (hab : a ≠ b)
    (har : a ≠ rho) (has : a ≠ sigma)
    (hbr : b ≠ rho) (hbs : b ≠ sigma) :
    (rho - sigma) * ((a - rho) * (b - rho)) / (b - a) *
        (R.eval a /
            (((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)).eval a) -
          R.eval b /
            (((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)).eval b)) =
      R.eval rho -
        ((a - rho) * (b - rho)) / ((a - sigma) * (b - sigma)) *
          R.eval sigma := by
  rw [affinePolynomial_div_splitQuadratic_eval_sub
    hR hrs har has hbr hbs]
  field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hab,
    sub_ne_zero.mpr has, sub_ne_zero.mpr hbs]

/-- Symmetric `sigma`-endpoint scaling of the quotient difference. -/
theorem affinePolynomial_div_splitQuadratic_eval_sub_sigmaScaled
    {R : Polynomial ℝ} (hR : R.natDegree ≤ 1)
    {rho sigma a b : ℝ}
    (hrs : rho ≠ sigma) (hab : a ≠ b)
    (har : a ≠ rho) (has : a ≠ sigma)
    (hbr : b ≠ rho) (hbs : b ≠ sigma) :
    (sigma - rho) * ((a - sigma) * (b - sigma)) / (b - a) *
        (R.eval a /
            (((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)).eval a) -
          R.eval b /
            (((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)).eval b)) =
      R.eval sigma -
        ((a - sigma) * (b - sigma)) / ((a - rho) * (b - rho)) *
          R.eval rho := by
  rw [affinePolynomial_div_splitQuadratic_eval_sub
    hR hrs har has hbr hbs]
  field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm,
    sub_ne_zero.mpr hab, sub_ne_zero.mpr har,
    sub_ne_zero.mpr hbr]
  ring

/-- Wrapper allowing the retained quadratic to be supplied by an equality
`K = (X-rho)(X-sigma)`, as in the six-node factor state. -/
theorem affinePolynomial_div_quadratic_eval_sub_of_eq_split
    {K R : Polynomial ℝ} (hR : R.natDegree ≤ 1)
    {rho sigma a b : ℝ}
    (hK : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hrs : rho ≠ sigma)
    (har : a ≠ rho) (has : a ≠ sigma)
    (hbr : b ≠ rho) (hbs : b ≠ sigma) :
    R.eval a / K.eval a - R.eval b / K.eval b =
      (b - a) / (rho - sigma) *
        (R.eval rho / ((a - rho) * (b - rho)) -
          R.eval sigma / ((a - sigma) * (b - sigma))) := by
  rw [hK]
  exact affinePolynomial_div_splitQuadratic_eval_sub
    hR hrs har has hbr hbs

end

end ProofProject
