module

public import ProofProject.CubicRemainder

@[expose] public section


/-!
# A two-variable Taylor barrier

The six-node one-crossing argument only needs positivity of the returned
normal on one half-space. A full analytic division is stronger than this:
the linear positive term and the pure quadratic positive term dominate a
uniform cubic Taylor remainder. This module treats that elementary estimate.
-/

namespace ProofProject

noncomputable section

/-- On a small square, a cubic remainder is controlled by the two quantities
which occur in the one-crossing normal form. -/
theorem add_abs_cube_le_four_mul
    {x y delta : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ delta)
    (hy : |y| ≤ delta) (hdelta1 : delta ≤ 1) :
    (x + |y|) ^ 3 ≤ 4 * delta * (x + y ^ 2) := by
  have hdelta0 : 0 ≤ delta := hx0.trans hx
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hx2 : x ^ 2 ≤ delta * x := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have hxdelta : x * |y| ≤ delta * x :=
    by simpa [mul_comm] using mul_le_mul_of_nonneg_left hy hx0
  have hx3 : x ^ 3 ≤ delta ^ 2 * x := by
    calc
      x ^ 3 = x ^ 2 * x := by ring
      _ ≤ (delta * x) * x :=
        mul_le_mul_of_nonneg_right hx2 hx0
      _ ≤ delta ^ 2 * x := by
        have := mul_le_mul_of_nonneg_left hx (mul_nonneg hdelta0 hx0)
        nlinarith
  have hx2y : x ^ 2 * |y| ≤ delta ^ 2 * x := by
    calc
      x ^ 2 * |y| = (x * |y|) * x := by ring
      _ ≤ (delta * x) * x :=
        mul_le_mul_of_nonneg_right hxdelta hx0
      _ ≤ delta ^ 2 * x := by
        have := mul_le_mul_of_nonneg_left hx (mul_nonneg hdelta0 hx0)
        nlinarith
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  have hxy2 : x * |y| ^ 2 ≤ delta * y ^ 2 := by
    rw [hy2]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg y)
  have hy3 : |y| ^ 3 ≤ delta * y ^ 2 := by
    calc
      |y| ^ 3 = |y| * |y| ^ 2 := by ring
      _ ≤ delta * |y| ^ 2 :=
        mul_le_mul_of_nonneg_right hy (sq_nonneg |y|)
      _ = delta * y ^ 2 := by rw [hy2]
  have hdeltaSq : delta ^ 2 ≤ delta := by
    nlinarith [mul_nonneg hdelta0 (sub_nonneg.mpr hdelta1)]
  have hdeltaSqX : delta ^ 2 * x ≤ delta * x :=
    mul_le_mul_of_nonneg_right hdeltaSq hx0
  calc
    (x + |y|) ^ 3 =
        x ^ 3 + 3 * (x ^ 2 * |y|) +
          3 * (x * |y| ^ 2) + |y| ^ 3 := by ring
    _ ≤ delta ^ 2 * x + 3 * (delta ^ 2 * x) +
          3 * (delta * y ^ 2) + delta * y ^ 2 := by
      gcongr
    _ ≤ delta * x + 3 * (delta * x) +
          3 * (delta * y ^ 2) + delta * y ^ 2 := by
      gcongr
    _ = 4 * delta * (x + y ^ 2) := by ring

/-- A positive linear coefficient in `x` and a positive pure `y²`
coefficient dominate all other quadratic terms and a cubic remainder on a
sufficiently small square.  This is the reusable one-crossing barrier. -/
theorem twoVariable_cubicTaylor_barrier
    {x y a b c d remainder returned delta a₀ d₀ C : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ delta)
    (hy : |y| ≤ delta) (hdelta1 : delta ≤ 1)
    (hC : 0 ≤ C)
    (ha : a₀ ≤ a) (hd : d₀ ≤ d)
    (hb : |b| ≤ C) (hc : |c| ≤ C)
    (hremainder : |remainder| ≤ C * (x + |y|) ^ 3)
    (hsmallX : 6 * C * delta ≤ a₀)
    (hsmallY : 4 * C * delta ≤ d₀)
    (hreturned : returned =
      a * x + b * x ^ 2 + c * x * y + d * y ^ 2 + remainder) :
    0 ≤ returned := by
  have hdelta0 : 0 ≤ delta := hx0.trans hx
  have hcube := add_abs_cube_le_four_mul hx0 hx hy hdelta1
  have hremUpper : |remainder| ≤ 4 * C * delta * (x + y ^ 2) := by
    calc
      |remainder| ≤ C * (x + |y|) ^ 3 := hremainder
      _ ≤ C * (4 * delta * (x + y ^ 2)) :=
        mul_le_mul_of_nonneg_left hcube hC
      _ = 4 * C * delta * (x + y ^ 2) := by ring
  have hremLower :
      -(4 * C * delta * (x + y ^ 2)) ≤ remainder := by
    exact (neg_le_of_abs_le hremUpper)
  have hbLower : -C ≤ b := neg_le_of_abs_le hb
  have hcLower : -C ≤ c := neg_le_of_abs_le hc
  have hx2 : x ^ 2 ≤ delta * x := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have hxyAbs : |x * y| ≤ delta * x := by
    rw [abs_mul, abs_of_nonneg hx0]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hy hx0
  have hcxylower : -(C * delta * x) ≤ c * x * y := by
    calc
      -(C * delta * x) ≤ -C * |x * y| := by
        have hmul := mul_le_mul_of_nonneg_left hxyAbs hC
        nlinarith
      _ ≤ c * (x * y) := by
        by_cases hxy : 0 ≤ x * y
        · have := mul_le_mul_of_nonneg_right hcLower hxy
          rw [abs_of_nonneg hxy]
          simpa [mul_assoc] using this
        · have hcUpper : c ≤ C := le_trans (le_abs_self c) hc
          have hxy' : x * y ≤ 0 := le_of_not_ge hxy
          have := mul_le_mul_of_nonpos_right hcUpper hxy'
          rw [abs_of_nonpos hxy']
          nlinarith
      _ = c * x * y := by ring
  have hbx2lower : -(C * delta * x) ≤ b * x ^ 2 := by
    have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
    have h1 := mul_le_mul_of_nonneg_right hbLower hnonneg
    have h2 := mul_le_mul_of_nonneg_left hx2 hC
    nlinarith
  have hax : a₀ * x ≤ a * x :=
    mul_le_mul_of_nonneg_right ha hx0
  have hdy : d₀ * y ^ 2 ≤ d * y ^ 2 :=
    mul_le_mul_of_nonneg_right hd (sq_nonneg y)
  rw [hreturned]
  have hxSmall : 6 * C * delta * x ≤ a₀ * x :=
    mul_le_mul_of_nonneg_right hsmallX hx0
  have hySmall : 4 * C * delta * y ^ 2 ≤ d₀ * y ^ 2 :=
    mul_le_mul_of_nonneg_right hsmallY (sq_nonneg y)
  nlinarith

/-- Coordinate-level consequence of the abstract cubic Taylor estimate.

If the first derivative is `a*x`, and the half-Hessian diagonal is
`b*x² + c*x*y + d*y²` with `a,d>0`, then a sufficiently small part of the
half-space `x ≥ 0` is mapped to the nonnegative half-line.  Callers only
need to identify the two displayed jets; all domination constants are chosen
here. -/
theorem ContDiffAt.exists_twoVariable_nonneg_barrier
    {f : (Fin 2 → ℝ) → ℝ} {a b c d : ℝ}
    (hf : ContDiffAt ℝ 3 f 0)
    (hf0 : f 0 = 0)
    (ha : 0 < a) (hd : 0 < d)
    (hlinear : ∀ x y : ℝ,
      fderiv ℝ f 0 ![x, y] = a * x)
    (hquadratic : ∀ x y : ℝ,
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0 (fun _ ↦ ![x, y]) =
        b * x ^ 2 + c * x * y + d * y ^ 2) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta → 0 ≤ f ![x, y] := by
  obtain ⟨C₀, r, hC₀, hr, hrem⟩ :=
    ProofProject.ContDiffAt.exists_cubic_remainder_bound hf
  let C := max C₀ (max |b| |c|)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hbC : |b| ≤ C :=
    (le_max_left _ _).trans (le_max_right C₀ _)
  have hcC : |c| ≤ C :=
    (le_max_right _ _).trans (le_max_right C₀ _)
  let delta := min (1 / 2) (min (r / 2) (min (a / (12 * C)) (d / (8 * C))))
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hrhalf : 0 < r / 2 := div_pos hr (by norm_num)
  have haSmall : 0 < a / (12 * C) := div_pos ha (mul_pos (by norm_num) hC)
  have hdSmall : 0 < d / (8 * C) := div_pos hd (mul_pos (by norm_num) hC)
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min hhalf (lt_min hrhalf (lt_min haSmall hdSmall))
  refine ⟨delta, hdelta, ?_⟩
  intro x y hx0 hx hy
  have hxle : x ≤ delta := by
    rw [abs_of_nonneg hx0] at hx
    exact hx.le
  have hyle : |y| ≤ delta := hy.le
  have hdeltaOne : delta ≤ 1 := by
    exact (min_le_left _ _).trans (by norm_num)
  have hdeltar : delta < r := by
    have hle : delta ≤ r / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  let z : Fin 2 → ℝ := ![x, y]
  have hzNorm : ‖z‖ < r := by
    rw [pi_norm_lt_iff hr]
    intro i
    fin_cases i
    · simpa [z, Real.norm_eq_abs] using hx.trans hdeltar
    · simpa [z, Real.norm_eq_abs] using hy.trans hdeltar
  let remainder : ℝ :=
    f z - f 0 - fderiv ℝ f 0 z -
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0 (fun _ ↦ z)
  have hrem0 : |remainder| ≤ C₀ * ‖z‖ ^ 3 := by
    have h := hrem z
    have hzsub : z - (0 : Fin 2 → ℝ) = z := sub_zero z
    specialize h (by simpa [hzsub] using hzNorm)
    simpa [remainder, hzsub, Real.norm_eq_abs] using h
  have hzNormSum : ‖z‖ ≤ x + |y| := by
    rw [pi_norm_le_iff_of_nonneg (add_nonneg hx0 (abs_nonneg y))]
    intro i
    fin_cases i
    · simp [z, Real.norm_eq_abs, abs_of_nonneg hx0]
    · simp only [z, Matrix.cons_val_one, Matrix.head_cons,
        Real.norm_eq_abs]
      exact le_add_of_nonneg_left hx0
  have hpow : ‖z‖ ^ 3 ≤ (x + |y|) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg z) hzNormSum 3
  have hremBound : |remainder| ≤ C * (x + |y|) ^ 3 := by
    calc
      |remainder| ≤ C₀ * ‖z‖ ^ 3 := hrem0
      _ ≤ C * ‖z‖ ^ 3 :=
        mul_le_mul_of_nonneg_right hC₀C (pow_nonneg (norm_nonneg z) 3)
      _ ≤ C * (x + |y|) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hC.le
  have hsmallX : 6 * C * delta ≤ a := by
    have hle : delta ≤ a / (12 * C) :=
      (min_le_right _ _).trans <|
        (min_le_right _ _).trans (min_le_left _ _)
    have hCne : C ≠ 0 := hC.ne'
    calc
      6 * C * delta ≤ 6 * C * (a / (12 * C)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) hC.le)
      _ = a / 2 := by field_simp [hCne] <;> ring
      _ ≤ a := by linarith
  have hsmallY : 4 * C * delta ≤ d := by
    have hle : delta ≤ d / (8 * C) :=
      (min_le_right _ _).trans <|
        (min_le_right _ _).trans (min_le_right _ _)
    have hCne : C ≠ 0 := hC.ne'
    calc
      4 * C * delta ≤ 4 * C * (d / (8 * C)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) hC.le)
      _ = d / 2 := by field_simp [hCne] <;> ring
      _ ≤ d := by linarith
  apply twoVariable_cubicTaylor_barrier
      hx0 hxle hyle hdeltaOne hC.le
      (le_rfl : a ≤ a) (le_rfl : d ≤ d) hbC hcC
      hremBound hsmallX hsmallY
  dsimp [remainder, z]
  have hquadxy :
      (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 f 0 (fun _ ↦ ![x, y]) =
        b * x ^ 2 + c * x * y + d * y ^ 2 := by
    simpa [smul_eq_mul] using hquadratic x y
  rw [hf0, hlinear, hquadxy]
  ring

end

end ProofProject
