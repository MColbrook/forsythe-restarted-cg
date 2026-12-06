module

public import ProofProject.SubmersionSquareDivision
public import ProofProject.SixNodeActualCoordinateDerivative

@[expose] public section


/-!
# The exact quadratic-gcd normal-crossing coefficient

This module treats the only second-order calculation needed by the
quadratic-gcd normal-crossing charts. On the zero-primary-normal slice the
recovered endpoint quadratic is fixed. Cancelling it from the exact factor
identity and evaluating at the two allocated roots removes the energy term.
The two positive Morse coordinates then leave the universal residual
`-4 * u * v`.

The final lemmas identify the corresponding one-dimensional Hadamard
coefficient with `-4`, and in particular prove that it is nonzero. No
interval computation is involved.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

private theorem hasFDerivAt_sq_smul_zero_quadraticGcd
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E → ℝ} {A : E → F} {z' : E →L[ℝ] ℝ}
    {A' : E →L[ℝ] F} {x : E}
    (hz : HasFDerivAt z z' x) (hA : HasFDerivAt A A' x)
    (hz₀ : z x = 0) :
    HasFDerivAt (fun p ↦ (z p ^ 2 : ℝ) • A p)
      (0 : E →L[ℝ] F) x := by
  have hsq := hz.mul hz
  have hprod := hsq.smul (𝕜' := ℝ) hA
  convert hprod using 1
  · funext p
    simp [pow_two]
  · simp [hz₀]

/-- Cancel a fixed nonzero quadratic from the factor identity, evaluate at
two roots of the incoming cubic, and subtract.  The constant energy term
cancels, leaving only the difference of nodal-polynomial levels. -/
theorem fixedQuadratic_factorNormal_rootDifference
    {D K R P Q U Knext : Polynomial ℝ}
    {Hnext t₀ t₁ : ℝ}
    (hK : K ≠ 0)
    (hD : D = K * R)
    (hKnext : Knext = K)
    (hfactor :
      K * P * Q = D * (K + U) + Polynomial.C Hnext * Knext)
    (hroot₀ : P.eval t₀ = 0)
    (hroot₁ : P.eval t₁ = 0) :
    R.eval t₀ * U.eval t₀ - R.eval t₁ * U.eval t₁ =
      D.eval t₁ - D.eval t₀ := by
  have hcancel : P * Q = R * (K + U) + Polynomial.C Hnext := by
    apply mul_left_cancel₀ hK
    calc
      K * (P * Q) = K * P * Q := by ring
      _ = D * (K + U) + Polynomial.C Hnext * Knext := hfactor
      _ = K * (R * (K + U) + Polynomial.C Hnext) := by
        rw [hD, hKnext]
        ring
  have heval₀ := congrArg (fun F : Polynomial ℝ ↦ F.eval t₀) hcancel
  have heval₁ := congrArg (fun F : Polynomial ℝ ↦ F.eval t₁) hcancel
  have hD₀ := congrArg (fun F : Polynomial ℝ ↦ F.eval t₀) hD
  have hD₁ := congrArg (fun F : Polynomial ℝ ↦ F.eval t₁) hD
  simp only [eval_mul, eval_add, eval_C, hroot₀, hroot₁,
    zero_mul] at heval₀ heval₁
  simp only [eval_mul] at hD₀ hD₁
  nlinarith

/-- In positive Morse coordinates the root-difference residual is exactly
the normal-crossing monomial with universal coefficient `-4`. -/
theorem fixedQuadratic_factorNormal_morseCrossing_eq_neg_four_mul
    {D K R P Q U Knext : Polynomial ℝ}
    {Hnext t₀ t₁ r₀ r₁ u v : ℝ}
    (hK : K ≠ 0)
    (hD : D = K * R)
    (hKnext : Knext = K)
    (hfactor :
      K * P * Q = D * (K + U) + Polynomial.C Hnext * Knext)
    (hroot₀ : P.eval t₀ = 0)
    (hroot₁ : P.eval t₁ = 0)
    (hbaseLevel : D.eval r₀ = D.eval r₁)
    (hmorse₀ : D.eval t₀ - D.eval r₀ = (u + v) ^ 2)
    (hmorse₁ : D.eval t₁ - D.eval r₁ = (u - v) ^ 2) :
    R.eval t₀ * U.eval t₀ - R.eval t₁ * U.eval t₁ =
      -4 * u * v := by
  have hrootDifference := fixedQuadratic_factorNormal_rootDifference
    hK hD hKnext hfactor hroot₀ hroot₁
  nlinarith

/-- On the face where the first moving-root normal vanishes, the second
moving-root normal has crossing coefficient `4`, before division by its
nonzero residual factor. -/
theorem fixedQuadratic_factorNormal_morseCrossing_eval_t₁_scaled
    {D K R P Q U Knext : Polynomial ℝ}
    {Hnext t₀ t₁ r₀ r₁ u v : ℝ}
    (hK : K ≠ 0)
    (hD : D = K * R)
    (hKnext : Knext = K)
    (hfactor :
      K * P * Q = D * (K + U) + Polynomial.C Hnext * Knext)
    (hroot₀ : P.eval t₀ = 0)
    (hroot₁ : P.eval t₁ = 0)
    (hbaseLevel : D.eval r₀ = D.eval r₁)
    (hmorse₀ : D.eval t₀ - D.eval r₀ = (u + v) ^ 2)
    (hmorse₁ : D.eval t₁ - D.eval r₁ = (u - v) ^ 2)
    (hprimary : U.eval t₀ = 0) :
    R.eval t₁ * U.eval t₁ = 4 * u * v := by
  have hcrossing := fixedQuadratic_factorNormal_morseCrossing_eq_neg_four_mul
    hK hD hKnext hfactor hroot₀ hroot₁ hbaseLevel hmorse₀ hmorse₁
  rw [hprimary, mul_zero, zero_sub] at hcrossing
  nlinarith

/-- The reflected face specialization: if the second moving-root normal
vanishes, the first has crossing coefficient `-4`, before division by its
nonzero residual factor. -/
theorem fixedQuadratic_factorNormal_morseCrossing_eval_t₀_scaled
    {D K R P Q U Knext : Polynomial ℝ}
    {Hnext t₀ t₁ r₀ r₁ u v : ℝ}
    (hK : K ≠ 0)
    (hD : D = K * R)
    (hKnext : Knext = K)
    (hfactor :
      K * P * Q = D * (K + U) + Polynomial.C Hnext * Knext)
    (hroot₀ : P.eval t₀ = 0)
    (hroot₁ : P.eval t₁ = 0)
    (hbaseLevel : D.eval r₀ = D.eval r₁)
    (hmorse₀ : D.eval t₀ - D.eval r₀ = (u + v) ^ 2)
    (hmorse₁ : D.eval t₁ - D.eval r₁ = (u - v) ^ 2)
    (hprimary : U.eval t₁ = 0) :
    R.eval t₀ * U.eval t₀ = -4 * u * v := by
  have hcrossing := fixedQuadratic_factorNormal_morseCrossing_eq_neg_four_mul
    hK hD hKnext hfactor hroot₀ hroot₁ hbaseLevel hmorse₀ hmorse₁
  rw [hprimary, mul_zero, sub_zero] at hcrossing
  exact hcrossing

/-!
The endpoint normals are evaluations of the affine factor normal at the two
roots of the recovered endpoint quadratic.  Those roots are not, in
general, the two moving roots of the common cubic.  The following four
lemmas are the exact bridge between the two pairs of roots.
-/

/-- An affine polynomial vanishing at `rho` is transported from an arbitrary
point `t` to the other endpoint `sigma` with the indicated exact scale. -/
theorem affine_eval_relation_of_left_zero
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho sigma t : ℝ} (hzero : U.eval rho = 0) :
    (sigma - rho) * U.eval t = (t - rho) * U.eval sigma := by
  rw [affinePolynomial_eval_eq_coefficients hU rho] at hzero
  rw [affinePolynomial_eval_eq_coefficients hU t,
    affinePolynomial_eval_eq_coefficients hU sigma]
  linear_combination (sigma - t) * hzero

/-- The reflected affine transport identity, starting at `sigma`. -/
theorem affine_eval_relation_of_right_zero
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho sigma t : ℝ} (hzero : U.eval sigma = 0) :
    (rho - sigma) * U.eval t = (t - sigma) * U.eval rho := by
  rw [affinePolynomial_eval_eq_coefficients hU sigma] at hzero
  rw [affinePolynomial_eval_eq_coefficients hU t,
    affinePolynomial_eval_eq_coefficients hU rho]
  linear_combination (rho - t) * hzero

/-- On the lower-primary face, affine transport converts the common-cubic
root difference into the actual upper-endpoint normal. -/
theorem lower_endpointNormal_scaled_crossing
    {U : Polynomial ℝ} {R₀ R₁ t₀ t₁ rho sigma u v : ℝ}
    (hU : U.natDegree ≤ 1)
    (hprimary : U.eval rho = 0)
    (hcrossing : R₀ * U.eval t₀ - R₁ * U.eval t₁ = -4 * u * v) :
    -(R₀ * (t₀ - rho) - R₁ * (t₁ - rho)) * U.eval sigma =
      4 * (sigma - rho) * u * v := by
  have h₀ := affine_eval_relation_of_left_zero hU hprimary (sigma := sigma)
    (t := t₀)
  have h₁ := affine_eval_relation_of_left_zero hU hprimary (sigma := sigma)
    (t := t₁)
  calc
    -(R₀ * (t₀ - rho) - R₁ * (t₁ - rho)) * U.eval sigma =
        -(R₀ * ((t₀ - rho) * U.eval sigma) -
          R₁ * ((t₁ - rho) * U.eval sigma)) := by ring
    _ = -(R₀ * ((sigma - rho) * U.eval t₀) -
          R₁ * ((sigma - rho) * U.eval t₁)) := by rw [h₀, h₁]
    _ = -(sigma - rho) *
        (R₀ * U.eval t₀ - R₁ * U.eval t₁) := by ring
    _ = 4 * (sigma - rho) * u * v := by rw [hcrossing]; ring

/-- On the upper-primary face, affine transport converts the common-cubic
root difference into the actual lower-endpoint normal. -/
theorem upper_endpointNormal_scaled_crossing
    {U : Polynomial ℝ} {R₀ R₁ t₀ t₁ rho sigma u v : ℝ}
    (hU : U.natDegree ≤ 1)
    (hprimary : U.eval sigma = 0)
    (hcrossing : R₀ * U.eval t₀ - R₁ * U.eval t₁ = -4 * u * v) :
    (R₀ * (t₀ - sigma) - R₁ * (t₁ - sigma)) * U.eval rho =
      4 * (sigma - rho) * u * v := by
  have h₀ := affine_eval_relation_of_right_zero hU hprimary (rho := rho)
    (t := t₀)
  have h₁ := affine_eval_relation_of_right_zero hU hprimary (rho := rho)
    (t := t₁)
  calc
    (R₀ * (t₀ - sigma) - R₁ * (t₁ - sigma)) * U.eval rho =
        R₀ * ((t₀ - sigma) * U.eval rho) -
          R₁ * ((t₁ - sigma) * U.eval rho) := by ring
    _ = R₀ * ((rho - sigma) * U.eval t₀) -
          R₁ * ((rho - sigma) * U.eval t₁) := by rw [h₀, h₁]
    _ = (rho - sigma) *
        (R₀ * U.eval t₀ - R₁ * U.eval t₁) := by ring
    _ = 4 * (sigma - rho) * u * v := by rw [hcrossing]; ring

/-- The lower-face scale is nonzero when both factorizations take the same
nonzero level at two distinct common-cubic roots. -/
theorem lower_crossed_scale_ne
    {R₀ R₁ r₀ r₁ rho sigma H : ℝ}
    (hH : H ≠ 0) (hr₀r₁ : r₀ ≠ r₁)
    (h₀ : (R₀ * (r₀ - rho)) * (r₀ - sigma) = -H)
    (h₁ : (R₁ * (r₁ - rho)) * (r₁ - sigma) = -H) :
    R₀ * (r₀ - rho) - R₁ * (r₁ - rho) ≠ 0 := by
  intro hscale
  have heq : R₀ * (r₀ - rho) = R₁ * (r₁ - rho) :=
    sub_eq_zero.mp hscale
  have hleft : R₀ * (r₀ - rho) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h₀
    apply hH
    linarith
  rw [← heq] at h₁
  have hmul : (R₀ * (r₀ - rho)) * (r₀ - r₁) = 0 := by
    nlinarith [h₀, h₁]
  exact hr₀r₁ (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hleft))

/-- The reflected upper-face scale is nonzero under the same hypotheses. -/
theorem upper_crossed_scale_ne
    {R₀ R₁ r₀ r₁ rho sigma H : ℝ}
    (hH : H ≠ 0) (hr₀r₁ : r₀ ≠ r₁)
    (h₀ : (R₀ * (r₀ - sigma)) * (r₀ - rho) = -H)
    (h₁ : (R₁ * (r₁ - sigma)) * (r₁ - rho) = -H) :
    R₀ * (r₀ - sigma) - R₁ * (r₁ - sigma) ≠ 0 := by
  intro hscale
  have heq : R₀ * (r₀ - sigma) = R₁ * (r₁ - sigma) :=
    sub_eq_zero.mp hscale
  have hleft : R₀ * (r₀ - sigma) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h₀
    apply hH
    linarith
  rw [← heq] at h₁
  have hmul : (R₀ * (r₀ - sigma)) * (r₀ - r₁) = 0 := by
    nlinarith [h₀, h₁]
  exact hr₀r₁ (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hleft))

/-- If a smooth nonvanishing scale times a scalar germ is exactly `c t²`,
then the germ's diagonal Hadamard coefficient is `c / scale(0)`.  This is
the bridge from the weighted root-difference identities above to either raw
moving-root normal. -/
theorem secondOrderHadamardCoefficient_eq_div_of_eventually_scaled_eq_sq
    {f scale : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f 0)
    (hscale : ContDiffAt ℝ 2 scale 0)
    (hscale₀ : scale 0 ≠ 0)
    (heq : ∀ᶠ t in nhds (0 : ℝ), scale t * f t = c * t ^ 2) :
    secondOrderHadamardCoefficient f 0 1 0 = c / scale 0 := by
  let q : ℝ → ℝ := fun t ↦ c / scale t
  have hscaleNe : ∀ᶠ t in nhds (0 : ℝ), scale t ≠ 0 :=
    hscale.continuousAt.tendsto.eventually (eventually_ne_nhds hscale₀)
  have hqSmooth : ContDiffAt ℝ 2 q 0 := by
    dsimp only [q]
    exact contDiffAt_const.div hscale hscale₀
  have hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t := by
    filter_upwards [heq, hscaleNe] with t ht hne
    dsimp only [q]
    field_simp [hne] at ht ⊢
    nlinarith
  have hfun : f =ᶠ[nhds (0 : ℝ)] (fun t : ℝ ↦ t ^ 2 * q t) :=
    hfactor
  have hf₀ : f 0 = 0 := by
    rw [hfun.self_of_nhds]
    simp
  have hmodelFDeriv :
      fderiv ℝ (fun t : ℝ ↦ t ^ 2 * q t) 0 = 0 := by
    have hid : HasFDerivAt (fun t : ℝ ↦ t)
        (1 : ℝ →L[ℝ] ℝ) 0 := hasFDerivAt_id 0
    have hqFD : HasFDerivAt q (fderiv ℝ q 0) 0 :=
      hqSmooth.differentiableAt (by norm_num) |>.hasFDerivAt
    have hmodel := hasFDerivAt_sq_smul_zero_quadraticGcd hid hqFD rfl
    simpa only [smul_eq_mul] using hmodel.fderiv
  have hfDeriv : fderiv ℝ f 0 1 = 0 := by
    rw [hfun.fderiv_eq, hmodelFDeriv]
    simp
  have hnormal : ContDiffAt ℝ 2 (fun t : ℝ ↦ t) 0 := by
    fun_prop
  have hnormalDeriv :
      fderiv ℝ (fun t : ℝ ↦ t) 0 1 = 1 := by
    simp
  have hcoefficient := sq_factor_coefficient_at_base
    (E := ℝ) (normal := fun t : ℝ ↦ t) (f := f) (q := q)
    (x₀ := 0) (v := 1) hnormal rfl hnormalDeriv hf hf₀ hfDeriv
      hqSmooth.continuousAt hfactor
  simpa only [q] using hcoefficient.symm

/-- A nonzero quadratic right-hand coefficient divided by a nonzero smooth
scale gives a nonzero diagonal Hadamard coefficient. -/
theorem secondOrderHadamardCoefficient_ne_zero_of_eventually_scaled_eq_sq
    {f scale : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f 0)
    (hscale : ContDiffAt ℝ 2 scale 0)
    (hscale₀ : scale 0 ≠ 0)
    (hc : c ≠ 0)
    (heq : ∀ᶠ t in nhds (0 : ℝ), scale t * f t = c * t ^ 2) :
    secondOrderHadamardCoefficient f 0 1 0 ≠ 0 := by
  rw [secondOrderHadamardCoefficient_eq_div_of_eventually_scaled_eq_sq
    hf hscale hscale₀ heq]
  exact div_ne_zero hc hscale₀

/-- A germ equal to `-4 t²` has second-order Hadamard coefficient exactly
`-4` in the unit direction. -/
theorem secondOrderHadamardCoefficient_eq_neg_four_of_eventuallyEq
    {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0)
    (heq : ∀ᶠ t in nhds (0 : ℝ), f t = -4 * t ^ 2) :
    secondOrderHadamardCoefficient f 0 1 0 = -4 := by
  have hnormal : ContDiffAt ℝ 2 (fun t : ℝ ↦ t) 0 := by
    fun_prop
  have hnormalDeriv :
      fderiv ℝ (fun t : ℝ ↦ t) 0 1 = 1 := by
    simp
  have hfun : f =ᶠ[nhds (0 : ℝ)] (fun t : ℝ ↦ -4 * t ^ 2) := heq
  have hf₀ : f 0 = 0 := by
    rw [hfun.self_of_nhds]
    norm_num
  have hmodelDeriv : HasDerivAt (fun t : ℝ ↦ -4 * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-4 : ℝ)
  have hfDeriv : fderiv ℝ f 0 1 = 0 := by
    rw [hfun.fderiv_eq, hmodelDeriv.hasFDerivAt.fderiv]
    simp
  let q : ℝ → ℝ := fun _ ↦ -4
  have hq : ContinuousAt q 0 := by
    exact continuousAt_const
  have hfactor : ∀ᶠ t in nhds (0 : ℝ),
      f t = (fun s : ℝ ↦ s) t ^ 2 * q t := by
    filter_upwards [heq] with t ht
    dsimp only [q]
    nlinarith
  have hcoefficient := sq_factor_coefficient_at_base
    (E := ℝ) (normal := fun t : ℝ ↦ t) (f := f) (q := q)
    (x₀ := 0) (v := 1) hnormal rfl hnormalDeriv hf hf₀ hfDeriv
      hq hfactor
  exact hcoefficient.symm

/-- The universal quadratic-gcd crossing coefficient is nonzero. -/
theorem secondOrderHadamardCoefficient_ne_zero_of_eventuallyEq_neg_four_sq
    {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0)
    (heq : ∀ᶠ t in nhds (0 : ℝ), f t = -4 * t ^ 2) :
    secondOrderHadamardCoefficient f 0 1 0 ≠ 0 := by
  rw [secondOrderHadamardCoefficient_eq_neg_four_of_eventuallyEq hf heq]
  norm_num

end

end ProofProject
