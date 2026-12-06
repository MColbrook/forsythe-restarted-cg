module

public import ProofProject.SixNodeAnalyticRecoveredCoordinates

@[expose] public section


/-!
# Explicit analytic outer quotients in the signed endpoint chart

The signed endpoint weights are squares. Rather than invoke a
multivariable analytic division theorem, this file divides the exact recovery
identity before the endpoint weight is specialized to a square. Every
remaining denominator is nonzero at the separated fixed boundary point.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

set_option maxHeartbeats 2400000

/-- The analytic multiplier by which a fixed weight coordinate changes under
the two-block return. -/
def sixNodeTwoBlockEndpointMultiplier
    (lam w : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  (threeStepWeightEval lam w (lam i) ^ 2 /
      threeStepWeightEnergy lam w) *
    (threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ^ 2 /
      threeStepWeightEnergy lam (threeStepWeightMap lam w))

/-- Recovery of the endpoint value of the monic quadratic after its endpoint
weight has been removed. -/
def sixNodeEndpointQuadraticRecoveryRatio
    (lam w : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  (sixNodeCanonicalCubic lam w).eval (lam i) /
    (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i)

theorem threeStepWeightReturn_apply_eq_mul_sixNodeTwoBlockEndpointMultiplier
    (lam w : Fin 6 → ℝ) (i : Fin 6) :
    threeStepWeightReturn lam w i =
      w i * sixNodeTwoBlockEndpointMultiplier lam w i := by
  simp only [threeStepWeightReturn, threeStepWeightMap,
    sixNodeTwoBlockEndpointMultiplier]
  ring

/-- On a boundary-regular fixed sheet, the endpoint multiplier itself is
exactly one, even at a zero-weight endpoint.  This is stronger than the
corresponding equality of returned weights, which cannot cancel a zero
endpoint weight. -/
theorem sixNodeTwoBlockEndpointMultiplier_eq_one_of_regular_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (i : Fin 6) :
    sixNodeTwoBlockEndpointMultiplier lam w i = 1 := by
  obtain ⟨hHnext, -, -⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
  unfold sixNodeTwoBlockEndpointMultiplier
  rw [hHnext]
  simp only [← sixNodeCanonicalCubic_eval] at hprod ⊢
  field_simp [henergy]
  calc
    (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i) ^ 2 =
        ((sixNodeCanonicalCubic lam w).eval (lam i) *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i)) ^ 2 := by
      ring
    _ = threeStepWeightEnergy lam w ^ 2 := by rw [hprod]

theorem sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (i : Fin 6) :
    (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) =
      w i * sixNodeEndpointQuadraticRecoveryRatio lam w i := by
  have hrec := sixNode_explicit_recovery_identity_of_regular
    hlam hdet henergy i
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  have hden : threeStepWeightEnergy lam w *
      sixNodeNodalWeight lam i ≠ 0 := mul_ne_zero henergy hc
  unfold sixNodeEndpointQuadraticRecoveryRatio
  rw [show w i *
      ((sixNodeCanonicalCubic lam w).eval (lam i) /
        (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i)) =
      (w i * (sixNodeCanonicalCubic lam w).eval (lam i)) /
        (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i) by ring]
  apply (eq_div_iff hden).2
  calc
    (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
          (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i) =
        threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) := by ring
    _ = w i * (sixNodeCanonicalCubic lam w).eval (lam i) := hrec.symm

theorem analyticAt_sixNodeTwoBlockEndpointMultiplier
    {lam w : Fin 6 → ℝ} (i : Fin 6)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    AnalyticAt ℝ
      (fun v ↦ sixNodeTwoBlockEndpointMultiplier lam v i) w := by
  have hmap := analyticAt_threeStepWeightMap lam hdet henergy
  have heval0 := analyticAt_threeStepWeightEval lam hdet (lam i)
  have henergy0 := analyticAt_threeStepWeightEnergy lam hdet
  have heval1 : AnalyticAt ℝ
      (fun v ↦ threeStepWeightEval lam
        (threeStepWeightMap lam v) (lam i)) w :=
    (analyticAt_threeStepWeightEval lam hdetNext (lam i)).comp hmap
  have henergy1 : AnalyticAt ℝ
      (fun v ↦ threeStepWeightEnergy lam
        (threeStepWeightMap lam v)) w :=
    (analyticAt_threeStepWeightEnergy lam hdetNext).comp hmap
  unfold sixNodeTwoBlockEndpointMultiplier
  exact ((heval0.pow 2).div henergy0 henergy).mul
    ((heval1.pow 2).div henergy1 henergyNext)

theorem analyticAt_sixNodeEndpointQuadraticRecoveryRatio
    {lam w : Fin 6 → ℝ} (i : Fin 6)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    AnalyticAt ℝ
      (fun v ↦ sixNodeEndpointQuadraticRecoveryRatio lam v i) w := by
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  have hnum : AnalyticAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).eval (lam i)) w := by
    simpa only [sixNodeCanonicalCubic_eval] using
      analyticAt_threeStepWeightEval lam hdet (lam i)
  have hden : AnalyticAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v * sixNodeNodalWeight lam i) w :=
    (analyticAt_threeStepWeightEnergy lam hdet).mul analyticAt_const
  exact hnum.div hden (mul_ne_zero henergy hc)

/-- A regular explicit recovered quadratic factors at its two labelled formula
roots whenever the discriminant is nonnegative. -/
theorem sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdisc : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w))
    (t : ℝ) :
    (sixNodeExplicitRecoveredQuadratic lam w).eval t =
      (t - sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) *
      (t - sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) := by
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let k := sixNodeExplicitRecoveredQuadraticCoefficients lam w
  let rho := sixNodeLowerRootOfCoefficients k
  let sigma := sixNodeUpperRootOfCoefficients k
  have hmonic : Polynomial.IsMonicOfDegree K 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have heval := polynomial_eval_eq_sq_add_of_isMonicOfDegree_two hmonic t
  have hrho : rho ^ 2 + k 1 * rho + k 0 = 0 :=
    sixNodeLowerRootOfCoefficients_equation hdisc
  have hsum : rho + sigma = -k 1 :=
    sixNodeLowerRoot_add_upperRoot k
  have hk1 : k 1 = -(rho + sigma) := by linarith
  have hsigma : sigma = -k 1 - rho := by linarith
  have hprod : rho * sigma = k 0 := by
    rw [hsigma]
    nlinarith
  dsimp [K, k] at heval
  rw [heval]
  change t ^ 2 + k 1 * t + k 0 = (t - rho) * (t - sigma)
  rw [← hprod, hk1]
  ring

/-! ## The explicit analytic quotients -/

/-- Chart-level lower-root quotient before the lower signed amplitude is
placed in the last coordinate. -/
def sixNodeSignedEndpointLowerAnalyticOuterQuotient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  let w := sixNodeSignedEndpointWeight base gamma beta pivot p
  let wReturn := threeStepWeightReturn lam w
  sixNodeTwoBlockEndpointMultiplier lam w gamma *
      sixNodeEndpointQuadraticRecoveryRatio lam wReturn gamma /
        (sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot p - lam gamma) -
    sixNodeEndpointQuadraticRecoveryRatio lam w gamma /
      (sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot p - lam gamma)

/-- Chart-level upper-root quotient. -/
def sixNodeSignedEndpointUpperAnalyticOuterQuotient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  let w := sixNodeSignedEndpointWeight base gamma beta pivot p
  let wReturn := threeStepWeightReturn lam w
  sixNodeTwoBlockEndpointMultiplier lam w beta *
      sixNodeEndpointQuadraticRecoveryRatio lam wReturn beta /
        (sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot p - lam beta) -
    sixNodeEndpointQuadraticRecoveryRatio lam w beta /
      (sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot p - lam beta)

theorem sixNodeSignedEndpointCurrentLowerRoot_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = lam gamma := by
  obtain ⟨h0, h1⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  exact sixNodeLowerRootOfCoefficients_eq h0 h1 horder

theorem sixNodeSignedEndpointCurrentUpperRoot_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = lam beta := by
  obtain ⟨h0, h1⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  exact sixNodeUpperRootOfCoefficients_eq h0 h1 horder

theorem sixNodeSignedEndpointReturnedLowerRoot_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = lam gamma := by
  obtain ⟨h0, h1⟩ :=
    sixNodeSignedEndpointReturnedQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  exact sixNodeLowerRootOfCoefficients_eq h0 h1 horder

theorem sixNodeSignedEndpointReturnedUpperRoot_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = lam beta := by
  obtain ⟨h0, h1⟩ :=
    sixNodeSignedEndpointReturnedQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  exact sixNodeUpperRootOfCoefficients_eq h0 h1 horder

/-- At the regular fixed boundary point, the named lower quotient vanishes.
This records the constant term of the source's normal-square assertion before
any local-ring promotion. -/
theorem sixNodeSignedEndpointLowerAnalyticOuterQuotient_origin_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerAnalyticOuterQuotient
        lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta) = 0 := by
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hmult :=
    sixNodeTwoBlockEndpointMultiplier_eq_one_of_regular_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed gamma
  have hcurrentUpper := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hreturnedUpper := sixNodeSignedEndpointReturnedUpperRoot_origin
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder
  simp only [sixNodeSignedEndpointLowerAnalyticOuterQuotient,
    sixNodeSignedEndpointWeight_origin, hreturn, hmult,
    hcurrentUpper, hreturnedUpper]
  ring

/-- Reflected constant-term statement for the named upper quotient. -/
theorem sixNodeSignedEndpointUpperAnalyticOuterQuotient_origin_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointUpperAnalyticOuterQuotient
        lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta) = 0 := by
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hmult :=
    sixNodeTwoBlockEndpointMultiplier_eq_one_of_regular_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed beta
  have hcurrentLower := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hreturnedLower := sixNodeSignedEndpointReturnedLowerRoot_origin
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder
  simp only [sixNodeSignedEndpointUpperAnalyticOuterQuotient,
    sixNodeSignedEndpointWeight_origin, hreturn, hmult,
    hcurrentLower, hreturnedLower]
  ring

theorem analyticAt_sixNodeSignedEndpointLowerAnalyticOuterQuotient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerAnalyticOuterQuotient
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let T := fun p ↦ threeStepWeightReturn lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeSignedEndpointWeight base gamma beta pivot origin
  have hT : AnalyticAt ℝ T origin := by
    simpa only [T, W] using
      analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
        lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hfixedReturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hW0 : W origin = base := by
    simpa only [W, origin, sixNodeSignedEndpointWeight_origin]
  have hT0 : T origin = base := by
    dsimp only [T]
    rw [hW0, hfixedReturn]
  have hmultOuter := analyticAt_sixNodeTwoBlockEndpointMultiplier
    gamma hdet henergy hdetNext henergyNext
  have hmult : AnalyticAt ℝ
      (fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) gamma) origin := by
    have hmultAt : AnalyticAt ℝ
        (fun v ↦ sixNodeTwoBlockEndpointMultiplier lam v gamma) (W origin) := by
      rw [hW0]
      exact hmultOuter
    exact hmultAt.comp hW
  have hratioCurrentOuter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
    gamma hlam hdet henergy
  have hratioCurrent : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) gamma)
      origin := by
    have hratioAt : AnalyticAt ℝ
        (fun v ↦ sixNodeEndpointQuadraticRecoveryRatio lam v gamma)
        (W origin) := by
      rw [hW0]
      exact hratioCurrentOuter
    exact hratioAt.comp hW
  have hratioReturnOuter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
    gamma hlam hdet henergy
  have hratioReturn : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (T p) gamma)
      origin := by
    have hratioAt : AnalyticAt ℝ
        (fun v ↦ sixNodeEndpointQuadraticRecoveryRatio lam v gamma)
        (T origin) := by
      rw [hT0]
      exact hratioReturnOuter
    exact hratioAt.comp (f := T) hT
  have hcurrentUpper := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hreturnedUpper := analyticAt_sixNodeSignedEndpointReturnedUpperRoot
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
  have hdenCurrent : AnalyticAt ℝ
      (fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot p - lam gamma) origin :=
    hcurrentUpper.sub analyticAt_const
  have hdenReturn : AnalyticAt ℝ
      (fun p ↦ sixNodeSignedEndpointReturnedUpperRoot
        lam base gamma beta pivot p - lam gamma) origin :=
    hreturnedUpper.sub analyticAt_const
  have hcurrentUpper0 := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hreturnedUpper0 := sixNodeSignedEndpointReturnedUpperRoot_origin
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder
  have hdenCurrent0 :
      sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot origin - lam gamma ≠ 0 := by
    rw [hcurrentUpper0]
    linarith
  have hdenReturn0 :
      sixNodeSignedEndpointReturnedUpperRoot
        lam base gamma beta pivot origin - lam gamma ≠ 0 := by
    rw [hreturnedUpper0]
    linarith
  change AnalyticAt ℝ
    (((fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) gamma) *
          (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (T p) gamma)) /
        (fun p ↦ sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot p - lam gamma) -
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) gamma) /
        (fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot p - lam gamma)) origin
  exact ((hmult.mul hratioReturn).div hdenReturn hdenReturn0).sub
    (hratioCurrent.div hdenCurrent hdenCurrent0)

theorem analyticAt_sixNodeSignedEndpointUpperAnalyticOuterQuotient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperAnalyticOuterQuotient
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let T := fun p ↦ threeStepWeightReturn lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeSignedEndpointWeight base gamma beta pivot origin
  have hT : AnalyticAt ℝ T origin := by
    simpa only [T, W] using
      analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
        lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hfixedReturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hW0 : W origin = base := by
    simpa only [W, origin, sixNodeSignedEndpointWeight_origin]
  have hT0 : T origin = base := by
    dsimp only [T]
    rw [hW0, hfixedReturn]
  have hmultOuter := analyticAt_sixNodeTwoBlockEndpointMultiplier
    beta hdet henergy hdetNext henergyNext
  have hmult : AnalyticAt ℝ
      (fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) beta) origin := by
    have hmultAt : AnalyticAt ℝ
        (fun v ↦ sixNodeTwoBlockEndpointMultiplier lam v beta) (W origin) := by
      rw [hW0]
      exact hmultOuter
    exact hmultAt.comp hW
  have hratioCurrentOuter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
    beta hlam hdet henergy
  have hratioCurrent : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) beta)
      origin := by
    have hratioAt : AnalyticAt ℝ
        (fun v ↦ sixNodeEndpointQuadraticRecoveryRatio lam v beta)
        (W origin) := by
      rw [hW0]
      exact hratioCurrentOuter
    exact hratioAt.comp hW
  have hratioReturnOuter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
    beta hlam hdet henergy
  have hratioReturn : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (T p) beta)
      origin := by
    have hratioAt : AnalyticAt ℝ
        (fun v ↦ sixNodeEndpointQuadraticRecoveryRatio lam v beta)
        (T origin) := by
      rw [hT0]
      exact hratioReturnOuter
    exact hratioAt.comp (f := T) hT
  have hcurrentLower := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hreturnedLower := analyticAt_sixNodeSignedEndpointReturnedLowerRoot
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
  have hdenCurrent : AnalyticAt ℝ
      (fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot p - lam beta) origin :=
    hcurrentLower.sub analyticAt_const
  have hdenReturn : AnalyticAt ℝ
      (fun p ↦ sixNodeSignedEndpointReturnedLowerRoot
        lam base gamma beta pivot p - lam beta) origin :=
    hreturnedLower.sub analyticAt_const
  have hcurrentLower0 := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hreturnedLower0 := sixNodeSignedEndpointReturnedLowerRoot_origin
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder
  have hdenCurrent0 :
      sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot origin - lam beta ≠ 0 := by
    rw [hcurrentLower0]
    linarith
  have hdenReturn0 :
      sixNodeSignedEndpointReturnedLowerRoot
        lam base gamma beta pivot origin - lam beta ≠ 0 := by
    rw [hreturnedLower0]
    linarith
  change AnalyticAt ℝ
    (((fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) beta) *
          (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (T p) beta)) /
        (fun p ↦ sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot p - lam beta) -
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) beta) /
        (fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot p - lam beta)) origin
  exact ((hmult.mul hratioReturn).div hdenReturn hdenReturn0).sub
    (hratioCurrent.div hdenCurrent hdenCurrent0)

/-! ## Exact algebraic factorization on the regular locus -/

/-- On the locus where both recovered quadratics have real separated roots,
the lower root increment is the lower endpoint weight times the explicit
analytic quotient.  This is just endpoint recovery followed by factorization
of the monic quadratic; no smooth division is used. -/
theorem sixNodeSignedEndpointLowerRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p) ≠ 0)
    (hdetReturn : (finiteMomentGram 3 lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))).det ≠ 0)
    (henergyReturn : threeStepWeightEnergy lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p)) ≠ 0)
    (hdisc : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot p))
    (hdiscReturn : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot p))
    (hsep : sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot p - lam gamma ≠ 0)
    (hsepReturn : sixNodeSignedEndpointReturnedUpperRoot
        lam base gamma beta pivot p - lam gamma ≠ 0) :
    sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot p =
      sixNodeSignedEndpointWeight base gamma beta pivot p gamma *
        sixNodeSignedEndpointLowerAnalyticOuterQuotient
          lam base gamma beta pivot p := by
  let w := sixNodeSignedEndpointWeight base gamma beta pivot p
  let wReturn := threeStepWeightReturn lam w
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot p
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot p
  let rhoReturn := sixNodeSignedEndpointReturnedLowerRoot
    lam base gamma beta pivot p
  let sigmaReturn := sixNodeSignedEndpointReturnedUpperRoot
    lam base gamma beta pivot p
  let ratio := sixNodeEndpointQuadraticRecoveryRatio lam w gamma
  let ratioReturn := sixNodeEndpointQuadraticRecoveryRatio
    lam wReturn gamma
  let mult := sixNodeTwoBlockEndpointMultiplier lam w gamma
  have hfactor := sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
    hlam hdet henergy hdisc (lam gamma)
  have hfactorReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
      hlam hdetReturn henergyReturn hdiscReturn (lam gamma)
  have hrecovery :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdet henergy gamma
  have hrecoveryReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdetReturn henergyReturn gamma
  have hweightReturn :=
    threeStepWeightReturn_apply_eq_mul_sixNodeTwoBlockEndpointMultiplier
      lam w gamma
  have hcurrentProduct :
      (rho - lam gamma) * (sigma - lam gamma) = w gamma * ratio := by
    calc
      (rho - lam gamma) * (sigma - lam gamma) =
          (lam gamma - rho) * (lam gamma - sigma) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam w).eval (lam gamma) := by
        simpa only [w, rho, sigma,
          sixNodeSignedEndpointCurrentLowerRoot,
          sixNodeSignedEndpointCurrentUpperRoot,
          sixNodeSignedEndpointCurrentQuadraticCoefficients] using
            hfactor.symm
      _ = w gamma * ratio := by
        simpa only [w, ratio] using hrecovery
  have hreturnProduct :
      (rhoReturn - lam gamma) * (sigmaReturn - lam gamma) =
        w gamma * (mult * ratioReturn) := by
    calc
      (rhoReturn - lam gamma) * (sigmaReturn - lam gamma) =
          (lam gamma - rhoReturn) * (lam gamma - sigmaReturn) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam wReturn).eval
          (lam gamma) := by
        simpa only [w, wReturn, rhoReturn, sigmaReturn,
          sixNodeSignedEndpointReturnedLowerRoot,
          sixNodeSignedEndpointReturnedUpperRoot,
          sixNodeSignedEndpointReturnedQuadraticCoefficients] using
            hfactorReturn.symm
      _ = wReturn gamma * ratioReturn := by
        simpa only [wReturn, ratioReturn] using hrecoveryReturn
      _ = w gamma * (mult * ratioReturn) := by
        rw [show wReturn gamma = w gamma * mult by
          simpa only [wReturn, mult] using hweightReturn]
        ring
  have hcurrentMove :
      rho - lam gamma = w gamma * ratio / (sigma - lam gamma) :=
    (eq_div_iff (by simpa only [sigma] using hsep)).2 hcurrentProduct
  have hreturnMove :
      rhoReturn - lam gamma =
        w gamma * (mult * ratioReturn) /
          (sigmaReturn - lam gamma) :=
    (eq_div_iff (by simpa only [sigmaReturn] using hsepReturn)).2
      hreturnProduct
  change rhoReturn - rho = w gamma *
    (mult * ratioReturn / (sigmaReturn - lam gamma) -
      ratio / (sigma - lam gamma))
  rw [show rhoReturn - rho =
      (rhoReturn - lam gamma) - (rho - lam gamma) by ring,
    hreturnMove, hcurrentMove]
  ring

/-- Reflected exact algebraic factorization for the upper root. -/
theorem sixNodeSignedEndpointUpperRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p) ≠ 0)
    (hdetReturn : (finiteMomentGram 3 lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))).det ≠ 0)
    (henergyReturn : threeStepWeightEnergy lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p)) ≠ 0)
    (hdisc : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot p))
    (hdiscReturn : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot p))
    (hsep : sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot p - lam beta ≠ 0)
    (hsepReturn : sixNodeSignedEndpointReturnedLowerRoot
        lam base gamma beta pivot p - lam beta ≠ 0) :
    sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot p =
      sixNodeSignedEndpointWeight base gamma beta pivot p beta *
        sixNodeSignedEndpointUpperAnalyticOuterQuotient
          lam base gamma beta pivot p := by
  let w := sixNodeSignedEndpointWeight base gamma beta pivot p
  let wReturn := threeStepWeightReturn lam w
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot p
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot p
  let rhoReturn := sixNodeSignedEndpointReturnedLowerRoot
    lam base gamma beta pivot p
  let sigmaReturn := sixNodeSignedEndpointReturnedUpperRoot
    lam base gamma beta pivot p
  let ratio := sixNodeEndpointQuadraticRecoveryRatio lam w beta
  let ratioReturn := sixNodeEndpointQuadraticRecoveryRatio
    lam wReturn beta
  let mult := sixNodeTwoBlockEndpointMultiplier lam w beta
  have hfactor := sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
    hlam hdet henergy hdisc (lam beta)
  have hfactorReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
      hlam hdetReturn henergyReturn hdiscReturn (lam beta)
  have hrecovery :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdet henergy beta
  have hrecoveryReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdetReturn henergyReturn beta
  have hweightReturn :=
    threeStepWeightReturn_apply_eq_mul_sixNodeTwoBlockEndpointMultiplier
      lam w beta
  have hcurrentProduct :
      (sigma - lam beta) * (rho - lam beta) = w beta * ratio := by
    calc
      (sigma - lam beta) * (rho - lam beta) =
          (lam beta - rho) * (lam beta - sigma) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam w).eval (lam beta) := by
        simpa only [w, rho, sigma,
          sixNodeSignedEndpointCurrentLowerRoot,
          sixNodeSignedEndpointCurrentUpperRoot,
          sixNodeSignedEndpointCurrentQuadraticCoefficients] using
            hfactor.symm
      _ = w beta * ratio := by
        simpa only [w, ratio] using hrecovery
  have hreturnProduct :
      (sigmaReturn - lam beta) * (rhoReturn - lam beta) =
        w beta * (mult * ratioReturn) := by
    calc
      (sigmaReturn - lam beta) * (rhoReturn - lam beta) =
          (lam beta - rhoReturn) * (lam beta - sigmaReturn) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam wReturn).eval
          (lam beta) := by
        simpa only [w, wReturn, rhoReturn, sigmaReturn,
          sixNodeSignedEndpointReturnedLowerRoot,
          sixNodeSignedEndpointReturnedUpperRoot,
          sixNodeSignedEndpointReturnedQuadraticCoefficients] using
            hfactorReturn.symm
      _ = wReturn beta * ratioReturn := by
        simpa only [wReturn, ratioReturn] using hrecoveryReturn
      _ = w beta * (mult * ratioReturn) := by
        rw [show wReturn beta = w beta * mult by
          simpa only [wReturn, mult] using hweightReturn]
        ring
  have hcurrentMove :
      sigma - lam beta = w beta * ratio / (rho - lam beta) :=
    (eq_div_iff (by simpa only [rho] using hsep)).2 hcurrentProduct
  have hreturnMove :
      sigmaReturn - lam beta =
        w beta * (mult * ratioReturn) /
          (rhoReturn - lam beta) :=
    (eq_div_iff (by simpa only [rhoReturn] using hsepReturn)).2
      hreturnProduct
  change sigmaReturn - sigma = w beta *
    (mult * ratioReturn / (rhoReturn - lam beta) -
      ratio / (rho - lam beta))
  rw [show sigmaReturn - sigma =
      (sigmaReturn - lam beta) - (sigma - lam beta) by ring,
    hreturnMove, hcurrentMove]
  ring

/-- Near the separated fixed zero section the two discriminants stay positive,
and each labelled root stays separated from the opposite endpoint.  These are
exactly the open conditions needed by the explicit quotient formulas. -/
theorem eventually_sixNodeSignedEndpoint_discriminants_positive_and_opposite_separated
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p in nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta),
      0 < sixNodeQuadraticDiscriminant
        (sixNodeSignedEndpointCurrentQuadraticCoefficients
          lam base gamma beta pivot p) ∧
      0 < sixNodeQuadraticDiscriminant
        (sixNodeSignedEndpointReturnedQuadraticCoefficients
          lam base gamma beta pivot p) ∧
      sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot p - lam gamma ≠ 0 ∧
      sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot p - lam gamma ≠ 0 ∧
      sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot p - lam beta ≠ 0 ∧
      sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot p - lam beta ≠ 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let currentCoeff := sixNodeSignedEndpointCurrentQuadraticCoefficients
    lam base gamma beta pivot
  let returnedCoeff := sixNodeSignedEndpointReturnedQuadraticCoefficients
    lam base gamma beta pivot
  have hcurrentCoeff : ContinuousAt currentCoeff origin :=
    (analyticAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy).continuousAt
  have hreturnedCoeff : ContinuousAt returnedCoeff origin :=
    (analyticAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed).continuousAt
  have hcurrentZero : ContinuousAt (fun p ↦ currentCoeff p 0) origin :=
    (continuous_apply (0 : Fin 2)).continuousAt.comp' hcurrentCoeff
  have hcurrentOne : ContinuousAt (fun p ↦ currentCoeff p 1) origin :=
    (continuous_apply (1 : Fin 2)).continuousAt.comp' hcurrentCoeff
  have hreturnedZero : ContinuousAt (fun p ↦ returnedCoeff p 0) origin :=
    (continuous_apply (0 : Fin 2)).continuousAt.comp' hreturnedCoeff
  have hreturnedOne : ContinuousAt (fun p ↦ returnedCoeff p 1) origin :=
    (continuous_apply (1 : Fin 2)).continuousAt.comp' hreturnedCoeff
  have hdiscCurrentCont : ContinuousAt
      (fun p ↦ sixNodeQuadraticDiscriminant (currentCoeff p)) origin := by
    unfold sixNodeQuadraticDiscriminant
    exact (hcurrentOne.pow 2).sub (continuousAt_const.mul hcurrentZero)
  have hdiscReturnedCont : ContinuousAt
      (fun p ↦ sixNodeQuadraticDiscriminant (returnedCoeff p)) origin := by
    unfold sixNodeQuadraticDiscriminant
    exact (hreturnedOne.pow 2).sub (continuousAt_const.mul hreturnedZero)
  have hdiscCurrent0 :
      0 < sixNodeQuadraticDiscriminant (currentCoeff origin) := by
    rw [show sixNodeQuadraticDiscriminant (currentCoeff origin) =
        (lam beta - lam gamma) ^ 2 by
      simpa only [currentCoeff, origin] using
        sixNodeSignedEndpointCurrentQuadraticDiscriminant_origin
          (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta]
    nlinarith
  have hdiscReturned0 :
      0 < sixNodeQuadraticDiscriminant (returnedCoeff origin) := by
    rw [show sixNodeQuadraticDiscriminant (returnedCoeff origin) =
        (lam beta - lam gamma) ^ 2 by
      simpa only [returnedCoeff, origin] using
        sixNodeSignedEndpointReturnedQuadraticDiscriminant_origin
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
          hgb hbaseGamma hbaseBeta]
    nlinarith
  have hdiscCurrentEventually : ∀ᶠ p in nhds origin,
      0 < sixNodeQuadraticDiscriminant (currentCoeff p) :=
    hdiscCurrentCont (eventually_gt_nhds hdiscCurrent0)
  have hdiscReturnedEventually : ∀ᶠ p in nhds origin,
      0 < sixNodeQuadraticDiscriminant (returnedCoeff p) :=
    hdiscReturnedCont (eventually_gt_nhds hdiscReturned0)
  have hcurrentUpper :=
    (analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta).continuousAt
  have hreturnedUpper :=
    (analyticAt_sixNodeSignedEndpointReturnedUpperRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).continuousAt
  have hcurrentLower :=
    (analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta).continuousAt
  have hreturnedLower :=
    (analyticAt_sixNodeSignedEndpointReturnedLowerRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).continuousAt
  have hcurrentUpper0 := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hreturnedUpper0 := sixNodeSignedEndpointReturnedUpperRoot_origin
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder
  have hcurrentLower0 := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hreturnedLower0 := sixNodeSignedEndpointReturnedLowerRoot_origin
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder
  have hcurrentUpperSep0 :
      sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot origin - lam gamma ≠ 0 := by
    rw [hcurrentUpper0]
    linarith
  have hreturnedUpperSep0 :
      sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot origin - lam gamma ≠ 0 := by
    rw [hreturnedUpper0]
    linarith
  have hcurrentLowerSep0 :
      sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot origin - lam beta ≠ 0 := by
    rw [hcurrentLower0]
    linarith
  have hreturnedLowerSep0 :
      sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot origin - lam beta ≠ 0 := by
    rw [hreturnedLower0]
    linarith
  have hcurrentUpperSep : ∀ᶠ p in nhds origin,
      sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot p - lam gamma ≠ 0 :=
    (hcurrentUpper.sub continuousAt_const)
      (eventually_ne_nhds hcurrentUpperSep0)
  have hreturnedUpperSep : ∀ᶠ p in nhds origin,
      sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot p - lam gamma ≠ 0 :=
    (hreturnedUpper.sub continuousAt_const)
      (eventually_ne_nhds hreturnedUpperSep0)
  have hcurrentLowerSep : ∀ᶠ p in nhds origin,
      sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot p - lam beta ≠ 0 :=
    (hcurrentLower.sub continuousAt_const)
      (eventually_ne_nhds hcurrentLowerSep0)
  have hreturnedLowerSep : ∀ᶠ p in nhds origin,
      sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot p - lam beta ≠ 0 :=
    (hreturnedLower.sub continuousAt_const)
      (eventually_ne_nhds hreturnedLowerSep0)
  filter_upwards [hdiscCurrentEventually, hdiscReturnedEventually,
      hcurrentUpperSep, hreturnedUpperSep, hcurrentLowerSep,
      hreturnedLowerSep] with p hpCurrentDisc hpReturnedDisc
      hpCurrentUpper hpReturnedUpper hpCurrentLower hpReturnedLower
  exact ⟨hpCurrentDisc, hpReturnedDisc, hpCurrentUpper, hpReturnedUpper,
    hpCurrentLower, hpReturnedLower⟩

/-- The explicit lower factorization holds throughout a neighborhood of the
signed-chart origin. -/
theorem eventually_sixNodeSignedEndpointLowerRootIncrement_eq_weight_mul_analyticOuterQuotient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p in nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta),
      sixNodeSignedEndpointLowerRootIncrement
          lam base gamma beta pivot p =
        sixNodeSignedEndpointWeight base gamma beta pivot p gamma *
          sixNodeSignedEndpointLowerAnalyticOuterQuotient
            lam base gamma beta pivot p := by
  have hregular := eventually_sixNodeSignedEndpoint_current_return_regular
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hopen :=
    eventually_sixNodeSignedEndpoint_discriminants_positive_and_opposite_separated
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  filter_upwards [hregular, hopen] with p hp ho
  exact
    sixNodeSignedEndpointLowerRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
      hlam p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 ho.1.le ho.2.1.le
        ho.2.2.1 ho.2.2.2.1

/-- Reflected upper factorization throughout the same neighborhood. -/
theorem eventually_sixNodeSignedEndpointUpperRootIncrement_eq_weight_mul_analyticOuterQuotient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p in nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta),
      sixNodeSignedEndpointUpperRootIncrement
          lam base gamma beta pivot p =
        sixNodeSignedEndpointWeight base gamma beta pivot p beta *
          sixNodeSignedEndpointUpperAnalyticOuterQuotient
            lam base gamma beta pivot p := by
  have hregular := eventually_sixNodeSignedEndpoint_current_return_regular
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hopen :=
    eventually_sixNodeSignedEndpoint_discriminants_positive_and_opposite_separated
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  filter_upwards [hregular, hopen] with p hp ho
  exact
    sixNodeSignedEndpointUpperRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
      hlam p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 ho.1.le ho.2.1.le
        ho.2.2.2.2.1 ho.2.2.2.2.2

/-! ## Parameterized analytic square factors -/

/-- The lower explicit quotient with the lower signed amplitude placed in the
last coordinate, matching the parameterized collision interfaces. -/
def sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ :=
  fun p ↦ sixNodeSignedEndpointLowerAnalyticOuterQuotient
    lam base gamma beta pivot (p.1.1, (p.2, p.1.2))

/-- Reflected parameterized upper explicit quotient. -/
def sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ :=
  fun p ↦ sixNodeSignedEndpointUpperAnalyticOuterQuotient
    lam base gamma beta pivot (p.1.1, (p.1.2, p.2))

theorem analyticAt_sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
        lam base gamma beta pivot) 0 := by
  let embed : SixNodeSignedEndpointLowerPassive gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1.1, (p.2, p.1.2))
  have hp1 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦ p.1) 0 :=
    analyticAt_fst
  have hp11 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦ p.1.1) 0 :=
    analyticAt_fst.comp hp1
  have hp12 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦ p.1.2) 0 :=
    analyticAt_snd.comp hp1
  have hp2 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦ p.2) 0 :=
    analyticAt_snd
  have hembed : AnalyticAt ℝ embed 0 := by
    exact hp11.prod (hp2.prod hp12)
  have hembed0 : embed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houter :=
    analyticAt_sixNodeSignedEndpointLowerAnalyticOuterQuotient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerAnalyticOuterQuotient
        lam base gamma beta pivot) (embed 0) := by
    simpa only [hembed0] using houter
  change AnalyticAt ℝ
    (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦
      sixNodeSignedEndpointLowerAnalyticOuterQuotient
        lam base gamma beta pivot (p.1.1, (p.2, p.1.2))) 0
  exact houterAt.comp (f := embed) hembed

theorem analyticAt_sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
        lam base gamma beta pivot) 0 := by
  let embed : SixNodeSignedEndpointUpperPassive gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1.1, (p.1.2, p.2))
  have hp1 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦ p.1) 0 :=
    analyticAt_fst
  have hp11 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦ p.1.1) 0 :=
    analyticAt_fst.comp hp1
  have hp12 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦ p.1.2) 0 :=
    analyticAt_snd.comp hp1
  have hp2 : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦ p.2) 0 :=
    analyticAt_snd
  have hembed : AnalyticAt ℝ embed 0 := by
    exact hp11.prod (hp12.prod hp2)
  have hembed0 : embed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houter :=
    analyticAt_sixNodeSignedEndpointUpperAnalyticOuterQuotient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperAnalyticOuterQuotient
        lam base gamma beta pivot) (embed 0) := by
    simpa only [hembed0] using houter
  change AnalyticAt ℝ
    (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦
      sixNodeSignedEndpointUpperAnalyticOuterQuotient
        lam base gamma beta pivot (p.1.1, (p.1.2, p.2))) 0
  exact houterAt.comp (f := embed) hembed

/-- Analytic strengthening of the lower `C⁴` outer-square factor. -/
theorem exists_sixNodeSignedEndpointLowerRootIncrement_sq_factor_analyticAt
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∃ q : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ p in nhds
          (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
        sixNodeSignedEndpointLowerRootIncrementParameterized
            lam base gamma beta pivot p = p.2 ^ 2 * q p := by
  let q :=
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  refine ⟨q, ?_, ?_⟩
  · exact
      analyticAt_sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
  · let embed : SixNodeSignedEndpointLowerPassive gamma beta × ℝ →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
      fun p ↦ (p.1.1, (p.2, p.1.2))
    have hembed : ContinuousAt embed 0 := by
      dsimp only [embed]
      fun_prop
    have hembed0 : embed 0 =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rfl
    have hembedT : Tendsto embed (nhds 0)
        (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
      simpa only [hembed0] using hembed.tendsto
    have hfactor :=
      eventually_sixNodeSignedEndpointLowerRootIncrement_eq_weight_mul_analyticOuterQuotient
        (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
    have hpull := hembedT.eventually hfactor
    filter_upwards [hpull] with p hp
    simpa only [q, embed,
      sixNodeSignedEndpointLowerRootIncrementParameterized,
      sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized,
      sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp] using hp

/-- Reflected analytic strengthening of the upper outer-square factor. -/
theorem exists_sixNodeSignedEndpointUpperRootIncrement_sq_factor_analyticAt
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∃ q : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ p in nhds
          (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
        sixNodeSignedEndpointUpperRootIncrementParameterized
            lam base gamma beta pivot p = p.2 ^ 2 * q p := by
  let q :=
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  refine ⟨q, ?_, ?_⟩
  · exact
      analyticAt_sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
  · let embed : SixNodeSignedEndpointUpperPassive gamma beta × ℝ →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
      fun p ↦ (p.1.1, (p.1.2, p.2))
    have hembed : ContinuousAt embed 0 := by
      dsimp only [embed]
      fun_prop
    have hembed0 : embed 0 =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rfl
    have hembedT : Tendsto embed (nhds 0)
        (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
      simpa only [hembed0] using hembed.tendsto
    have hfactor :=
      eventually_sixNodeSignedEndpointUpperRootIncrement_eq_weight_mul_analyticOuterQuotient
        (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
    have hpull := hembedT.eventually hfactor
    filter_upwards [hpull] with p hp
    simpa only [q, embed,
      sixNodeSignedEndpointUpperRootIncrementParameterized,
      sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized,
      sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp] using hp

end

end ProofProject
