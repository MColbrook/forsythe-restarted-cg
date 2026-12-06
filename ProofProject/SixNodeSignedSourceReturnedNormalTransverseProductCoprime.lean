module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnPositiveProducts
public import ProofProject.SixNodeCompletionSignedEndpointSourceAdapter
public import ProofProject.SixNodeMovingRootTaylor
public import ProofProject.SubmersionSquareDivision

@[expose] public section


/-!
# The product identity on the coprime positive sheet

This module compares the canonical signed-amplitude square coefficient
constructed from the germ with the root-gap coefficient from
the fixed-sheet curvature calculation. The comparison is first made at a
strictly positive coprime fixed weight and is then continued to the
two-amplitude corner.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology Interval

set_option maxHeartbeats 8000000

/-! ## Elementary source reconstruction -/

/-- On the positive signed sheet, the direct source extracted from a
reconstructed weight is the original signed source. -/
theorem sixNodeSignedEndpointSourceOfWeight_parameterizedWeight_eq
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (s : SixNodeSignedEndpointParameterizedSource gamma beta)
    (hx : 0 ≤ s.1.1) (hy : 0 ≤ s.1.2) :
    sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot s)
        (sum_sixNodeSignedEndpointWeight hbaseSum gamma beta pivot
          (s.2, s.1)) =
      s := by
  apply Prod.ext
  · apply Prod.ext
    · change Real.sqrt
          (sixNodeSignedEndpointWeight base gamma beta pivot
            (s.2, s.1) gamma) = s.1.1
      rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp]
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
    · change Real.sqrt
          (sixNodeSignedEndpointWeight base gamma beta pivot
            (s.2, s.1) beta) = s.1.2
      rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp]
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hy]
  · apply Subtype.ext
    funext i
    simp only [sixNodeSignedEndpointSourceOfWeight,
      sixNodeSignedEndpointRetainedOfWeight]
    change sixNodeSignedEndpointRetainedRaw base gamma beta pivot
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot s) i = s.2.1 i
    simp only [sixNodeSignedEndpointRetainedRaw,
      sixNodeSignedEndpointParameterizedWeight,
      sixNodeSignedEndpointWeight, Pi.sub_apply, Pi.add_apply]
    have hsumZero := s.2.property.1
    have hgammaZero := s.2.property.2.1
    have hbetaZero := s.2.property.2.2
    simp only [Pi.single_apply]
    split_ifs with hig hib hip hig' hib' hip'
    all_goals subst_vars <;> simp_all
    all_goals ring

/-- The direct signed source varies continuously with a continuously
varying probability weight.  The mass proof is propositionally irrelevant. -/
theorem continuousAt_sixNodeSignedEndpointSourceOfWeight
    {E : Type*} [TopologicalSpace E]
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {W : E → Fin 6 → ℝ} {x : E}
    (hW : ContinuousAt W x)
    (hWSum : ∀ z, ∑ i : Fin 6, W z i = 1) :
    ContinuousAt
      (fun z ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (W z) (hWSum z)) x := by
  have hcoord (i : Fin 6) : ContinuousAt (fun z ↦ W z i) x :=
    (continuousAt_apply i (W x)).tendsto.comp hW.tendsto
  have hretained : ContinuousAt
      (fun z ↦ sixNodeSignedEndpointRetainedOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (W z) (hWSum z)) x := by
    change Tendsto
      (fun z ↦ sixNodeSignedEndpointRetainedOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (W z) (hWSum z)) (nhds x)
      (nhds (sixNodeSignedEndpointRetainedOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (W x) (hWSum x)))
    rw [tendsto_subtype_rng]
    exact (continuous_sixNodeSignedEndpointRetainedRaw
      base gamma beta pivot).continuousAt.tendsto.comp hW.tendsto
  have hsqrtCoord (i : Fin 6) :
      ContinuousAt (fun z ↦ Real.sqrt (W z i)) x :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (hcoord i).tendsto
  exact ((hsqrtCoord gamma).prodMk (hsqrtCoord beta)).prodMk hretained

theorem continuousAt_sixNodeSignedEndpointLowerRawSourceOfWeight
    {E : Type*} [TopologicalSpace E]
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {W : E → Fin 6 → ℝ} {x : E}
    (hW : ContinuousAt W x)
    (hWSum : ∀ z, ∑ i : Fin 6, W z i = 1) :
    ContinuousAt
      (fun z ↦ sixNodeSignedEndpointLowerRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (W z) (hWSum z)) x := by
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun source ↦ ((source.2, source.1.1), source.1.2)
  have hreorder : Continuous reorder := by
    dsimp only [reorder]
    fun_prop
  have hsource := continuousAt_sixNodeSignedEndpointSourceOfWeight
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hW hWSum
  exact hreorder.continuousAt.tendsto.comp hsource.tendsto

theorem continuousAt_sixNodeSignedEndpointUpperRawSourceOfWeight
    {E : Type*} [TopologicalSpace E]
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {W : E → Fin 6 → ℝ} {x : E}
    (hW : ContinuousAt W x)
    (hWSum : ∀ z, ∑ i : Fin 6, W z i = 1) :
    ContinuousAt
      (fun z ↦ sixNodeSignedEndpointUpperRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (W z) (hWSum z)) x := by
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun source ↦ ((source.2, source.1.2), source.1.1)
  have hreorder : Continuous reorder := by
    dsimp only [reorder]
    fun_prop
  have hsource := continuousAt_sixNodeSignedEndpointSourceOfWeight
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hW hWSum
  exact hreorder.continuousAt.tendsto.comp hsource.tendsto

/-! ## The signed source along a pure-normal weight curve -/

/-- Actual fixed-sheet weight curve with lower root value fixed at zero and
upper root value equal to the scalar parameter. -/
noncomputable def sixNodeLowerPureNormalWeightCurve
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma s : ℝ) : Fin 6 → ℝ :=
  sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![0, 1]) s

/-- Reflected pure-lower root-value weight curve. -/
noncomputable def sixNodeUpperPureNormalWeightCurve
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma s : ℝ) : Fin 6 → ℝ :=
  sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![1, 0]) s

theorem sixNodeLowerPureNormalWeightCurve_sum
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma s : ℝ) :
    ∑ i : Fin 6, sixNodeLowerPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime rho sigma s i = 1 := by
  exact sixNodeActualPureNormalWeightCurve_sum
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![0, 1]) s

theorem sixNodeUpperPureNormalWeightCurve_sum
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma s : ℝ) :
    ∑ i : Fin 6, sixNodeUpperPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime rho sigma s i = 1 := by
  exact sixNodeActualPureNormalWeightCurve_sum
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![1, 0]) s

@[simp]
theorem sixNodeLowerPureNormalWeightCurve_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeLowerPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime rho sigma 0 = w := by
  simp [sixNodeLowerPureNormalWeightCurve]

@[simp]
theorem sixNodeUpperPureNormalWeightCurve_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeUpperPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime rho sigma 0 = w := by
  simp [sixNodeUpperPureNormalWeightCurve]

theorem continuousAt_sixNodeLowerPureNormalWeightCurve
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContinuousAt (sixNodeLowerPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  exact (contDiffAt_sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![0, 1])).continuousAt

theorem continuousAt_sixNodeUpperPureNormalWeightCurve
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContinuousAt (sixNodeUpperPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  exact (contDiffAt_sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![1, 0])).continuousAt

theorem sixNodeRootValueNormalFibre_smul_eq_coordinateLine
    (lam w : Fin 6 → ℝ) (rho sigma s : ℝ) (z : Fin 2 → ℝ) :
    sixNodeRootValueNormalFibre lam w rho sigma (s • z) =
      sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
        (sixNodePureNormalCoordinateDirection
          (sixNodeAffineFromRootValues rho sigma z)) s := by
  unfold sixNodeRootValueNormalFibre sixNodeCoordinateLine
  rw [sixNodeRootValueCoordinateDirection_apply,
    sixNodeAffineFromRootValues_smul,
    sixNodePureNormalCoordinateDirection_smul]

theorem sixNodeSignedEndpointLowerRawReturnedNormal_sourceOfWeight_eq
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1)
    (hwGamma : 0 ≤ w gamma) (hwBeta : 0 ≤ w beta) :
    sixNodeSignedEndpointLowerRawReturnedNormal lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwSum) =
      sixNodeActualWeightMovingLowerRootNormalReturn lam w := by
  have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwGamma hwBeta
  apply congrArg (sixNodeActualWeightMovingLowerRootNormalReturn lam) at hweight
  simpa [sixNodeSignedEndpointLowerRawReturnedNormal,
    sixNodeSignedEndpointReturnedLowerMovingNormal,
    sixNodeSignedEndpointLowerRawSourceOfWeight,
    sixNodeSignedEndpointLowerRawColonPack,
    sixNodeSignedEndpointParameterizedWeight] using hweight

theorem sixNodeSignedEndpointUpperRawReturnedNormal_sourceOfWeight_eq
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1)
    (hwGamma : 0 ≤ w gamma) (hwBeta : 0 ≤ w beta) :
    sixNodeSignedEndpointUpperRawReturnedNormal lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwSum) =
      sixNodeActualWeightMovingUpperRootNormalReturn lam w := by
  have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwGamma hwBeta
  apply congrArg (sixNodeActualWeightMovingUpperRootNormalReturn lam) at hweight
  simpa [sixNodeSignedEndpointUpperRawReturnedNormal,
    sixNodeSignedEndpointReturnedUpperMovingNormal,
    sixNodeSignedEndpointUpperRawSourceOfWeight,
    sixNodeSignedEndpointUpperRawColonPack,
    sixNodeSignedEndpointParameterizedWeight] using hweight

/-- Coprimality is open at any regular current/next pair.  This is the
boundary-compatible version of the positive-sheet openness lemma. -/
theorem eventually_sixNodeCanonicalCubics_coprime_of_regular_coprime
    {lam base : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    ∀ᶠ v in nhds base,
      IsCoprime (sixNodeCanonicalCubic lam v)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) := by
  let R : (Fin 6 → ℝ) → ℝ := fun v ↦
    Polynomial.resultant
      (sixNodeCanonicalCubic lam v)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) 3 3
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) base :=
    contDiffAt_threeStepWeightMap lam hdet henergy
  have hRcontinuous : ContinuousAt R base := by
    apply continuousAt_polynomial_resultant_of_continuousAt_coefficients
    · intro k
      exact (contDiffAt_sixNodeCanonicalCubic_coeff hdet k).continuousAt
    · intro k
      exact ((contDiffAt_sixNodeCanonicalCubic_coeff hdetNext k).comp
        base hmap).continuousAt
  have hRbase : R base ≠ 0 := by
    have h := Polynomial.resultant_ne_zero
      (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) hcoprime
    simpa only [R,
      (sixNodeCanonicalCubic_isMonicOfDegree lam base).natDegree_eq,
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam base)).natDegree_eq] using h
  filter_upwards [hRcontinuous.eventually_ne hRbase] with v hv
  let P := sixNodeCanonicalCubic lam v
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam v)
  have hP : Polynomial.IsMonicOfDegree P 3 := by
    simpa only [P] using sixNodeCanonicalCubic_isMonicOfDegree lam v
  have hQ : Polynomial.IsMonicOfDegree Q 3 := by
    simpa only [Q] using
      sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam v)
  have hv' : Polynomial.resultant P Q ≠ 0 := by
    simpa only [R, P, Q, hP.natDegree_eq, hQ.natDegree_eq] using hv
  by_contra hnot
  exact hv' (Polynomial.resultant_eq_zero_iff.mpr
    ⟨Or.inl hP.monic.ne_zero, hnot⟩)

theorem continuousAt_sixNodeCanonicalCubic_eval_comp
    {E : Type*} [TopologicalSpace E]
    {lam : Fin 6 → ℝ} {W : E → Fin 6 → ℝ} {r : E → ℝ} {x : E}
    (hW : ContinuousAt W x) (hr : ContinuousAt r x)
    (hdet : (finiteMomentGram 3 lam (W x)).det ≠ 0) :
    ContinuousAt (fun z ↦ (sixNodeCanonicalCubic lam (W z)).eval (r z)) x := by
  have hc (n : ℕ) : ContinuousAt
      (fun z ↦ (sixNodeCanonicalCubic lam (W z)).coeff n) x :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet n).continuousAt.comp hW
  have hraw : ContinuousAt (fun z ↦
      r z ^ 3 + (sixNodeCanonicalCubic lam (W z)).coeff 2 * r z ^ 2 +
        ((sixNodeCanonicalCubic lam (W z)).coeff 1 * r z +
          (sixNodeCanonicalCubic lam (W z)).coeff 0)) x :=
    ((hr.pow 3).add ((hc 2).mul (hr.pow 2))).add
      (((hc 1).mul hr).add (hc 0))
  have hfun : (fun z ↦ (sixNodeCanonicalCubic lam (W z)).eval (r z)) =
      fun z ↦ r z ^ 3 +
        (sixNodeCanonicalCubic lam (W z)).coeff 2 * r z ^ 2 +
        ((sixNodeCanonicalCubic lam (W z)).coeff 1 * r z +
        (sixNodeCanonicalCubic lam (W z)).coeff 0) := by
    funext z
    rw [monicCubic_eval_eq_coefficients
      (sixNodeCanonicalCubic_isMonicOfDegree lam (W z))]
    ring
  rw [hfun]
  exact hraw

theorem continuousAt_sixNodeLowerReturnedNormalRegularized_comp
    {E : Type*} [TopologicalSpace E]
    {lam : Fin 6 → ℝ} {W : E → Fin 6 → ℝ}
    {rho sigma : E → ℝ} {x : E}
    (hW : ContinuousAt W x) (hrho : ContinuousAt rho x)
    (hsigma : ContinuousAt sigma x)
    (hdet : (finiteMomentGram 3 lam (W x)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam (W x) ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam (W x))).det ≠ 0)
    (hPrho : (sixNodeCanonicalCubic lam (W x)).eval (rho x) ≠ 0)
    (hQrho : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam (W x))).eval (rho x) ≠ 0)
    (hrs : sigma x - rho x ≠ 0) :
    ContinuousAt (fun z ↦
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W z))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W z)))
          (threeStepWeightEnergy lam (W z)) (rho z) (sigma z)) x := by
  have hmap : ContinuousAt (fun z ↦ threeStepWeightMap lam (W z)) x :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).continuousAt.comp hW
  have hC : ContinuousAt (fun z ↦ threeStepWeightEnergy lam (W z)) x :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.comp hW
  have hPsigma := continuousAt_sixNodeCanonicalCubic_eval_comp
    hW hsigma hdet
  have hPrho' := continuousAt_sixNodeCanonicalCubic_eval_comp
    hW hrho hdet
  have hQsigma := continuousAt_sixNodeCanonicalCubic_eval_comp
    hmap hsigma hdetNext
  have hQrho' := continuousAt_sixNodeCanonicalCubic_eval_comp
    hmap hrho hdetNext
  unfold sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
  exact (((((continuous_sixNodeUpperNodalGapQuotient lam).continuousAt.comp
      hsigma).neg.div hC henergy).mul
        ((hPsigma.div hPrho' hPrho).add
          (hQsigma.div hQrho' hQrho))).div
            ((hsigma.sub hrho).pow 2) (pow_ne_zero 2 hrs))

theorem continuousAt_sixNodeUpperReturnedNormalRegularized_comp
    {E : Type*} [TopologicalSpace E]
    {lam : Fin 6 → ℝ} {W : E → Fin 6 → ℝ}
    {rho sigma : E → ℝ} {x : E}
    (hW : ContinuousAt W x) (hrho : ContinuousAt rho x)
    (hsigma : ContinuousAt sigma x)
    (hdet : (finiteMomentGram 3 lam (W x)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam (W x) ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam (W x))).det ≠ 0)
    (hPsigma : (sixNodeCanonicalCubic lam (W x)).eval (sigma x) ≠ 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam (W x))).eval (sigma x) ≠ 0)
    (hrs : sigma x - rho x ≠ 0) :
    ContinuousAt (fun z ↦
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W z))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W z)))
          (threeStepWeightEnergy lam (W z)) (rho z) (sigma z)) x := by
  have hmap : ContinuousAt (fun z ↦ threeStepWeightMap lam (W z)) x :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).continuousAt.comp hW
  have hC : ContinuousAt (fun z ↦ threeStepWeightEnergy lam (W z)) x :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.comp hW
  have hPrho := continuousAt_sixNodeCanonicalCubic_eval_comp
    hW hrho hdet
  have hPsigma' := continuousAt_sixNodeCanonicalCubic_eval_comp
    hW hsigma hdet
  have hQrho := continuousAt_sixNodeCanonicalCubic_eval_comp
    hmap hrho hdetNext
  have hQsigma' := continuousAt_sixNodeCanonicalCubic_eval_comp
    hmap hsigma hdetNext
  unfold sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
  exact (((((continuous_sixNodeLowerNodalGapQuotient lam).continuousAt.comp
      hrho).neg.div hC henergy).mul
        ((hPrho.div hPsigma' hPsigma).add
          (hQrho.div hQsigma' hQsigma))).div
            ((hsigma.sub hrho).pow 2) (pow_ne_zero 2 hrs))

/-- Once a positive weight curve has fixed recovered roots and affine
normal values `(0,s)`, the canonical lower identity becomes the
one-variable square factor needed by the curvature extractor. -/
theorem eventually_lowerRawSource_squareFactor_of_rootValues
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {rho sigma : ℝ} (hrs : rho < sigma)
    {W : ℝ → Fin 6 → ℝ}
    (hWSum : ∀ s, ∑ i : Fin 6, W s i = 1)
    (hWpos : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < W s i)
    (hK : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitRecoveredQuadratic lam (W s) =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma))
    (hU : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitFactorNormal lam (W s) =
        Polynomial.C s *
          sixNodeAffineFromRootValues rho sigma ![0, 1])
    {F : ℝ → ℝ} {R Q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hreturned : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot
            (sixNodeSignedEndpointLowerRawSourceOfWeight
              base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                hbaseSum (W s) (hWSum s)) = F s)
    (hcanonical : ∀ᶠ s in nhds (0 : ℝ),
      let p := sixNodeSignedEndpointLowerRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
          hbaseSum (W s) (hWSum s)
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * Q p) :
    ∀ᶠ s in nhds (0 : ℝ),
      F s = W s beta * s ^ 2 *
        Q (sixNodeSignedEndpointLowerRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum (W s) (hWSum s)) := by
  have hlowerRoot : sixNodeLowerRootOfCoefficients
      (fun j : Fin 2 ↦
        (((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) : Polynomial ℝ).coeff
            (j : ℕ)) = rho := by
    apply sixNodeLowerRootOfCoefficients_eq
    · exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    · exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    · exact hrs
  have hupperRoot : sixNodeUpperRootOfCoefficients
      (fun j : Fin 2 ↦
        (((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) : Polynomial ℝ).coeff
            (j : ℕ)) = sigma := by
    apply sixNodeUpperRootOfCoefficients_eq
    · exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    · exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    · exact hrs
  filter_upwards [hWpos, hK, hU, hreturned, hcanonical] with
      s hpos hKs hUs hret hcanon
  let source := sixNodeSignedEndpointSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (W s) (hWSum s)
  let p := sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (W s) (hWSum s)
  have hsourceWeight :
      sixNodeSignedEndpointParameterizedWeight base gamma beta pivot source =
        W s := by
    exact sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hWSum s)
        (hpos gamma).le (hpos beta).le
  have hchartWeight :
      sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) = W s := by
    simpa only [source, p,
      sixNodeSignedEndpointLowerRawSourceOfWeight,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using hsourceWeight
  have hcoeff : sixNodeExplicitRecoveredQuadraticCoefficients lam (W s) =
      fun j : Fin 2 ↦
        (((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) : Polynomial ℝ).coeff
            (j : ℕ) := by
    funext j
    exact congrArg (fun K : Polynomial ℝ ↦ K.coeff (j : ℕ)) hKs
  have hprimary : sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot p = 0 := by
    unfold sixNodeSignedEndpointLowerRawPrimaryNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
      sixNodeSignedEndpointCurrentLowerRoot
      sixNodeSignedEndpointCurrentQuadraticCoefficients
    rw [hchartWeight, hcoeff, hlowerRoot, hUs]
    simp [sixNodeAffineFromRootValues_eval_rho hrs.ne]
  have hopposite : sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot p = s := by
    unfold sixNodeSignedEndpointLowerRawOppositeNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
      sixNodeSignedEndpointCurrentUpperRoot
      sixNodeSignedEndpointCurrentQuadraticCoefficients
    rw [hchartWeight, hcoeff, hupperRoot, hUs]
    simp [sixNodeAffineFromRootValues_eval_sigma hrs.ne]
  have hamp : p.2 ^ 2 = W s beta := by
    change Real.sqrt (W s beta) ^ 2 = W s beta
    exact Real.sq_sqrt (hpos beta).le
  change sixNodeSignedEndpointLowerRawReturnedNormal
      lam base gamma beta pivot p = F s at hret
  change sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot p =
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * R p +
        p.2 ^ 2 *
          sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * Q p at hcanon
  rw [← hret, hcanon, hprimary, hopposite, hamp]
  ring

/-- Reflected version: fixed recovered roots and affine normal values
`(s,0)` turn the upper canonical identity into a one-variable square
factor. -/
theorem eventually_upperRawSource_squareFactor_of_rootValues
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {rho sigma : ℝ} (hrs : rho < sigma)
    {W : ℝ → Fin 6 → ℝ}
    (hWSum : ∀ s, ∑ i : Fin 6, W s i = 1)
    (hWpos : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < W s i)
    (hK : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitRecoveredQuadratic lam (W s) =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma))
    (hU : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitFactorNormal lam (W s) =
        Polynomial.C s *
          sixNodeAffineFromRootValues rho sigma ![1, 0])
    {F : ℝ → ℝ} {R Q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hreturned : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot
            (sixNodeSignedEndpointUpperRawSourceOfWeight
              base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                hbaseSum (W s) (hWSum s)) = F s)
    (hcanonical : ∀ᶠ s in nhds (0 : ℝ),
      let p := sixNodeSignedEndpointUpperRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
          hbaseSum (W s) (hWSum s)
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * Q p) :
    ∀ᶠ s in nhds (0 : ℝ),
      F s = W s gamma * s ^ 2 *
        Q (sixNodeSignedEndpointUpperRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum (W s) (hWSum s)) := by
  have hlowerRoot : sixNodeLowerRootOfCoefficients
      (fun j : Fin 2 ↦
        (((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) : Polynomial ℝ).coeff
            (j : ℕ)) = rho := by
    apply sixNodeLowerRootOfCoefficients_eq
    · exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    · exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    · exact hrs
  have hupperRoot : sixNodeUpperRootOfCoefficients
      (fun j : Fin 2 ↦
        (((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) : Polynomial ℝ).coeff
            (j : ℕ)) = sigma := by
    apply sixNodeUpperRootOfCoefficients_eq
    · exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    · exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    · exact hrs
  filter_upwards [hWpos, hK, hU, hreturned, hcanonical] with
      s hpos hKs hUs hret hcanon
  let source := sixNodeSignedEndpointSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (W s) (hWSum s)
  let p := sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (W s) (hWSum s)
  have hsourceWeight :
      sixNodeSignedEndpointParameterizedWeight base gamma beta pivot source =
        W s := by
    exact sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hWSum s)
        (hpos gamma).le (hpos beta).le
  have hchartWeight :
      sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) = W s := by
    simpa only [source, p,
      sixNodeSignedEndpointUpperRawSourceOfWeight,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using hsourceWeight
  have hcoeff : sixNodeExplicitRecoveredQuadraticCoefficients lam (W s) =
      fun j : Fin 2 ↦
        (((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) : Polynomial ℝ).coeff
            (j : ℕ) := by
    funext j
    exact congrArg (fun K : Polynomial ℝ ↦ K.coeff (j : ℕ)) hKs
  have hprimary : sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot p = 0 := by
    unfold sixNodeSignedEndpointUpperRawPrimaryNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
      sixNodeSignedEndpointCurrentUpperRoot
      sixNodeSignedEndpointCurrentQuadraticCoefficients
    rw [hchartWeight, hcoeff, hupperRoot, hUs]
    simp [sixNodeAffineFromRootValues_eval_sigma hrs.ne]
  have hopposite : sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot p = s := by
    unfold sixNodeSignedEndpointUpperRawOppositeNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
      sixNodeSignedEndpointCurrentLowerRoot
      sixNodeSignedEndpointCurrentQuadraticCoefficients
    rw [hchartWeight, hcoeff, hlowerRoot, hUs]
    simp [sixNodeAffineFromRootValues_eval_rho hrs.ne]
  have hamp : p.2 ^ 2 = W s gamma := by
    change Real.sqrt (W s gamma) ^ 2 = W s gamma
    exact Real.sq_sqrt (hpos gamma).le
  change sixNodeSignedEndpointUpperRawReturnedNormal
      lam base gamma beta pivot p = F s at hret
  change sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot p =
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p * R p +
        p.2 ^ 2 *
          sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * Q p at hcanon
  rw [← hret, hcanon, hprimary, hopposite, hamp]
  ring

/-- For continuation to the two-face corner it suffices to establish the
identity on the positive signed sheet. -/
theorem eq_at_zeroAmplitude_zeroNormal_of_eventually_eq_positive
    {f g : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (hamplitude₀ : target₀.1 = 0)
    (hnormal₀ : target₀.2.2 = 0)
    (hf : ContinuousAt f target₀)
    (hg : ContinuousAt g target₀)
    (heq : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      0 < t.1.1 → 0 < t.1.2 → f t = g t) :
    f target₀ = g target₀ := by
  let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let v : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    ((s n, s n), (target₀.2.1, 0))
  have hs : Tendsto s atTop (nhds 0) := by
    simpa only [s, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hvRaw : Tendsto v atTop
      (nhds (((0, 0), (target₀.2.1, 0)) :
        SixNodeSignedEndpointParameterizedTarget)) := by
    exact (hs.prodMk_nhds hs).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  have hbase : (((0, 0), (target₀.2.1, 0)) :
      SixNodeSignedEndpointParameterizedTarget) = target₀ := by
    apply Prod.ext
    · exact hamplitude₀.symm
    apply Prod.ext
    · rfl
    exact hnormal₀.symm
  have hv : Tendsto v atTop (nhds target₀) := by
    rwa [hbase] at hvRaw
  have heqAlong : ∀ᶠ n in atTop, f (v n) = g (v n) := by
    have hpull := hv.eventually heq
    filter_upwards [hpull] with n hn
    apply hn
    · rfl
    · dsimp [v, s]
      positivity
    · dsimp [v, s]
      positivity
  have hlimF : Tendsto (fun n ↦ f (v n)) atTop (nhds (f target₀)) :=
    hf.tendsto.comp hv
  have hlimG : Tendsto (fun n ↦ f (v n)) atTop (nhds (g target₀)) := by
    apply (hg.tendsto.comp hv).congr'
    exact heqAlong.mono fun _ h ↦ h.symm
  exact tendsto_nhds_unique hlimF hlimG

/-! ## A reusable one-dimensional curvature extraction -/

/-- The zero-amplitude integral Hadamard coefficient is one half of the
repeated Fréchet derivative. This local spelling keeps the bridge
independent of the five-node completion modules. -/
theorem secondOrderHadamardCoefficient_zero_eq_half_iteratedFDeriv_transverseProduct
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x e : E) :
    secondOrderHadamardCoefficient f x e 0 =
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f x (fun _ ↦ e) := by
  unfold secondOrderHadamardCoefficient
  simp only [zero_smul, smul_zero, add_zero]
  rw [intervalIntegral.integral_smul_const]
  have hint : (∫ t : ℝ in 0..1, (1 - t)) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t - t ^ 2 / 2)]
    · norm_num
    · intro t ht
      convert (hasDerivAt_id' (x := t)).sub
        ((hasDerivAt_pow 2 t).div_const 2) using 1
      norm_num <;> ring
    · exact (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [hint]
  norm_num

/-- If the pure-upper root-value line of the actual lower returned normal
has a continuous square coefficient `a(s) * q(s)`, then its value at the
fixed point is the intrinsic lower curvature. This is the analytic core
of the coprime comparison. -/
theorem lower_pureNormal_squareCoefficient_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    {a q : ℝ → ℝ}
    (ha : ContinuousAt a 0) (hq : ContinuousAt q 0)
    (hfactor : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeActualMovingLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma
            (s • (![0, 1] : Fin 2 → ℝ)) =
        a s * s ^ 2 * q s) :
    a 0 * q 0 =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![0, 1])
          (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval rho := by
  let e : Fin 2 → ℝ := ![0, 1]
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let F := sixNodeActualMovingLowerRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let f : ℝ → ℝ := fun s ↦ F (L s)
  let coefficient : ℝ → ℝ := fun s ↦ a s * q s
  have hF : ContDiffAt ℝ 2 F 0 :=
    (contDiffAt_sixNodeActualMovingLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hF' : ContDiffAt ℝ 2 F (L 0) := by
      simpa [L] using hF
    have hcomp := hF'.comp 0 L.contDiff.contDiffAt
    simpa only [f, Function.comp_def] using hcomp
  have hnormal : ContDiffAt ℝ 2 (fun s : ℝ ↦ s) 0 := by fun_prop
  have hnormal0 : (0 : ℝ) = 0 := rfl
  have hnormalDeriv : fderiv ℝ (fun s : ℝ ↦ s) 0 1 = 1 := by simp
  have hf0 : f 0 = 0 := by
    simp [f, F, L]
  have hfirst := sixNodeActualFactorNormalIncrement_fderiv_eq_zero
    hlam hw hsum hfixed hcoprime
  have hFderiv :=
    sixNodeActualMovingLowerRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime hK hrs hfirst
  have hfDeriv : fderiv ℝ f 0 1 = 0 := by
    have hFd : DifferentiableAt ℝ F (L 0) := by
      simpa using hF.differentiableAt (by norm_num)
    have hcomp := hFd.hasFDerivAt.comp 0 L.hasFDerivAt
    have hfF : fderiv ℝ f 0 = (fderiv ℝ F (L 0)).comp L := by
      simpa only [f, Function.comp_def] using hcomp.fderiv
    rw [hfF]
    rw [show fderiv ℝ F (L 0) = sixNodeRootValueProjection 0 by
      simpa [F, L] using hFderiv]
    rw [ContinuousLinearMap.comp_apply,
      sixNodeRootValueProjection_apply]
    simp [L, e]
  have hcoefficient : ContinuousAt coefficient 0 := by
    exact ha.mul hq
  have hfactor' : ∀ᶠ s in nhds (0 : ℝ),
      f s = s ^ 2 * coefficient s := by
    filter_upwards [hfactor] with s hs
    simpa only [f, F, L, e, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, coefficient] using hs.trans (by ring)
  have hbase := sq_factor_coefficient_at_base
    (E := ℝ) (normal := fun s : ℝ ↦ s) (f := f) (q := coefficient)
      (x₀ := 0) (v := 1) hnormal hnormal0 hnormalDeriv hf hf0
        hfDeriv hcoefficient hfactor'
  have hcomp := half_iteratedFDeriv_two_comp_continuousLinearMap_zero
    L hF (1 : ℝ)
  have hcurvature :=
    sixNodeActualMovingLowerRootNormalReturn_pureTransverse_halfSecond_eq_curvature
      hlam hw hsum hfixed hcoprime hK hrs
        (hasDerivAt_sixNodeActualReturnedLowerRoot_pureUpper
          hlam hw hsum hfixed hcoprime hK hrs)
  calc
    a 0 * q 0 = coefficient 0 := rfl
    _ = secondOrderHadamardCoefficient f 0 1 0 := hbase
    _ = (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0 (fun _ ↦ (1 : ℝ)) :=
      secondOrderHadamardCoefficient_zero_eq_half_iteratedFDeriv_transverseProduct
        f 0 1
    _ = (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 F 0 (fun _ ↦ e) := by
      simpa only [f, L, e, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul] using hcomp
    _ = _ := by simpa only [F, e] using hcurvature

/-- Reflected pure-lower extraction for the actual upper returned normal. -/
theorem upper_pureNormal_squareCoefficient_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    {a q : ℝ → ℝ}
    (ha : ContinuousAt a 0) (hq : ContinuousAt q 0)
    (hfactor : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeActualMovingUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma
            (s • (![1, 0] : Fin 2 → ℝ)) =
        a s * s ^ 2 * q s) :
    a 0 * q 0 =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![1, 0])
          (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma := by
  let e : Fin 2 → ℝ := ![1, 0]
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let F := sixNodeActualMovingUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let f : ℝ → ℝ := fun s ↦ F (L s)
  let coefficient : ℝ → ℝ := fun s ↦ a s * q s
  have hF : ContDiffAt ℝ 2 F 0 :=
    (contDiffAt_sixNodeActualMovingUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hF' : ContDiffAt ℝ 2 F (L 0) := by
      simpa [L] using hF
    have hcomp := hF'.comp 0 L.contDiff.contDiffAt
    simpa only [f, Function.comp_def] using hcomp
  have hnormal : ContDiffAt ℝ 2 (fun s : ℝ ↦ s) 0 := by fun_prop
  have hnormal0 : (0 : ℝ) = 0 := rfl
  have hnormalDeriv : fderiv ℝ (fun s : ℝ ↦ s) 0 1 = 1 := by simp
  have hf0 : f 0 = 0 := by
    simp [f, F, L]
  have hfirst := sixNodeActualFactorNormalIncrement_fderiv_eq_zero
    hlam hw hsum hfixed hcoprime
  have hFderiv :=
    sixNodeActualMovingUpperRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime hK hrs hfirst
  have hfDeriv : fderiv ℝ f 0 1 = 0 := by
    have hFd : DifferentiableAt ℝ F (L 0) := by
      simpa using hF.differentiableAt (by norm_num)
    have hcomp := hFd.hasFDerivAt.comp 0 L.hasFDerivAt
    have hfF : fderiv ℝ f 0 = (fderiv ℝ F (L 0)).comp L := by
      simpa only [f, Function.comp_def] using hcomp.fderiv
    rw [hfF]
    rw [show fderiv ℝ F (L 0) = sixNodeRootValueProjection 1 by
      simpa [F, L] using hFderiv]
    rw [ContinuousLinearMap.comp_apply,
      sixNodeRootValueProjection_apply]
    simp [L, e]
  have hcoefficient : ContinuousAt coefficient 0 := ha.mul hq
  have hfactor' : ∀ᶠ s in nhds (0 : ℝ),
      f s = s ^ 2 * coefficient s := by
    filter_upwards [hfactor] with s hs
    simpa only [f, F, L, e, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, coefficient] using hs.trans (by ring)
  have hbase := sq_factor_coefficient_at_base
    (E := ℝ) (normal := fun s : ℝ ↦ s) (f := f) (q := coefficient)
      (x₀ := 0) (v := 1) hnormal hnormal0 hnormalDeriv hf hf0
        hfDeriv hcoefficient hfactor'
  have hcomp := half_iteratedFDeriv_two_comp_continuousLinearMap_zero
    L hF (1 : ℝ)
  have hcurvature :=
    sixNodeActualMovingUpperRootNormalReturn_pureTransverse_halfSecond_eq_curvature
      hlam hw hsum hfixed hcoprime hK hrs
        (hasDerivAt_sixNodeActualReturnedUpperRoot_pureLower
          hlam hw hsum hfixed hcoprime hK hrs)
  calc
    a 0 * q 0 = coefficient 0 := rfl
    _ = secondOrderHadamardCoefficient f 0 1 0 := hbase
    _ = (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0 (fun _ ↦ (1 : ℝ)) :=
      secondOrderHadamardCoefficient_zero_eq_half_iteratedFDeriv_transverseProduct
        f 0 1
    _ = (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 F 0 (fun _ ↦ e) := by
      simpa only [f, L, e, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul] using hcomp
    _ = _ := by simpa only [F, e] using hcurvature

/-! ## Fixed positive-sheet coefficient identification -/

/-- At a positive coprime fixed point, any continuous canonical lower
square coefficient valid near the direct signed source has the intrinsic
pure-upper curvature as its weighted value. -/
theorem lower_signedSource_squareCoefficient_eq_curvature_of_canonicalAt
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hw : ∀ i, 0 < w i) (hwsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    {R Q : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hQ : Continuous Q)
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeSignedEndpointLowerRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwsum),
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * Q p) :
    w beta * Q (sixNodeSignedEndpointLowerRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
          hbaseSum w hwsum) =
      (sixNodeActualRootCurvatureB
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![0, 1])
          (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval rho := by
  let W : ℝ → Fin 6 → ℝ := sixNodeLowerPureNormalWeightCurve
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  let p : ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun s ↦ sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (W s) (sixNodeLowerPureNormalWeightCurve_sum
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            rho sigma s)
  let F : ℝ → ℝ := fun s ↦
    sixNodeActualMovingLowerRootNormalReturn
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
        rho sigma (s • (![0, 1] : Fin 2 → ℝ))
  let a : ℝ → ℝ := fun s ↦ W s beta
  let q : ℝ → ℝ := fun s ↦ Q (p s)
  have hWcont : ContinuousAt W 0 :=
    continuousAt_sixNodeLowerPureNormalWeightCurve
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  have hWzero : W 0 = w :=
    sixNodeLowerPureNormalWeightCurve_zero
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  have hWpos : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < W s i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ W s i) (nhds 0) (nhds (w i)) := by
      have ht := (continuousAt_apply i (W 0)).tendsto.comp hWcont.tendsto
      simpa only [Function.comp_def, hWzero] using ht
    exact hi.eventually (eventually_gt_nhds (hw i))
  have hpcont : ContinuousAt p 0 :=
    continuousAt_sixNodeSignedEndpointLowerRawSourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hWcont
        (fun s ↦ sixNodeLowerPureNormalWeightCurve_sum
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            rho sigma s)
  have hpzero : p 0 = sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        w hwsum := by
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        change sixNodeSignedEndpointRetainedRaw base gamma beta pivot
            (W 0) i =
          sixNodeSignedEndpointRetainedRaw base gamma beta pivot w i
        rw [hWzero]
      · change Real.sqrt (W 0 gamma) = Real.sqrt (w gamma)
        rw [hWzero]
    · change Real.sqrt (W 0 beta) = Real.sqrt (w beta)
      rw [hWzero]
  have hpT : Tendsto p (nhds 0) (nhds
      (sixNodeSignedEndpointLowerRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          w hwsum)) := by
    simpa only [hpzero] using hpcont.tendsto
  have hcanonical : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot (p s) =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot (p s) * R (p s) +
          (p s).2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot (p s) ^ 2 * Q (p s) :=
    hpT.eventually hcanonicalAt
  have hcoords := eventually_sixNodeActualPureNormal_phaseZero_coordinates
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
      (sixNodeAffineFromRootValues_natDegree_le_one rho sigma ![0, 1])
  have hKevent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitRecoveredQuadratic lam (W s) =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma) := by
    filter_upwards [hcoords] with s hs
    rw [← hK]
    simpa [W, sixNodeLowerPureNormalWeightCurve,
      sixNodeActualPureNormalQuadraticPhase,
      sixNodeActualPureNormalWeightPhase, sixNodeCanonicalWeightOrbit]
      using hs.2.1
  have hUevent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitFactorNormal lam (W s) =
        Polynomial.C s *
          sixNodeAffineFromRootValues rho sigma ![0, 1] := by
    filter_upwards [hcoords] with s hs
    simpa [W, sixNodeLowerPureNormalWeightCurve,
      sixNodeActualPureNormalNormalPhase,
      sixNodeActualPureNormalWeightPhase, sixNodeCanonicalWeightOrbit]
      using hs.2.2
  have hreturned : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot (p s) = F s := by
    filter_upwards [hWpos] with s hs
    have hraw :=
      sixNodeSignedEndpointLowerRawReturnedNormal_sourceOfWeight_eq
        (lam := lam) hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (sixNodeLowerPureNormalWeightCurve_sum
            (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
              rho sigma s) (hs gamma).le (hs beta).le
    have hreconstruct : sixNodeActualCoordinateWeight
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma
            (s • (![0, 1] : Fin 2 → ℝ))) = W s := by
      rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
      rfl
    have hmoving := sixNodeActualMovingLowerRootNormalReturn_eq_weight
      (lam := lam) (baseWeight := w) (v := W s)
        hlam hw hwsum hfixed hcoprime rho sigma
          (s • (![0, 1] : Fin 2 → ℝ)) hreconstruct
    change sixNodeSignedEndpointLowerRawReturnedNormal
      lam base gamma beta pivot (p s) = F s
    rw [show sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot (p s) =
          sixNodeActualWeightMovingLowerRootNormalReturn lam (W s) by
      simpa only [p, W] using hraw]
    exact hmoving.symm
  have hfactor : ∀ᶠ s in nhds (0 : ℝ),
      F s = W s beta * s ^ 2 * Q (p s) := by
    exact eventually_lowerRawSource_squareFactor_of_rootValues
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hrs
        (fun s ↦ sixNodeLowerPureNormalWeightCurve_sum
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            rho sigma s)
        hWpos hKevent hUevent hreturned
        (by simpa only [p] using hcanonical)
  have ha : ContinuousAt a 0 :=
    (continuousAt_apply beta (W 0)).tendsto.comp hWcont.tendsto
  have hq : ContinuousAt q 0 :=
    hQ.continuousAt.comp_of_eq hpcont hpzero
  have hcurvature := lower_pureNormal_squareCoefficient_eq_curvature
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime hK hrs
      ha hq (by simpa only [F, a, q] using hfactor)
  simpa only [a, q, hWzero, hpzero] using hcurvature

/-- Reflected fixed-point identification for the upper canonical square
coefficient and the pure-lower curvature. -/
theorem upper_signedSource_squareCoefficient_eq_curvature_of_canonicalAt
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hw : ∀ i, 0 < w i) (hwsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    {R Q : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hQ : Continuous Q)
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeSignedEndpointUpperRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwsum),
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * Q p) :
    w gamma * Q (sixNodeSignedEndpointUpperRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
          hbaseSum w hwsum) =
      (sixNodeActualRootCurvatureB
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![1, 0])
          (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma := by
  let W : ℝ → Fin 6 → ℝ := sixNodeUpperPureNormalWeightCurve
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  let p : ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun s ↦ sixNodeSignedEndpointUpperRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (W s) (sixNodeUpperPureNormalWeightCurve_sum
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            rho sigma s)
  let F : ℝ → ℝ := fun s ↦
    sixNodeActualMovingUpperRootNormalReturn
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
        rho sigma (s • (![1, 0] : Fin 2 → ℝ))
  let a : ℝ → ℝ := fun s ↦ W s gamma
  let q : ℝ → ℝ := fun s ↦ Q (p s)
  have hWcont : ContinuousAt W 0 :=
    continuousAt_sixNodeUpperPureNormalWeightCurve
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  have hWzero : W 0 = w :=
    sixNodeUpperPureNormalWeightCurve_zero
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  have hWpos : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < W s i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ W s i) (nhds 0) (nhds (w i)) := by
      have ht := (continuousAt_apply i (W 0)).tendsto.comp hWcont.tendsto
      simpa only [Function.comp_def, hWzero] using ht
    exact hi.eventually (eventually_gt_nhds (hw i))
  have hpcont : ContinuousAt p 0 :=
    continuousAt_sixNodeSignedEndpointUpperRawSourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hWcont
        (fun s ↦ sixNodeUpperPureNormalWeightCurve_sum
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            rho sigma s)
  have hpzero : p 0 = sixNodeSignedEndpointUpperRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        w hwsum := by
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        change sixNodeSignedEndpointRetainedRaw base gamma beta pivot
            (W 0) i =
          sixNodeSignedEndpointRetainedRaw base gamma beta pivot w i
        rw [hWzero]
      · change Real.sqrt (W 0 beta) = Real.sqrt (w beta)
        rw [hWzero]
    · change Real.sqrt (W 0 gamma) = Real.sqrt (w gamma)
      rw [hWzero]
  have hpT : Tendsto p (nhds 0) (nhds
      (sixNodeSignedEndpointUpperRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          w hwsum)) := by
    simpa only [hpzero] using hpcont.tendsto
  have hcanonical : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot (p s) =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot (p s) * R (p s) +
          (p s).2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot (p s) ^ 2 * Q (p s) :=
    hpT.eventually hcanonicalAt
  have hcoords := eventually_sixNodeActualPureNormal_phaseZero_coordinates
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
      (sixNodeAffineFromRootValues_natDegree_le_one rho sigma ![1, 0])
  have hKevent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitRecoveredQuadratic lam (W s) =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma) := by
    filter_upwards [hcoords] with s hs
    rw [← hK]
    simpa [W, sixNodeUpperPureNormalWeightCurve,
      sixNodeActualPureNormalQuadraticPhase,
      sixNodeActualPureNormalWeightPhase, sixNodeCanonicalWeightOrbit]
      using hs.2.1
  have hUevent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitFactorNormal lam (W s) =
        Polynomial.C s *
          sixNodeAffineFromRootValues rho sigma ![1, 0] := by
    filter_upwards [hcoords] with s hs
    simpa [W, sixNodeUpperPureNormalWeightCurve,
      sixNodeActualPureNormalNormalPhase,
      sixNodeActualPureNormalWeightPhase, sixNodeCanonicalWeightOrbit]
      using hs.2.2
  have hreturned : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot (p s) = F s := by
    filter_upwards [hWpos] with s hs
    have hraw :=
      sixNodeSignedEndpointUpperRawReturnedNormal_sourceOfWeight_eq
        (lam := lam) hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (sixNodeUpperPureNormalWeightCurve_sum
            (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
              rho sigma s) (hs gamma).le (hs beta).le
    have hreconstruct : sixNodeActualCoordinateWeight
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma
            (s • (![1, 0] : Fin 2 → ℝ))) = W s := by
      rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
      rfl
    have hmoving := sixNodeActualMovingUpperRootNormalReturn_eq_weight
      (lam := lam) (baseWeight := w) (v := W s)
        hlam hw hwsum hfixed hcoprime rho sigma
          (s • (![1, 0] : Fin 2 → ℝ)) hreconstruct
    change sixNodeSignedEndpointUpperRawReturnedNormal
      lam base gamma beta pivot (p s) = F s
    rw [show sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot (p s) =
          sixNodeActualWeightMovingUpperRootNormalReturn lam (W s) by
      simpa only [p, W] using hraw]
    exact hmoving.symm
  have hfactor : ∀ᶠ s in nhds (0 : ℝ),
      F s = W s gamma * s ^ 2 * Q (p s) := by
    exact eventually_upperRawSource_squareFactor_of_rootValues
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hrs
        (fun s ↦ sixNodeUpperPureNormalWeightCurve_sum
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            rho sigma s)
        hWpos hKevent hUevent hreturned
        (by simpa only [p] using hcanonical)
  have ha : ContinuousAt a 0 :=
    (continuousAt_apply gamma (W 0)).tendsto.comp hWcont.tendsto
  have hq : ContinuousAt q 0 :=
    hQ.continuousAt.comp_of_eq hpcont hpzero
  have hcurvature := upper_pureNormal_squareCoefficient_eq_curvature
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime hK hrs
      ha hq (by simpa only [F, a, q] using hfactor)
  simpa only [a, q, hWzero, hpzero] using hcurvature

/-- The lower product at one positive coprime fixed point. The
upper endpoint recovery unit is the one paired with the lower returned
normal, because the latter contains the upper signed amplitude squared. -/
theorem upperRecoveryUnit_mul_lowerSquareCoefficient_eq_regularized
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hbeta : beta = 3 ∨ beta = 4)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hw : ∀ i, 0 < w i) (hwsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    {R Q : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hQ : Continuous Q)
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeSignedEndpointLowerRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwsum),
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * Q p) :
    sixNodeExplicitUpperEndpointRecoveryUnit beta lam w rho sigma *
        Q (sixNodeSignedEndpointLowerRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwsum) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam w)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
          (threeStepWeightEnergy lam w) rho sigma := by
  let P := sixNodeCanonicalCubic lam w
  let Qc := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  let q0 := Q (sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      w hwsum)
  have hroots := sixNode_positiveFixedSheet_namedRoots_mem_Ioo
    hord hw hfixed hrs hK
  have hC : 0 < C :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hroots.1 hroots.2
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hroots.1).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hroots.2).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hwsum hfixed hcoprime)
      P Qc D C rho sigma := by
    exact hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hwsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  have hcoefficient :=
    lower_signedSource_squareCoefficient_eq_curvature_of_canonicalAt
      hord.injective hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        hw hwsum hfixed hcoprime hK hrs hQ hcanonicalAt
  have hcurvature := sixNodeActualRootCurvatureB_secondBasis_eval_rho
    hord.injective hw hwsum hfixed hcoprime hrs.ne hcurv
  have hweighted : w beta * q0 =
      (sigma - rho)⁻¹ ^ 2 *
        sixNodeFirstRootCurvature P Qc D C rho sigma := by
    exact hcoefficient.trans hcurvature
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hw
  have hcubic : ∀ i, P.eval (lam i) ≠ 0 := by
    intro i
    simpa [P, sixNodeCanonicalCubic_eval] using
      sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
        hord.injective hw hfixed i
  have hrecovery : w beta = sixNodeUpperRootGapWeight lam sigma *
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam w rho sigma := by
    exact weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
      hbeta hord.injective hdet hC.ne' hK hcubic hroots.2
  have hd : sixNodeUpperRootGapWeight lam sigma ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hroots.2).ne'
  have hunit : sixNodeExplicitUpperEndpointRecoveryUnit
      beta lam w rho sigma = w beta / sixNodeUpperRootGapWeight lam sigma := by
    apply (eq_div_iff hd).2
    simpa [mul_comm] using hrecovery.symm
  have hregularized :=
    sixNodeLowerReturnedNormalRegularizedTransverseCoefficient_eq_curvature_div
      (lam := lam) (P := P) (Q := Qc) (C := C)
        (rho := rho) (sigma := sigma) hC.ne' hd
  change sixNodeExplicitUpperEndpointRecoveryUnit beta lam w rho sigma *
      q0 = _
  rw [hunit]
  calc
    w beta / sixNodeUpperRootGapWeight lam sigma * q0 =
        (w beta * q0) / sixNodeUpperRootGapWeight lam sigma := by ring
    _ = ((sigma - rho)⁻¹ ^ 2 *
          sixNodeFirstRootCurvature P Qc D C rho sigma) /
        sixNodeUpperRootGapWeight lam sigma := by rw [hweighted]
    _ = sixNodeFirstRootCurvature P Qc D C rho sigma /
        ((sigma - rho) ^ 2 *
          sixNodeUpperRootGapWeight lam sigma) := by
      field_simp [hrs.ne]
    _ = _ := by
      simpa only [P, Qc, D, C] using hregularized.symm

/-- Reflected positive-sheet product. -/
theorem lowerRecoveryUnit_mul_upperSquareCoefficient_eq_regularized
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hw : ∀ i, 0 < w i) (hwsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    {R Q : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hQ : Continuous Q)
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeSignedEndpointUpperRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwsum),
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * Q p) :
    sixNodeExplicitLowerEndpointRecoveryUnit gamma lam w rho sigma *
        Q (sixNodeSignedEndpointUpperRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwsum) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam w)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
          (threeStepWeightEnergy lam w) rho sigma := by
  let P := sixNodeCanonicalCubic lam w
  let Qc := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  let q0 := Q (sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      w hwsum)
  have hroots := sixNode_positiveFixedSheet_namedRoots_mem_Ioo
    hord hw hfixed hrs hK
  have hC : 0 < C :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hroots.1 hroots.2
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hroots.1).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hroots.2).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hwsum hfixed hcoprime)
      P Qc D C rho sigma := by
    exact hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hwsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  have hcoefficient :=
    upper_signedSource_squareCoefficient_eq_curvature_of_canonicalAt
      hord.injective hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        hw hwsum hfixed hcoprime hK hrs hQ hcanonicalAt
  have hcurvature := sixNodeActualRootCurvatureB_firstBasis_eval_sigma
    hord.injective hw hwsum hfixed hcoprime hrs.ne hcurv
  have hweighted : w gamma * q0 =
      (rho - sigma)⁻¹ ^ 2 *
        sixNodeSecondRootCurvature P Qc D C rho sigma := by
    exact hcoefficient.trans hcurvature
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hw
  have hcubic : ∀ i, P.eval (lam i) ≠ 0 := by
    intro i
    simpa [P, sixNodeCanonicalCubic_eval] using
      sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
        hord.injective hw hfixed i
  have hrecovery : w gamma = sixNodeLowerRootGapWeight lam rho *
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam w rho sigma := by
    exact weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
      hgamma hord.injective hdet hC.ne' hK hcubic hroots.1
  have hd : sixNodeLowerRootGapWeight lam rho ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hroots.1).ne'
  have hunit : sixNodeExplicitLowerEndpointRecoveryUnit
      gamma lam w rho sigma = w gamma / sixNodeLowerRootGapWeight lam rho := by
    apply (eq_div_iff hd).2
    simpa [mul_comm] using hrecovery.symm
  have hregularized :=
    sixNodeUpperReturnedNormalRegularizedTransverseCoefficient_eq_curvature_div
      (lam := lam) (P := P) (Q := Qc) (C := C)
        (rho := rho) (sigma := sigma) hC.ne' hd
  change sixNodeExplicitLowerEndpointRecoveryUnit gamma lam w rho sigma *
      q0 = _
  rw [hunit]
  calc
    w gamma / sixNodeLowerRootGapWeight lam rho * q0 =
        (w gamma * q0) / sixNodeLowerRootGapWeight lam rho := by ring
    _ = ((rho - sigma)⁻¹ ^ 2 *
          sixNodeSecondRootCurvature P Qc D C rho sigma) /
        sixNodeLowerRootGapWeight lam rho := by rw [hweighted]
    _ = sixNodeSecondRootCurvature P Qc D C rho sigma /
        ((sigma - rho) ^ 2 *
          sixNodeLowerRootGapWeight lam rho) := by
      rw [show (sigma - rho) ^ 2 = (rho - sigma) ^ 2 by ring, ← div_div, inv_pow]
      simp only [div_eq_mul_inv, mul_comm]
    _ = _ := by
      simpa only [P, Qc, D, C] using hregularized.symm

set_option maxHeartbeats 500000

/-! ## Continuation of transverse product identities to the two-face corner -/

/-- Pointwise positive-sheet, packaged separately from the corner
continuity argument. Keeping this algebraic step in its own declaration
prevents the endpoint chart from being repeatedly normalized while the two
curvature identities are elaborated. -/
theorem eventually_transverseProduct_products_of_positive_sheet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot}
    (c : SixNodeSignedEndpointCanonicalReturnedNormalPairCore
      lam base gamma beta pivot d)
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {W : SixNodeSignedEndpointParameterizedTarget → Fin 6 → ℝ}
    {lower upper : SixNodeSignedEndpointParameterizedTarget → ℝ}
    (hWSum : ∀ t, ∑ i : Fin 6, W t i = 1)
    (hretainedPositive : ∀ᶠ t in nhds target₀,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W t i)
    (hamplitudeWeights : ∀ᶠ t in nhds target₀,
      W t gamma = t.1.1 ^ 2 ∧ W t beta = t.1.2 ^ 2)
    (hfactor : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      (∀ i, 0 < W t i) →
        (lower t < upper t ∧
          sixNodeCanonicalCubic lam (W t) *
                sixNodeCanonicalCubic lam
                  (threeStepWeightMap lam (W t)) =
            sixNodeNodalPolynomial lam +
              Polynomial.C (threeStepWeightEnergy lam (W t)) ∧
          sixNodeExplicitRecoveredQuadratic lam (W t) =
            (Polynomial.X - Polynomial.C (lower t)) *
              (Polynomial.X - Polynomial.C (upper t))))
    (hcoprimeW : ∀ᶠ t in nhds target₀,
      IsCoprime (sixNodeCanonicalCubic lam (W t))
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W t))))
    (hlowerCanonical : ∀ᶠ t in nhds target₀,
      ∀ᶠ p in nhds
          (sixNodeSignedEndpointLowerRawSourceOfWeight
            base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum (W t) (hWSum t)),
        sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * c.lowerR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.lowerQ p)
    (hupperCanonical : ∀ᶠ t in nhds target₀,
      ∀ᶠ p in nhds
          (sixNodeSignedEndpointUpperRawSourceOfWeight
            base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum (W t) (hWSum t)),
        sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * c.upperR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.upperQ p) :
    ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      0 < t.1.1 → 0 < t.1.2 →
        sixNodeExplicitUpperEndpointRecoveryUnit beta lam (W t)
              (lower t) (upper t) *
            c.lowerQ (sixNodeSignedEndpointLowerRawSourceOfWeight
              base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                hbaseSum (W t) (hWSum t)) =
          sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
            lam (sixNodeCanonicalCubic lam (W t))
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam (W t)))
              (threeStepWeightEnergy lam (W t)) (lower t) (upper t) ∧
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (W t)
              (lower t) (upper t) *
            c.upperQ (sixNodeSignedEndpointUpperRawSourceOfWeight
              base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                hbaseSum (W t) (hWSum t)) =
          sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
            lam (sixNodeCanonicalCubic lam (W t))
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam (W t)))
              (threeStepWeightEnergy lam (W t)) (lower t) (upper t) := by
  filter_upwards [hretainedPositive, hamplitudeWeights, hfactor,
    hcoprimeW, hlowerCanonical, hupperCanonical] with
    t hretained hweights hgeom hcoprimeWt hlowerCanonicalAt
      hupperCanonicalAt
  intro hnormal hx hy
  have hwpos : ∀ i, 0 < W t i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hweights.1]
      exact sq_pos_of_pos hx
    by_cases hib : i = beta
    · subst i
      rw [hweights.2]
      exact sq_pos_of_pos hy
    exact hretained i hig hib
  obtain ⟨hrs, hfixedW, hK⟩ := hgeom hnormal hwpos
  constructor
  · exact upperRecoveryUnit_mul_lowerSquareCoefficient_eq_regularized
      hord hbeta hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwpos
        (hWSum t) hfixedW hcoprimeWt hK hrs c.lowerQ_continuous
        hlowerCanonicalAt
  · exact lowerRecoveryUnit_mul_upperSquareCoefficient_eq_regularized
      hord hgamma hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwpos
        (hWSum t) hfixedW hcoprimeWt hK hrs c.upperQ_continuous
        hupperCanonicalAt

/-- A named-function version of the preceding positive-sheet package.
The pointwise equations prevent elaboration from unfolding an entire moving
chart merely to recognize its source and recovery functions. -/
theorem eventually_transverseProduct_products_of_positive_sheet_named
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot}
    (c : SixNodeSignedEndpointCanonicalReturnedNormalPairCore
      lam base gamma beta pivot d)
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {W : SixNodeSignedEndpointParameterizedTarget → Fin 6 → ℝ}
    {lower upper : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {lowerSource upperSource :
      SixNodeSignedEndpointParameterizedTarget →
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ}
    {lowerUnit upperUnit lowerRegularized upperRegularized :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    (hWSum : ∀ t, ∑ i : Fin 6, W t i = 1)
    (hlowerSource : ∀ t, lowerSource t =
      sixNodeSignedEndpointLowerRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
          hbaseSum (W t) (hWSum t))
    (hupperSource : ∀ t, upperSource t =
      sixNodeSignedEndpointUpperRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
          hbaseSum (W t) (hWSum t))
    (hlowerUnit : ∀ t, lowerUnit t =
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam (W t)
        (lower t) (upper t))
    (hupperUnit : ∀ t, upperUnit t =
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (W t)
        (lower t) (upper t))
    (hlowerRegularized : ∀ t, lowerRegularized t =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W t))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W t)))
          (threeStepWeightEnergy lam (W t)) (lower t) (upper t))
    (hupperRegularized : ∀ t, upperRegularized t =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W t))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W t)))
          (threeStepWeightEnergy lam (W t)) (lower t) (upper t))
    (hretainedPositive : ∀ᶠ t in nhds target₀,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W t i)
    (hamplitudeWeights : ∀ᶠ t in nhds target₀,
      W t gamma = t.1.1 ^ 2 ∧ W t beta = t.1.2 ^ 2)
    (hfactor : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      (∀ i, 0 < W t i) →
        (lower t < upper t ∧
          sixNodeCanonicalCubic lam (W t) *
                sixNodeCanonicalCubic lam
                  (threeStepWeightMap lam (W t)) =
            sixNodeNodalPolynomial lam +
              Polynomial.C (threeStepWeightEnergy lam (W t)) ∧
          sixNodeExplicitRecoveredQuadratic lam (W t) =
            (Polynomial.X - Polynomial.C (lower t)) *
              (Polynomial.X - Polynomial.C (upper t))))
    (hcoprimeW : ∀ᶠ t in nhds target₀,
      IsCoprime (sixNodeCanonicalCubic lam (W t))
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W t))))
    (hlowerCanonical : ∀ᶠ t in nhds target₀,
      ∀ᶠ p in nhds (lowerSource t),
        sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * c.lowerR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.lowerQ p)
    (hupperCanonical : ∀ᶠ t in nhds target₀,
      ∀ᶠ p in nhds (upperSource t),
        sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * c.upperR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.upperQ p) :
    ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      0 < t.1.1 → 0 < t.1.2 →
        lowerUnit t * c.lowerQ (lowerSource t) = lowerRegularized t ∧
          upperUnit t * c.upperQ (upperSource t) = upperRegularized t := by
  filter_upwards [hretainedPositive, hamplitudeWeights, hfactor,
    hcoprimeW, hlowerCanonical, hupperCanonical] with
    t hretained hweights hgeom hcoprimeWt hlowerCanonicalAt
      hupperCanonicalAt
  intro hnormal hx hy
  have hwpos : ∀ i, 0 < W t i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hweights.1]
      exact sq_pos_of_pos hx
    by_cases hib : i = beta
    · subst i
      rw [hweights.2]
      exact sq_pos_of_pos hy
    exact hretained i hig hib
  obtain ⟨hrs, hfixedW, hK⟩ := hgeom hnormal hwpos
  constructor
  · rw [hlowerUnit t, hlowerSource t, hlowerRegularized t]
    exact upperRecoveryUnit_mul_lowerSquareCoefficient_eq_regularized
      hord hbeta hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwpos
        (hWSum t) hfixedW hcoprimeWt hK hrs c.lowerQ_continuous
        (by simpa only [hlowerSource t] using hlowerCanonicalAt)
  · rw [hupperUnit t, hupperSource t, hupperRegularized t]
    exact lowerRecoveryUnit_mul_upperSquareCoefficient_eq_regularized
      hord hgamma hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwpos
        (hWSum t) hfixedW hcoprimeWt hK hrs c.upperQ_continuous
        (by simpa only [hupperSource t] using hupperCanonicalAt)

/-- All fixed data used by the moving two-face path for the corner form of the transverse product identities. The derived maps below are named constants so elaboration does not
re-expand the signed weight chart and its moment determinants at every use. -/
structure SixNodeTransverseProductCornerContext
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) where
  hord : SixNodeStrictOrder lam
  hgamma : gamma = 1 ∨ gamma = 2
  hbeta : beta = 3 ∨ beta = 4
  hgb : gamma ≠ beta
  hgp : gamma ≠ pivot
  hbp : beta ≠ pivot
  horder : lam gamma < lam beta
  hbaseGamma : base gamma = 0
  hbaseBeta : base beta = 0
  hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i
  hdet : (finiteMomentGram 3 lam base).det ≠ 0
  henergy : threeStepWeightEnergy lam base ≠ 0
  hdetNext :
    (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0
  henergyNext :
    threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0
  hsum : ∑ i : Fin 6, base i = 1
  hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam base)
  hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))

namespace SixNodeTransverseProductCornerContext

variable {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}

def target₀
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    SixNodeSignedEndpointParameterizedTarget :=
  sixNodeSignedEndpointJointCoordinateMap lam base gamma beta pivot 0

def inv
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta :=
  sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) ctx.hord.injective ctx.hgb ctx.hbaseGamma
      ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext ctx.henergyNext
      ctx.hsum ctx.hfixed ctx.hcoprime

def movingInv
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedTarget :=
  sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) ctx.hord.injective ctx.hgb ctx.horder
      ctx.hbaseGamma ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext
      ctx.henergyNext ctx.hsum ctx.hfixed ctx.hcoprime

def source
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointParameterizedSource gamma beta :=
  ctx.inv (ctx.movingInv t)

def weight
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) : Fin 6 → ℝ :=
  sixNodeSignedEndpointTargetWeight
    base gamma beta pivot ctx.inv (ctx.movingInv t)

def lowerRoot
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot ctx.inv (ctx.movingInv t)

def upperRoot
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot ctx.inv (ctx.movingInv t)

theorem weight_sum
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) :
    ∑ i : Fin 6, ctx.weight t i = 1 := by
  change ∑ i : Fin 6, sixNodeSignedEndpointWeight
    base gamma beta pivot ((ctx.source t).2, (ctx.source t).1) i = 1
  exact sum_sixNodeSignedEndpointWeight ctx.hsum gamma beta pivot
    ((ctx.source t).2, (ctx.source t).1)

def lowerRawSource
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) :=
  sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot ctx.hbaseGamma ctx.hbaseBeta ctx.hgb ctx.hgp
      ctx.hbp ctx.hsum (ctx.weight t) (ctx.weight_sum t)

def upperRawSource
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) :=
  sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot ctx.hbaseGamma ctx.hbaseBeta ctx.hgb ctx.hgp
      ctx.hbp ctx.hsum (ctx.weight t) (ctx.weight_sum t)

def lowerUnit
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeExplicitUpperEndpointRecoveryUnit beta lam (ctx.weight t)
    (ctx.lowerRoot t) (ctx.upperRoot t)

def upperUnit
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (ctx.weight t)
    (ctx.lowerRoot t) (ctx.upperRoot t)

def lowerRegularized
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
    lam (sixNodeCanonicalCubic lam (ctx.weight t))
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam (ctx.weight t)))
      (threeStepWeightEnergy lam (ctx.weight t))
      (ctx.lowerRoot t) (ctx.upperRoot t)

def upperRegularized
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
    lam (sixNodeCanonicalCubic lam (ctx.weight t))
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam (ctx.weight t)))
      (threeStepWeightEnergy lam (ctx.weight t))
      (ctx.lowerRoot t) (ctx.upperRoot t)

theorem state_smooth_base
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    ContDiffAt ℝ ⊤ ctx.weight ctx.target₀ ∧
      ContDiffAt ℝ ⊤ ctx.lowerRoot ctx.target₀ ∧
      ContDiffAt ℝ ⊤ ctx.upperRoot ctx.target₀ ∧
      ctx.weight ctx.target₀ = base ∧
      ctx.lowerRoot ctx.target₀ = lam gamma ∧
      ctx.upperRoot ctx.target₀ = lam beta := by
  obtain ⟨hW, hlower, hupper, hW₀, hlower₀, hupper₀⟩ :=
    sixNodeSignedEndpointMovingNormal_state_smooth_base
      (pivot := pivot) ctx.hord.injective ctx.hgb ctx.horder
        ctx.hbaseGamma ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext
        ctx.henergyNext ctx.hsum ctx.hfixed ctx.hcoprime
  change ContDiffAt ℝ ⊤ ctx.weight ctx.target₀ at hW
  change ContDiffAt ℝ ⊤ ctx.lowerRoot ctx.target₀ at hlower
  change ContDiffAt ℝ ⊤ ctx.upperRoot ctx.target₀ at hupper
  change ctx.weight ctx.target₀ = base at hW₀
  change ctx.lowerRoot ctx.target₀ = lam gamma at hlower₀
  change ctx.upperRoot ctx.target₀ = lam beta at hupper₀
  exact ⟨hW, hlower, hupper, hW₀, hlower₀, hupper₀⟩

theorem lowerRawSource_continuousAt
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    ContinuousAt ctx.lowerRawSource ctx.target₀ := by
  have hW := ctx.state_smooth_base.1
  exact continuousAt_sixNodeSignedEndpointLowerRawSourceOfWeight
    ctx.hbaseGamma ctx.hbaseBeta ctx.hgb ctx.hgp ctx.hbp ctx.hsum
      hW.continuousAt ctx.weight_sum

theorem upperRawSource_continuousAt
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    ContinuousAt ctx.upperRawSource ctx.target₀ := by
  have hW := ctx.state_smooth_base.1
  exact continuousAt_sixNodeSignedEndpointUpperRawSourceOfWeight
    ctx.hbaseGamma ctx.hbaseBeta ctx.hgb ctx.hgp ctx.hbp ctx.hsum
      hW.continuousAt ctx.weight_sum

theorem lowerRawSource_target₀
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    ctx.lowerRawSource ctx.target₀ = 0 := by
  have hW₀ := ctx.state_smooth_base.2.2.2.1
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      change sixNodeSignedEndpointRetainedRaw base gamma beta pivot
          (ctx.weight ctx.target₀) i = 0
      rw [hW₀, sixNodeSignedEndpointRetainedRaw_self
        ctx.hbaseGamma ctx.hbaseBeta]
      rfl
    · change Real.sqrt (ctx.weight ctx.target₀ gamma) = 0
      rw [hW₀, ctx.hbaseGamma, Real.sqrt_zero]
  · change Real.sqrt (ctx.weight ctx.target₀ beta) = 0
    rw [hW₀, ctx.hbaseBeta, Real.sqrt_zero]

theorem upperRawSource_target₀
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot) :
    ctx.upperRawSource ctx.target₀ = 0 := by
  have hW₀ := ctx.state_smooth_base.2.2.2.1
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      change sixNodeSignedEndpointRetainedRaw base gamma beta pivot
          (ctx.weight ctx.target₀) i = 0
      rw [hW₀, sixNodeSignedEndpointRetainedRaw_self
        ctx.hbaseGamma ctx.hbaseBeta]
      rfl
    · change Real.sqrt (ctx.weight ctx.target₀ beta) = 0
      rw [hW₀, ctx.hbaseBeta, Real.sqrt_zero]
  · change Real.sqrt (ctx.weight ctx.target₀ gamma) = 0
    rw [hW₀, ctx.hbaseGamma, Real.sqrt_zero]

set_option maxHeartbeats 300000

/-- The two products along the named positive, zero-normal path. -/
theorem eventually_products
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    {d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot}
    (c : SixNodeSignedEndpointCanonicalReturnedNormalPairCore
      lam base gamma beta pivot d) :
    ∀ᶠ t in nhds ctx.target₀, t.2.2 = 0 →
      0 < t.1.1 → 0 < t.1.2 →
        ctx.lowerUnit t * c.lowerQ (ctx.lowerRawSource t) =
            ctx.lowerRegularized t ∧
          ctx.upperUnit t * c.upperQ (ctx.upperRawSource t) =
            ctx.upperRegularized t := by
  have hW := ctx.state_smooth_base.1
  have hW₀ := ctx.state_smooth_base.2.2.2.1
  rcases mem_nhds_iff.mp c.lower_identity with
    ⟨lowerOpen, hlowerOpenSub, hlowerOpen, hzeroLowerOpen⟩
  rcases mem_nhds_iff.mp c.upper_identity with
    ⟨upperOpen, hupperOpenSub, hupperOpen, hzeroUpperOpen⟩
  have hpLowerOpen : ∀ᶠ t in nhds ctx.target₀,
      ctx.lowerRawSource t ∈ lowerOpen := by
    have hpT : Tendsto ctx.lowerRawSource (nhds ctx.target₀) (nhds 0) := by
      simpa only [ctx.lowerRawSource_target₀] using
        ctx.lowerRawSource_continuousAt.tendsto
    exact hpT.eventually (hlowerOpen.mem_nhds hzeroLowerOpen)
  have hpUpperOpen : ∀ᶠ t in nhds ctx.target₀,
      ctx.upperRawSource t ∈ upperOpen := by
    have hpT : Tendsto ctx.upperRawSource (nhds ctx.target₀) (nhds 0) := by
      simpa only [ctx.upperRawSource_target₀] using
        ctx.upperRawSource_continuousAt.tendsto
    exact hpT.eventually (hupperOpen.mem_nhds hzeroUpperOpen)
  have hretainedPositive : ∀ᶠ t in nhds ctx.target₀,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < ctx.weight t i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with t
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with t
      intro _ hne
      exact (hne hib).elim
    have hi : Tendsto (fun t ↦ ctx.weight t i) (nhds ctx.target₀)
        (nhds (base i)) := by
      have ht := (continuousAt_apply i (ctx.weight ctx.target₀)).tendsto.comp
        hW.continuousAt.tendsto
      simpa only [Function.comp_def, hW₀] using ht
    have hpos := hi.eventually
      (eventually_gt_nhds (ctx.hbaseRetained i hig hib))
    filter_upwards [hpos] with t ht
    intro _ _
    exact ht
  have hmoving₀ : ctx.movingInv ctx.target₀ = ctx.target₀ := by
    exact sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) ctx.hord.injective ctx.hgb ctx.horder
        ctx.hbaseGamma ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext
        ctx.henergyNext ctx.hsum ctx.hfixed ctx.hcoprime
  have hmovingSmooth : ContDiffAt ℝ ⊤ ctx.movingInv ctx.target₀ := by
    exact contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) ctx.hord.injective ctx.hgb ctx.horder
        ctx.hbaseGamma ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext
        ctx.henergyNext ctx.hsum ctx.hfixed ctx.hcoprime
  have hmovingT : Tendsto ctx.movingInv (nhds ctx.target₀)
      (nhds ctx.target₀) := by
    simpa only [hmoving₀] using hmovingSmooth.continuousAt.tendsto
  have hmovingAmpRaw :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) ctx.hord.injective ctx.hgb ctx.horder
        ctx.hbaseGamma ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext
        ctx.henergyNext ctx.hsum ctx.hfixed ctx.hcoprime
  have hmovingAmp : ∀ᶠ t in nhds ctx.target₀,
      (ctx.movingInv t).1 = t.1 := by
    exact hmovingAmpRaw
  have hinvAmpRaw₀ :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) ctx.hord.injective ctx.hgb ctx.hbaseGamma
        ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext ctx.henergyNext
        ctx.hsum ctx.hfixed ctx.hcoprime
  have hinvAmpRaw : ∀ᶠ t in nhds ctx.target₀,
      (ctx.inv t).1 = t.1 := by
    exact hinvAmpRaw₀
  have hinvAmp := hmovingT.eventually hinvAmpRaw
  have hsourceAmp : ∀ᶠ t in nhds ctx.target₀,
      (ctx.source t).1 = t.1 := by
    filter_upwards [hmovingAmp, hinvAmp] with t hm hi
    rw [show (ctx.source t).1 = (ctx.movingInv t).1 by exact hi, hm]
  have hamplitudeWeights : ∀ᶠ t in nhds ctx.target₀,
      ctx.weight t gamma = t.1.1 ^ 2 ∧
        ctx.weight t beta = t.1.2 ^ 2 := by
    filter_upwards [hsourceAmp] with t hamp
    constructor
    · change sixNodeSignedEndpointWeight base gamma beta pivot
          ((ctx.source t).2, (ctx.source t).1) gamma = t.1.1 ^ 2
      rw [sixNodeSignedEndpointWeight_gamma ctx.hbaseGamma ctx.hgb ctx.hgp]
      change (ctx.source t).1.1 ^ 2 = t.1.1 ^ 2
      rw [hamp]
    · change sixNodeSignedEndpointWeight base gamma beta pivot
          ((ctx.source t).2, (ctx.source t).1) beta = t.1.2 ^ 2
      rw [sixNodeSignedEndpointWeight_beta ctx.hbaseBeta ctx.hgb ctx.hbp]
      change (ctx.source t).1.2 ^ 2 = t.1.2 ^ 2
      rw [hamp]
  have hfactorRaw :=
    eventually_sixNodeSignedEndpointMovingNormal_positiveSheet_factorData
      (pivot := pivot) ctx.hord.injective ctx.hgb ctx.horder
        ctx.hbaseGamma ctx.hbaseBeta ctx.hdet ctx.henergy ctx.hdetNext
        ctx.henergyNext ctx.hsum ctx.hfixed ctx.hcoprime
  have hfactor : ∀ᶠ t in nhds ctx.target₀, t.2.2 = 0 →
      (∀ i, 0 < ctx.weight t i) →
        (ctx.lowerRoot t < ctx.upperRoot t ∧
          sixNodeCanonicalCubic lam (ctx.weight t) *
                sixNodeCanonicalCubic lam
                  (threeStepWeightMap lam (ctx.weight t)) =
            sixNodeNodalPolynomial lam +
              Polynomial.C (threeStepWeightEnergy lam (ctx.weight t)) ∧
          sixNodeExplicitRecoveredQuadratic lam (ctx.weight t) =
            (Polynomial.X - Polynomial.C (ctx.lowerRoot t)) *
              (Polynomial.X - Polynomial.C (ctx.upperRoot t))) := by
    filter_upwards [hfactorRaw] with t ht
    intro hnormal hpositive
    have hpositiveRaw := hpositive
    simp only [weight, inv, movingInv] at hpositiveRaw
    have hgeomRaw := ht hnormal hpositiveRaw
    simpa only [weight, lowerRoot, upperRoot, inv, movingInv, target₀]
      using hgeomRaw.2
  have hcoprimeW : ∀ᶠ t in nhds ctx.target₀,
      IsCoprime (sixNodeCanonicalCubic lam (ctx.weight t))
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam (ctx.weight t))) := by
    have hWT : Tendsto ctx.weight (nhds ctx.target₀) (nhds base) := by
      simpa only [hW₀] using hW.continuousAt.tendsto
    exact hWT.eventually
      (eventually_sixNodeCanonicalCubics_coprime_of_regular_coprime
        ctx.hdet ctx.henergy ctx.hdetNext ctx.hcoprime)
  have hlowerCanonical : ∀ᶠ t in nhds ctx.target₀,
      ∀ᶠ p in nhds (ctx.lowerRawSource t),
        sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * c.lowerR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.lowerQ p := by
    filter_upwards [hpLowerOpen] with t hpLowerIn
    filter_upwards [hlowerOpen.mem_nhds hpLowerIn] with p hp
    exact hlowerOpenSub hp
  have hupperCanonical : ∀ᶠ t in nhds ctx.target₀,
      ∀ᶠ p in nhds (ctx.upperRawSource t),
        sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * c.upperR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.upperQ p := by
    filter_upwards [hpUpperOpen] with t hpUpperIn
    filter_upwards [hupperOpen.mem_nhds hpUpperIn] with p hp
    exact hupperOpenSub hp
  set_option maxHeartbeats 200000 in
    exact eventually_transverseProduct_products_of_positive_sheet_named
      ctx.hord ctx.hgamma ctx.hbeta ctx.hbaseGamma ctx.hbaseBeta ctx.hgb
        ctx.hgp ctx.hbp ctx.hsum c
        (target₀ := ctx.target₀)
        (W := ctx.weight)
        (lower := ctx.lowerRoot) (upper := ctx.upperRoot)
        (lowerSource := ctx.lowerRawSource)
        (upperSource := ctx.upperRawSource)
        (lowerUnit := ctx.lowerUnit) (upperUnit := ctx.upperUnit)
        (lowerRegularized := ctx.lowerRegularized)
        (upperRegularized := ctx.upperRegularized)
        ctx.weight_sum
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        hretainedPositive hamplitudeWeights hfactor hcoprimeW
        hlowerCanonical hupperCanonical

set_option maxHeartbeats 500000

/-- Continuation of the named positive path to its two-amplitude corner. -/
theorem products_at_corner
    (ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot)
    {d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot}
    (c : SixNodeSignedEndpointCanonicalReturnedNormalPairCore
      lam base gamma beta pivot d) :
    sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
          (lam gamma) (lam beta) *
        fderiv ℝ d.lowerColonAmp 0 (0, 1) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) (lam gamma) (lam beta) ∧
    sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
          (lam gamma) (lam beta) *
        fderiv ℝ d.upperColonAmp 0 (0, 1) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) (lam gamma) (lam beta) := by
  obtain ⟨hW, hlower, hupper, hW₀, hlower₀, hupper₀⟩ :=
    ctx.state_smooth_base
  have hamplitude₀ : ctx.target₀.1 = 0 := by rfl
  have hnormal₀ : ctx.target₀.2.2 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateMap_zero_normal
      ctx.hord.injective ctx.hdet ctx.henergy ctx.hdetNext
        ctx.henergyNext ctx.hfixed
  have hstateSmooth : ContDiffAt ℝ ⊤
      (fun t ↦ (ctx.weight t, (ctx.lowerRoot t, ctx.upperRoot t)))
        ctx.target₀ :=
    hW.prodMk (hlower.prodMk hupper)
  have hstate₀ :
      (ctx.weight ctx.target₀,
          (ctx.lowerRoot ctx.target₀, ctx.upperRoot ctx.target₀)) =
        (base, (lam gamma, lam beta)) := by
    rw [hW₀, hlower₀, hupper₀]
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos ctx.hbaseGamma ctx.hbaseBeta
      ctx.hbaseRetained ctx.henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns ctx.hord ctx.hbaseGamma ctx.hbaseBeta
      ctx.hbaseRetained ctx.hdet ctx.henergy ctx.hfixed
  have hPgamma :
      (sixNodeCanonicalCubic lam base).eval (lam gamma) ≠ 0 := by
    rcases ctx.hgamma with rfl | rfl
    · exact hP.2.1.ne'
    · exact hP.2.2.1.ne'
  have hPbeta :
      (sixNodeCanonicalCubic lam base).eval (lam beta) ≠ 0 := by
    rcases ctx.hbeta with rfl | rfl
    · exact hP.2.2.2.1.ne
    · exact hP.2.2.2.2.1.ne
  have hQgamma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval (lam gamma) ≠ 0 := by
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet ctx.hfixed gamma
    rw [hz, mul_zero] at hp
    exact ctx.henergy hp.symm
  have hQbeta : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval (lam beta) ≠ 0 := by
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet ctx.hfixed beta
    rw [hz, mul_zero] at hp
    exact ctx.henergy hp.symm
  have hPgammaEval :
      threeStepWeightEval lam base (lam gamma) ≠ 0 := by
    simpa only [sixNodeCanonicalCubic_eval] using hPgamma
  have hPbetaEval :
      threeStepWeightEval lam base (lam beta) ≠ 0 := by
    simpa only [sixNodeCanonicalCubic_eval] using hPbeta
  have hQgammaEval :
      threeStepWeightEval lam (threeStepWeightMap lam base)
          (lam gamma) ≠ 0 := by
    simpa only [sixNodeCanonicalCubic_eval] using hQgamma
  have hQbetaEval :
      threeStepWeightEval lam (threeStepWeightMap lam base)
          (lam beta) ≠ 0 := by
    simpa only [sixNodeCanonicalCubic_eval] using hQbeta
  have hlowerUnitCont : ContinuousAt ctx.lowerUnit ctx.target₀ := by
    have houter := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      ctx.hord ctx.hbeta ctx.hdet hP (rho := lam gamma)
    rw [← hstate₀] at houter
    exact (houter.comp ctx.target₀ hstateSmooth).continuousAt
  have hupperUnitCont : ContinuousAt ctx.upperUnit ctx.target₀ := by
    have houter := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      ctx.hord ctx.hgamma ctx.hdet hP (sigma := lam beta)
    rw [← hstate₀] at houter
    exact (houter.comp ctx.target₀ hstateSmooth).continuousAt
  have hlowerCoeffCont : ContinuousAt
      (fun t ↦ c.lowerQ (ctx.lowerRawSource t)) ctx.target₀ :=
    c.lowerQ_continuous.continuousAt.comp ctx.lowerRawSource_continuousAt
  have hupperCoeffCont : ContinuousAt
      (fun t ↦ c.upperQ (ctx.upperRawSource t)) ctx.target₀ :=
    c.upperQ_continuous.continuousAt.comp ctx.upperRawSource_continuousAt
  have hlowerRegularizedCont :
      ContinuousAt ctx.lowerRegularized ctx.target₀ := by
    exact continuousAt_sixNodeLowerReturnedNormalRegularized_comp
      hW.continuousAt hlower.continuousAt hupper.continuousAt
        (by simpa [hW₀] using ctx.hdet)
        (by simpa [hW₀] using ctx.henergy)
        (by simpa [hW₀] using ctx.hdetNext)
        (by simpa [hW₀, hlower₀] using hPgammaEval)
        (by simpa [hW₀, hlower₀] using hQgammaEval)
        (by simpa [hlower₀, hupper₀] using
          sub_ne_zero.mpr ctx.horder.ne')
  have hupperRegularizedCont :
      ContinuousAt ctx.upperRegularized ctx.target₀ := by
    exact continuousAt_sixNodeUpperReturnedNormalRegularized_comp
      hW.continuousAt hlower.continuousAt hupper.continuousAt
        (by simpa [hW₀] using ctx.hdet)
        (by simpa [hW₀] using ctx.henergy)
        (by simpa [hW₀] using ctx.hdetNext)
        (by simpa [hW₀, hupper₀] using hPbetaEval)
        (by simpa [hW₀, hupper₀] using hQbetaEval)
        (by simpa [hlower₀, hupper₀] using
          sub_ne_zero.mpr ctx.horder.ne')
  have hpairs := ctx.eventually_products c
  have hlowerCorner := eq_at_zeroAmplitude_zeroNormal_of_eventually_eq_positive
    hamplitude₀ hnormal₀ (hlowerUnitCont.mul hlowerCoeffCont)
      hlowerRegularizedCont
      (hpairs.mono fun t ht hn hx hy ↦ (ht hn hx hy).1)
  have hupperCorner := eq_at_zeroAmplitude_zeroNormal_of_eventually_eq_positive
    hamplitude₀ hnormal₀ (hupperUnitCont.mul hupperCoeffCont)
      hupperRegularizedCont
      (hpairs.mono fun t ht hn hx hy ↦ (ht hn hx hy).2)
  constructor
  · change ctx.lowerUnit ctx.target₀ *
        c.lowerQ (ctx.lowerRawSource ctx.target₀) =
      ctx.lowerRegularized ctx.target₀ at hlowerCorner
    rw [ctx.lowerRawSource_target₀, c.lowerQ_zero] at hlowerCorner
    change sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
          (lam gamma) (lam beta) *
        fderiv ℝ d.lowerColonAmp 0 (0, 1) = _
    simpa only [lowerUnit, lowerRegularized, hW₀, hlower₀, hupper₀]
      using hlowerCorner
  · change ctx.upperUnit ctx.target₀ *
        c.upperQ (ctx.upperRawSource ctx.target₀) =
      ctx.upperRegularized ctx.target₀ at hupperCorner
    rw [ctx.upperRawSource_target₀, c.upperQ_zero] at hupperCorner
    change sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
          (lam gamma) (lam beta) *
        fderiv ℝ d.upperColonAmp 0 (0, 1) = _
    simpa only [upperUnit, upperRegularized, hW₀, hlower₀, hupper₀]
      using hupperCorner

end SixNodeTransverseProductCornerContext

set_option maxHeartbeats 500000

/-- The two correctly normalized identities at a regular coprime
two-face base. The proof samples the canonical square coefficients on the
positive zero-normal sheet and then uses continuity at the corner. -/
theorem transverseProduct_products_of_canonicalReturnedNormalPairCore
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot}
    (c : SixNodeSignedEndpointCanonicalReturnedNormalPairCore
      lam base gamma beta pivot d) :
    sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
          (lam gamma) (lam beta) *
        fderiv ℝ d.lowerColonAmp 0 (0, 1) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) (lam gamma) (lam beta) ∧
    sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
          (lam gamma) (lam beta) *
        fderiv ℝ d.upperColonAmp 0 (0, 1) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) (lam gamma) (lam beta) := by
  let ctx : SixNodeTransverseProductCornerContext lam base gamma beta pivot :=
    { hord := hord
      hgamma := hgamma
      hbeta := hbeta
      hgb := hgb
      hgp := hgp
      hbp := hbp
      horder := horder
      hbaseGamma := hbaseGamma
      hbaseBeta := hbaseBeta
      hbaseRetained := hbaseRetained
      hdet := hdet
      henergy := henergy
      hdetNext := hdetNext
      henergyNext := henergyNext
      hsum := hsum
      hfixed := hfixed
      hcoprime := hcoprime }
  exact ctx.products_at_corner c


set_option maxHeartbeats 500000

/-- The collision-local core, together with regular coprime two-face
geometry, gives both fixed-multiplier returned-normal inequalities. This is
the direct form of the corner calculation. -/
theorem
    SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData.eventually_forward_of_regularCoprimeTwoFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {m : ℝ} (hm : m < 1) :
    (∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p) ∧
      ∀ᶠ p in nhds 0,
        0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p →
          m * sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p ≤
            sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p := by
  obtain ⟨c⟩ :=
    nonempty_sixNodeSignedEndpointCanonicalReturnedNormalPairCore_of_twoFaceReturnCoreData
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta d
  have hproducts := transverseProduct_products_of_canonicalReturnedNormalPairCore
    hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
      hcoprime c
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hbaseGamma]
    by_cases hib : i = beta
    · subst i
      rw [hbaseBeta]
    exact (hbaseRetained i hig hib).le
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hnextNonnegative :
      ∀ i, 0 ≤ threeStepWeightMap lam base i :=
    fun i ↦ threeStepWeightMap_nonneg hbaseNonnegative i
  have hHnextNonnegative :
      0 ≤ threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    exact Finset.sum_nonneg (fun i _ ↦
      mul_nonneg (hnextNonnegative i) (sq_nonneg _))
  have hHnext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base) :=
    lt_of_le_of_ne hHnextNonnegative henergyNext.symm
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hlowerUnit :
      0 < sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
        (lam gamma) (lam beta) :=
    sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
  have hupperUnit :
      0 < sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
        (lam gamma) (lam beta) :=
    sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
  have hrho : lam gamma ∈ Set.Icc (lam 1) (lam 2) := by
    rcases hgamma with rfl | rfl
    · exact ⟨le_rfl, hord.2.1.le⟩
    · exact ⟨hord.2.1.le, le_rfl⟩
  have hsigma : lam beta ∈ Set.Icc (lam 3) (lam 4) := by
    rcases hbeta with rfl | rfl
    · exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · exact ⟨hord.2.2.2.1.le, le_rfl⟩
  exact d.eventually_forward_of_transverseProduct_products
    hord hbaseNonnegative hdet hH hdetNext hHnext hfixed hgb
      hbaseGamma hbaseBeta hrho hsigma hlowerUnit hupperUnit
      hproducts.1 hproducts.2 hm

set_option maxHeartbeats 8000000

end

end ProofProject
