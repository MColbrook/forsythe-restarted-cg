module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankBridge
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRegularSquare
public import ProofProject.SixNodeWeightRootIncrementShear

@[expose] public section


/-!
# Rank-two cubic collision strata in the raw chart

The algebraic rank bridge gives two independent retained variations of the
actual affine factor normal. This file identifies those two variations with
the differentials of the four moving-root normal germs in the two reflected
raw orders. It then packages normalized horizontal vectors for the regular
pair-square constructor.

No statement here applies on the quadratic-common-factor locus, where the
retained normal pair has only one algebraically forced transverse direction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Along a purely retained line in the signed endpoint chart, the weight reconstruction is exactly the affine weight line. -/
theorem sixNodeSignedEndpointWeight_retainedLine
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    (fun s : ℝ ↦
      sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeCoordinateLine
          (sixNodeSignedEndpointWeightChartOrigin gamma beta)
          (v, ((0, 0) : ℝ × ℝ)) s)) =
      sixNodeAffineWeightLine base v.1 := by
  funext s i
  simp [sixNodeSignedEndpointWeight, sixNodeCoordinateLine,
    sixNodeSignedEndpointWeightChartOrigin, sixNodeAffineWeightLine,
    Pi.single_apply]

/-- On a retained tangent vector, the differentials of the two current
moving-root normals are evaluations of the actual affine-normal variation at
the two limiting endpoint roots.  Motion of the roots contributes no term,
because the base affine normal is identically zero. -/
theorem
    fderiv_sixNodeSignedEndpointCurrentMovingNormals_apply_retained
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
    (horder : lam gamma < lam beta)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    fderiv ℝ
        (sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)
        (v, ((0, 0) : ℝ × ℝ)) =
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) base v.1).eval (lam gamma) ∧
      fderiv ℝ
        (sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)
        (v, ((0, 0) : ℝ × ℝ)) =
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) base v.1).eval (lam beta) := by
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let origin : Chart := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let d : Chart := (v, ((0, 0) : ℝ × ℝ))
  let line : ℝ → Chart := sixNodeCoordinateLine origin d
  let W : Chart → Fin 6 → ℝ :=
    sixNodeSignedEndpointWeight base gamma beta pivot
  let F : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitFactorNormal lam
  let lower : Chart → ℝ :=
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
  let upper : Chart → ℝ :=
    sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
  have hline : HasDerivAt line d 0 := by
    simpa only [line] using hasDerivAt_sixNodeCoordinateLine origin d
  have hline0 : line 0 = origin := by
    simp [line, sixNodeCoordinateLine]
  have hWline : (fun s : ℝ ↦ W (line s)) =
      sixNodeAffineWeightLine base v.1 := by
    simpa only [W, line, origin, d] using
      sixNodeSignedEndpointWeight_retainedLine
        (base := base) (pivot := pivot) v
  have hWderiv : HasDerivAt (fun s : ℝ ↦ W (line s)) v.1 0 := by
    rw [hWline]
    exact hasDerivAt_sixNodeAffineWeightLine base v.1
  have hWzero : W (line 0) = base := by
    have h0 := congrFun hWline 0
    simpa using h0
  have hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hFzero : F base = 0 := by
    exact sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hK
  have haffine : ∀ᶠ s in nhds (0 : ℝ),
      (F (W (line s))).natDegree ≤ 1 := by
    filter_upwards
      [eventually_sixNodeAffineWeightLine_regular_denominators
        hdet henergy hdetNext henergyNext] with s hs
    rw [congrFun hWline s]
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hcoeffDiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun w ↦ (F w).coeff (j : ℕ)) base := by
    intro j
    exact (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j).differentiableAt (by simp)
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower origin :=
    contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hupperSmooth : ContDiffAt ℝ ⊤ upper origin :=
    contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlowerLineDiff : DifferentiableAt ℝ (fun s ↦ lower (line s)) 0 := by
    have hout : DifferentiableAt ℝ lower (line 0) := by
      rw [hline0]
      exact hlowerSmooth.differentiableAt (by simp)
    exact hout.comp 0 hline.differentiableAt
  have hupperLineDiff : DifferentiableAt ℝ (fun s ↦ upper (line s)) 0 := by
    have hout : DifferentiableAt ℝ upper (line 0) := by
      rw [hline0]
      exact hupperSmooth.differentiableAt (by simp)
    exact hout.comp 0 hline.differentiableAt
  have hlower0 : lower (line 0) = lam gamma := by
    rw [hline0]
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hupper0 : upper (line 0) = lam beta := by
    rw [hline0]
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hlowerEval : HasDerivAt
      (fun s ↦ (F (W (line s))).eval (lower (line s)))
      ((sixNodeAffinePolynomialDirectionalVariation F base v.1).eval
        (lam gamma)) 0 := by
    exact hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
      hWderiv hWzero hlowerLineDiff.hasDerivAt hlower0 hFzero
        haffine hcoeffDiff
  have hupperEval : HasDerivAt
      (fun s ↦ (F (W (line s))).eval (upper (line s)))
      ((sixNodeAffinePolynomialDirectionalVariation F base v.1).eval
        (lam beta)) 0 := by
    exact hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
      hWderiv hWzero hupperLineDiff.hasDerivAt hupper0 hFzero
        haffine hcoeffDiff
  have hlowerNormalDiff : DifferentiableAt ℝ
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot) origin :=
    (contDiffAt_sixNodeSignedEndpointCurrentLowerMovingNormal
      hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta)
      |>.differentiableAt (by simp)
  have hupperNormalDiff : DifferentiableAt ℝ
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot) origin :=
    (contDiffAt_sixNodeSignedEndpointCurrentUpperMovingNormal
      hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta)
      |>.differentiableAt (by simp)
  have hlowerChain : HasDerivAt
      (fun s ↦ sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot (line s))
      (fderiv ℝ
        (sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot) origin d) 0 :=
    hlowerNormalDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hupperChain : HasDerivAt
      (fun s ↦ sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot (line s))
      (fderiv ℝ
        (sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot) origin d) 0 :=
    hupperNormalDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  constructor
  · simpa only [F, W, lower, line, origin, d,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using
      hlowerChain.unique hlowerEval
  · simpa only [F, W, upper, line, origin, d,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using
      hupperChain.unique hupperEval

/-- Reordering into the lower raw collision chart does not alter a
horizontal retained derivative. -/
theorem fderiv_lowerRawColonPack_apply_retained
    {gamma beta : Fin 6}
    {f : SixNodeSignedEndpointWeightChartSpace gamma beta → ℝ}
    (hf : DifferentiableAt ℝ f
      (sixNodeSignedEndpointWeightChartOrigin gamma beta))
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    fderiv ℝ
        (fun p : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
          f (sixNodeSignedEndpointLowerRawColonPack p)) 0
        (((v, 0), 0) : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) =
      fderiv ℝ f
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)
        (v, ((0, 0) : ℝ × ℝ)) := by
  let rawD : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta := ((v, 0), 0)
  let chartD : SixNodeSignedEndpointWeightChartSpace gamma beta :=
    (v, ((0, 0) : ℝ × ℝ))
  let rawLine := sixNodeCoordinateLine
    (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) rawD
  let chartLine := sixNodeCoordinateLine
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) chartD
  have hpackDiff : DifferentiableAt ℝ
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change DifferentiableAt ℝ (fun p :
      SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
        (p.1.1, (p.1.2, p.2))) 0
    fun_prop
  have hpack0 : sixNodeSignedEndpointLowerRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hrawDiff : DifferentiableAt ℝ
      (fun p : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
        f (sixNodeSignedEndpointLowerRawColonPack p)) 0 := by
    have hout : DifferentiableAt ℝ f
        (sixNodeSignedEndpointLowerRawColonPack
          (gamma := gamma) (beta := beta) 0) := by
      rw [hpack0]
      exact hf
    exact hout.comp 0 hpackDiff
  have hrawLine := hasDerivAt_sixNodeCoordinateLine
    (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) rawD
  have hchartLine := hasDerivAt_sixNodeCoordinateLine
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) chartD
  have hrawChain : HasDerivAt
      (fun s ↦ f (sixNodeSignedEndpointLowerRawColonPack (rawLine s)))
      (fderiv ℝ
        (fun p : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
          f (sixNodeSignedEndpointLowerRawColonPack p)) 0 rawD) 0 := by
    apply hrawDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hrawLine
    simp [rawLine, sixNodeCoordinateLine]
  have hchartChain : HasDerivAt (fun s ↦ f (chartLine s))
      (fderiv ℝ f (sixNodeSignedEndpointWeightChartOrigin gamma beta)
        chartD) 0 := by
    apply hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hchartLine
    simp [chartLine, sixNodeCoordinateLine]
  have hsame :
      (fun s ↦ f (sixNodeSignedEndpointLowerRawColonPack (rawLine s))) =
        (fun s ↦ f (chartLine s)) := by
    funext s
    congr 1
  rw [hsame] at hrawChain
  simpa only [rawD, chartD] using hrawChain.unique hchartChain

/-- The reflected upper raw ordering has the same horizontal retained
derivative. -/
theorem fderiv_upperRawColonPack_apply_retained
    {gamma beta : Fin 6}
    {f : SixNodeSignedEndpointWeightChartSpace gamma beta → ℝ}
    (hf : DifferentiableAt ℝ f
      (sixNodeSignedEndpointWeightChartOrigin gamma beta))
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    fderiv ℝ
        (fun p : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
          f (sixNodeSignedEndpointUpperRawColonPack p)) 0
        (((v, 0), 0) : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) =
      fderiv ℝ f
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)
        (v, ((0, 0) : ℝ × ℝ)) := by
  let rawD : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta := ((v, 0), 0)
  let chartD : SixNodeSignedEndpointWeightChartSpace gamma beta :=
    (v, ((0, 0) : ℝ × ℝ))
  let rawLine := sixNodeCoordinateLine
    (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) rawD
  let chartLine := sixNodeCoordinateLine
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) chartD
  have hpackDiff : DifferentiableAt ℝ
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change DifferentiableAt ℝ (fun p :
      SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
        (p.1.1, (p.2, p.1.2))) 0
    fun_prop
  have hpack0 : sixNodeSignedEndpointUpperRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hrawDiff : DifferentiableAt ℝ
      (fun p : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
        f (sixNodeSignedEndpointUpperRawColonPack p)) 0 := by
    have hout : DifferentiableAt ℝ f
        (sixNodeSignedEndpointUpperRawColonPack
          (gamma := gamma) (beta := beta) 0) := by
      rw [hpack0]
      exact hf
    exact hout.comp 0 hpackDiff
  have hrawLine := hasDerivAt_sixNodeCoordinateLine
    (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) rawD
  have hchartLine := hasDerivAt_sixNodeCoordinateLine
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) chartD
  have hrawChain : HasDerivAt
      (fun s ↦ f (sixNodeSignedEndpointUpperRawColonPack (rawLine s)))
      (fderiv ℝ
        (fun p : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta ↦
          f (sixNodeSignedEndpointUpperRawColonPack p)) 0 rawD) 0 := by
    apply hrawDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hrawLine
    simp [rawLine, sixNodeCoordinateLine]
  have hchartChain : HasDerivAt (fun s ↦ f (chartLine s))
      (fderiv ℝ f (sixNodeSignedEndpointWeightChartOrigin gamma beta)
        chartD) 0 := by
    apply hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hchartLine
    simp [chartLine, sixNodeCoordinateLine]
  have hsame :
      (fun s ↦ f (sixNodeSignedEndpointUpperRawColonPack (rawLine s))) =
        (fun s ↦ f (chartLine s)) := by
    funext s
    congr 1
  rw [hsame] at hrawChain
  simpa only [rawD, chartD] using hrawChain.unique hchartChain

/-- The four raw normal differentials on a retained horizontal vector are
the two components of the retained endpoint-evaluation map. -/
theorem fderiv_sixNodeSignedEndpointRawNormals_apply_retained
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
    (horder : lam gamma < lam beta)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    fderiv ℝ
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) 0 (((v, 0), 0)) =
          sixNodeBoundaryRetainedNormalEvaluationMap
            lam base gamma beta v 0 ∧
      fderiv ℝ
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot) 0 (((v, 0), 0)) =
          sixNodeBoundaryRetainedNormalEvaluationMap
            lam base gamma beta v 1 ∧
      fderiv ℝ
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) 0 (((v, 0), 0)) =
          sixNodeBoundaryRetainedNormalEvaluationMap
            lam base gamma beta v 1 ∧
      fderiv ℝ
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) 0 (((v, 0), 0)) =
          sixNodeBoundaryRetainedNormalEvaluationMap
            lam base gamma beta v 0 := by
  have hcurrent :=
    fderiv_sixNodeSignedEndpointCurrentMovingNormals_apply_retained
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder v
  have hlowerDiff :=
    (contDiffAt_sixNodeSignedEndpointCurrentLowerMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt (by simp)
  have hupperDiff :=
    (contDiffAt_sixNodeSignedEndpointCurrentUpperMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt (by simp)
  have hlowerPack := fderiv_lowerRawColonPack_apply_retained hlowerDiff v
  have hupperPackLower := fderiv_upperRawColonPack_apply_retained hlowerDiff v
  have hlowerPackUpper := fderiv_lowerRawColonPack_apply_retained hupperDiff v
  have hupperPack := fderiv_upperRawColonPack_apply_retained hupperDiff v
  have hevalLower :
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) base v.1).eval (lam gamma) =
      sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 0 := by
    rw [sixNodeBoundaryRetainedNormalCoefficientMap_polynomial]
    simp [sixNodeBoundaryRetainedNormalEvaluationMap]
  have hevalUpper :
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) base v.1).eval (lam beta) =
      sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 1 := by
    rw [sixNodeBoundaryRetainedNormalCoefficientMap_polynomial]
    simp [sixNodeBoundaryRetainedNormalEvaluationMap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change fderiv ℝ
      (fun p ↦ sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p)) 0 (((v, 0), 0)) = _
    exact hlowerPack.trans (hcurrent.1.trans hevalLower)
  · change fderiv ℝ
      (fun p ↦ sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p)) 0 (((v, 0), 0)) = _
    exact hlowerPackUpper.trans (hcurrent.2.trans hevalUpper)
  · change fderiv ℝ
      (fun p ↦ sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p)) 0 (((v, 0), 0)) = _
    exact hupperPack.trans (hcurrent.2.trans hevalUpper)
  · change fderiv ℝ
      (fun p ↦ sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p)) 0 (((v, 0), 0)) = _
    exact hupperPackLower.trans (hcurrent.1.trans hevalLower)

/-- Surjectivity of the retained endpoint-evaluation map supplies the four
normalized horizontal vectors required by both reflected regular square
constructors. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData_of_normalEvaluationSurjective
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
    (horder : lam gamma < lam beta)
    (hsurj : Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta)) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) := by
  obtain ⟨v10, hv10⟩ := hsurj ![(1 : ℝ), (0 : ℝ)]
  obtain ⟨v01, hv01⟩ := hsurj ![(0 : ℝ), (1 : ℝ)]
  have hv10Lower : sixNodeBoundaryRetainedNormalEvaluationMap
      lam base gamma beta v10 0 = 1 := by
    simpa using congrFun hv10 0
  have hv10Upper : sixNodeBoundaryRetainedNormalEvaluationMap
      lam base gamma beta v10 1 = 0 := by
    simpa using congrFun hv10 1
  have hv01Lower : sixNodeBoundaryRetainedNormalEvaluationMap
      lam base gamma beta v01 0 = 0 := by
    simpa using congrFun hv01 0
  have hv01Upper : sixNodeBoundaryRetainedNormalEvaluationMap
      lam base gamma beta v01 1 = 1 := by
    simpa using congrFun hv01 1
  have h10 := fderiv_sixNodeSignedEndpointRawNormals_apply_retained
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder v10
  have h01 := fderiv_sixNodeSignedEndpointRawNormals_apply_retained
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder v01
  refine ⟨{
    lowerSVector := (v01, 0)
    lowerZVector := (v10, 0)
    lower_SS := ?_
    lower_SZ := ?_
    lower_ZS := ?_
    lower_ZZ := ?_
    upperSVector := (v10, 0)
    upperZVector := (v01, 0)
    upper_SS := ?_
    upper_SZ := ?_
    upper_ZS := ?_
    upper_ZZ := ?_ }⟩
  · exact h01.2.1.trans hv01Upper
  · exact h10.2.1.trans hv10Upper
  · exact h01.1.trans hv01Lower
  · exact h10.1.trans hv10Lower
  · exact h10.2.2.2.trans hv10Lower
  · exact h01.2.2.2.trans hv01Lower
  · exact h10.2.2.1.trans hv10Upper
  · exact h01.2.2.1.trans hv01Upper

/-- Algebraic rank two of the cubic factorisation obstruction produces the
actual normalized raw pair-submersion data. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
    (horder : lam gamma < lam beta)
    (hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base)))) = 2) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) := by
  have hcoeff : Function.Surjective
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta) :=
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_factorizationNormalRankTwo
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hNrank
  have heval : Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta) :=
    sixNodeBoundaryRetainedNormalEvaluationMap_surjective hlam hgb hcoeff
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData_of_normalEvaluationSurjective
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder heval

/-- Every rank-two factorisation stratum therefore has the complete paired
square, face-cancellation, and reduced-colon package. The separate
derivative identification is intentionally not part of `PairCoreData`.
-/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base)))) = 2) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  obtain ⟨d⟩ :=
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData_of_factorizationNormalRankTwo
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed horder hNrank
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_regularSquareData
      hlam hdet henergy hdetNext henergyNext hfixed hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hsum d

/-- Coprime limiting cubics lie in the completed rank-two stratum. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_coprime
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  apply
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_factorizationNormalRankTwo
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    (sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)) hcoprime

/-- A simple common factor also remains in the completed rank-two stratum. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_linear_gcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hG : Polynomial.IsMonicOfDegree G 1)
    (hA : Polynomial.IsMonicOfDegree A 2)
    (hB : Polynomial.IsMonicOfDegree B 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  apply
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_factorizationNormalRankTwo
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    hG hA hB hPA hQB hcoprime

end

end ProofProject
