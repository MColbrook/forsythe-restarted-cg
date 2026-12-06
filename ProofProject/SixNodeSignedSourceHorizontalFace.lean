module

public import ProofProject.SixNodeSignedSourceAnalyticOuterAdapter
public import ProofProject.SixNodeBoundarySingleNormalFixedReturn
public import ProofProject.FiveNodeCompletionFactorDefect

@[expose] public section


/-!
# The actual signed-source horizontal faces

This module gives the concrete finite identities.
In lower collision order the last coordinate is the upper signed
amplitude `y`. On its zero face the current upper recovered root is the
deleted spectral node `lam beta`. Consequently the opposite moving normal
is a nonvanishing root-gap times its affine shear, and the boundary
bracket is exactly the negative primary moving normal. The reflected upper
statements are proved in the same raw chart.

No assertion about radicality of the remaining scalar hypersurface is made
here; these identities reduce that assertion to the face obtained after
quotienting by the signed-amplitude coordinate.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

/-! ## Recognition of the deleted root on each horizontal face -/

/-- On the lower collision-order horizontal face `y = 0`, the current upper
labelled root is exactly the deleted node `lam beta`. -/
theorem eventually_sixNodeSignedEndpointLowerRaw_currentUpperRoot_face_eq_beta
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
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ in nhds 0,
      sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (p, 0)) = lam beta := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let embed : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (p.2, 0))
  let currentCoeff := sixNodeSignedEndpointCurrentQuadraticCoefficients
    lam base gamma beta pivot
  have hembed0 : embed 0 = origin := by
    rfl
  have hembed : ContinuousAt embed 0 := by
    fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hregularFace := hembedT.eventually hregular
  have hcurrentCont : ContinuousAt currentCoeff origin :=
    (contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy).continuousAt
  have hcurrentEmbed : ContinuousAt (fun p ↦ currentCoeff (embed p)) 0 := by
    simpa only [Function.comp_def] using
      hcurrentCont.comp_of_eq hembed hembed0
  have hcurrentOne : ContinuousAt
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
        currentCoeff (embed p) 1) 0 := by
    exact (continuous_apply (1 : Fin 2)).continuousAt.comp' hcurrentEmbed
  have hcurrentTau : ContinuousAt
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
        -currentCoeff (embed p) 1 - lam beta) 0 :=
    hcurrentOne.neg.sub continuousAt_const
  have hcurrentOrigin :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hcurrentOrder0 :
      -currentCoeff (embed 0) 1 - lam beta < lam beta := by
    rw [hembed0]
    change -sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot origin 1 - lam beta < lam beta
    rw [hcurrentOrigin.2]
    linarith
  have hcurrentOrder : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      -currentCoeff (embed p) 1 - lam beta < lam beta :=
    hcurrentTau (eventually_lt_nhds hcurrentOrder0)
  filter_upwards [hregularFace, hcurrentOrder] with
      p hpRegular hpCurrentOrder
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (embed p)
  have hwZero : w beta = 0 := by
    simpa [w, embed] using
      sixNodeSignedEndpointWeight_beta
        hbaseBeta hgb hbp (p.1, (p.2, 0))
  have hroot :=
    sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
      hlam hpRegular.1 hpRegular.2.1 hwZero
      (by simpa [currentCoeff,
          sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using
        hpCurrentOrder)
  simpa [sixNodeSignedEndpointLowerRawColonPack, embed,
    sixNodeSignedEndpointCurrentUpperRoot,
    sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using hroot

/-- Reflected recognition: on the upper collision-order face `x = 0`, the
current lower labelled root is exactly `lam gamma`. -/
theorem eventually_sixNodeSignedEndpointUpperRaw_currentLowerRoot_face_eq_gamma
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
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ in nhds 0,
      sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack (p, 0)) = lam gamma := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let embed : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (0, p.2))
  let currentCoeff := sixNodeSignedEndpointCurrentQuadraticCoefficients
    lam base gamma beta pivot
  have hembed0 : embed 0 = origin := by
    rfl
  have hembed : ContinuousAt embed 0 := by
    fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hregularFace := hembedT.eventually hregular
  have hcurrentCont : ContinuousAt currentCoeff origin :=
    (contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy).continuousAt
  have hcurrentEmbed : ContinuousAt (fun p ↦ currentCoeff (embed p)) 0 := by
    simpa only [Function.comp_def] using
      hcurrentCont.comp_of_eq hembed hembed0
  have hcurrentOne : ContinuousAt
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
        currentCoeff (embed p) 1) 0 := by
    exact (continuous_apply (1 : Fin 2)).continuousAt.comp' hcurrentEmbed
  have hcurrentTau : ContinuousAt
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
        -currentCoeff (embed p) 1 - lam gamma) 0 :=
    hcurrentOne.neg.sub continuousAt_const
  have hcurrentOrigin :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hcurrentOrder0 : lam gamma <
      -currentCoeff (embed 0) 1 - lam gamma := by
    rw [hembed0]
    change lam gamma <
      -sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot origin 1 - lam gamma
    rw [hcurrentOrigin.2]
    linarith
  have hcurrentOrder : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      lam gamma < -currentCoeff (embed p) 1 - lam gamma :=
    hcurrentTau (eventually_gt_nhds hcurrentOrder0)
  filter_upwards [hregularFace, hcurrentOrder] with
      p hpRegular hpCurrentOrder
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (embed p)
  have hwZero : w gamma = 0 := by
    simpa [w, embed] using
      sixNodeSignedEndpointWeight_gamma
        hbaseGamma hgb hgp (p.1, (0, p.2))
  have hroot :=
    sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
      hlam hpRegular.1 hpRegular.2.1 hwZero
      (by simpa [currentCoeff,
          sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using
        hpCurrentOrder)
  simpa [sixNodeSignedEndpointUpperRawColonPack, embed,
    sixNodeSignedEndpointCurrentLowerRoot,
    sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using hroot

/-! ## The actual unit-gap shear germs -/

/-- Root gap on the lower horizontal face. -/
def sixNodeSignedEndpointLowerRawHorizontalRootGap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) : ℝ :=
  lam beta -
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack (p, 0))

/-- The free affine shear on the lower horizontal face.  The denominator is
a unit near the origin because the two labelled roots are separated. -/
def sixNodeSignedEndpointLowerRawHorizontalShear
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) : ℝ :=
  sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot (p, 0) /
    sixNodeSignedEndpointLowerRawHorizontalRootGap
      lam base gamma beta pivot p

/-- The lower horizontal root gap is a nonzero analytic germ. -/
theorem analyticAt_sixNodeSignedEndpointLowerRawHorizontalRootGap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
        (sixNodeSignedEndpointLowerRawHorizontalRootGap
          lam base gamma beta pivot) 0 ∧
      sixNodeSignedEndpointLowerRawHorizontalRootGap
          lam base gamma beta pivot 0 ≠ 0 := by
  let embed : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (p.2, 0))
  have hembed : AnalyticAt ℝ embed 0 := by
    exact analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hroot := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hroot0 := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  constructor
  · change AnalyticAt ℝ
      (fun p ↦ lam beta -
        sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot (embed p)) 0
    have hrootAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (embed 0) := by
      change AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot)
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)
      exact hroot
    exact analyticAt_const.sub (hrootAt.comp hembed)
  · change lam beta -
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) ≠ 0
    rw [hroot0]
    exact sub_ne_zero.mpr horder.ne'

/-- On the lower horizontal face the actual opposite normal is exactly its
unit root-gap times the free shear. -/
theorem eventually_sixNodeSignedEndpointLowerRawOppositeNormal_eq_gap_mul_shear
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ in nhds 0,
      sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot (p, 0) =
        sixNodeSignedEndpointLowerRawHorizontalRootGap
            lam base gamma beta pivot p *
          sixNodeSignedEndpointLowerRawHorizontalShear
            lam base gamma beta pivot p := by
  obtain ⟨hgapA, hgap0⟩ :=
    analyticAt_sixNodeSignedEndpointLowerRawHorizontalRootGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hne := hgapA.continuousAt.eventually_ne hgap0
  filter_upwards [hne] with p hp
  unfold sixNodeSignedEndpointLowerRawHorizontalShear
  calc
    _ = (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot (p, 0) /
        sixNodeSignedEndpointLowerRawHorizontalRootGap
          lam base gamma beta pivot p) *
        sixNodeSignedEndpointLowerRawHorizontalRootGap
          lam base gamma beta pivot p :=
      (div_mul_cancel₀ _ hp).symm
    _ = _ := by ring

/-- The lower free shear is analytic; this is the concrete unit reduction
of the opposite normal used before the colon calculation. -/
theorem analyticAt_sixNodeSignedEndpointLowerRawHorizontalShear
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawHorizontalShear
        lam base gamma beta pivot) 0 := by
  let face : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ (p, 0)
  have hface : AnalyticAt ℝ face 0 :=
    analyticAt_id.prod analyticAt_const
  have hopp := analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  obtain ⟨hgap, hgap0⟩ :=
    analyticAt_sixNodeSignedEndpointLowerRawHorizontalRootGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hoppAt : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) (face 0) := by
    change AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0
    exact hopp
  exact (hoppAt.comp hface).div hgap hgap0

/-! ## brackets on the actual face -/

/-- The lower boundary bracket, written directly in the raw
horizontal source chart. -/
def sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) : ℝ :=
  let chart := sixNodeSignedEndpointLowerRawColonPack (p, 0)
  let w := sixNodeSignedEndpointWeight base gamma beta pivot chart
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot chart
  sixNodeAffineBracket (sixNodeExplicitFactorNormal lam w)
    (sixNodeBoundaryQuadraticQuotient rho (lam beta) (lam beta))

/-- The finite computation on the lower horizontal face:
the boundary bracket is the negative primary moving normal. -/
theorem eventually_sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket_eq_neg_primary
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ in nhds 0,
      sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket
          lam base gamma beta pivot p =
        -sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot (p, 0) := by
  let face : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (p.2, 0))
  have hface0 : face 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hfaceT : Tendsto face (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hc : ContinuousAt face 0 := by
      fun_prop
    simpa only [hface0] using hc.tendsto
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  obtain ⟨hgapA, hgap0⟩ :=
    analyticAt_sixNodeSignedEndpointLowerRawHorizontalRootGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hgapNe := hgapA.continuousAt.eventually_ne hgap0
  filter_upwards [hfaceT.eventually hregular, hgapNe] with p hpRegular hpGap
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (face p)
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (face p)
  have hdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hpRegular.1 hpRegular.2.1 hpRegular.2.2.1 hpRegular.2.2.2
  have hrb : rho ≠ lam beta := by
    change lam beta - rho ≠ 0 at hpGap
    exact (sub_ne_zero.mp hpGap).symm
  have hbracket := sixNode_boundaryBracket_endpointFace_eq_neg_rootNormal
    hdegree hrb
  simpa [sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket,
    sixNodeSignedEndpointLowerRawPrimaryNormal,
    sixNodeSignedEndpointCurrentLowerMovingNormal,
    sixNodeSignedEndpointLowerRawColonPack, face, w, rho] using hbracket

/-- The lower boundary bracket is analytic at the face origin. -/
theorem analyticAt_sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket
        lam base gamma beta pivot) 0 := by
  let face : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ (p, 0)
  have hface : AnalyticAt ℝ face 0 :=
    analyticAt_id.prod analyticAt_const
  have hprimary := analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have heq :=
    eventually_sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket_eq_neg_primary
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder
  have hprimaryAt : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) (face 0) := by
    change AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0
    exact hprimary
  have heq' :
      (fun p ↦ -sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot (p, 0)) =ᶠ[nhds 0]
      sixNodeSignedEndpointLowerRawHorizontalBoundaryBracket
        lam base gamma beta pivot := by
    filter_upwards [heq] with p hp
    exact hp.symm
  exact ((hprimaryAt.comp hface).neg).congr heq'

/-! ## The scalar face normal in top product-defect coordinates -/

/-- On the deleted-`beta` face, evaluation of the affine factor normal at
the other recovered root loses every dependence on that moving root. It is
the single displayed linear combination of the two top coefficients of the
cubic-product defect. This is the concrete scalar hypersurface whose
reducedness is. -/
theorem sixNodeSignedEndpointLowerRawPrimaryNormal_eq_productDefect_top
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack (p, 0)))).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack (p, 0))) ≠ 0)
    (hupper : sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack (p, 0)) = lam beta) :
    sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot (p, 0) =
      let w := sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack (p, 0))
      let R := sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) -
        sixNodeNodalPolynomial lam
      R.coeff 4 -
        (lam beta + (sixNodeNodalPolynomial lam).coeff 5) * R.coeff 5 := by
  let chart := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta) (p, 0)
  let w := sixNodeSignedEndpointWeight base gamma beta pivot chart
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let R := P * Q - D
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot chart
  have hK : K.IsMonicOfDegree 2 := by
    simpa [K, w] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using sixNodeCanonicalCubic_isMonicOfDegree lam w
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam w)
  have hD : D.IsMonicOfDegree 6 := by
    simpa [D] using sixNodeNodalPolynomial_isMonicOfDegree lam
  have hR : R.natDegree ≤ 5 := by
    have hPQ : (P * Q).IsMonicOfDegree 6 := by
      simpa using hP.mul hQ
    have hlt : R.natDegree < 6 := by
      exact hPQ.natDegree_sub_lt (by omega) hD
    omega
  have hnormal : sixNodeExplicitFactorNormal lam w =
      sixNodeMonicSexticAffineTopQuotient D (K * R) := by
    simpa [D, K, P, Q, R, w] using
      (sixNodeExplicitFactorNormal_eq_affineFactorDefect (lam := lam)
        (w := w) hK)
  have heval := sixNodeMonicSexticAffineTopQuotient_mul_defect_eval
    (D := D) (K := K) (R := R) rho hK hR
  have hsum : rho + lam beta = -K.coeff 1 := by
    have hs := sixNodeLowerRoot_add_upperRoot
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot chart)
    change rho +
        sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot chart =
      -(sixNodeSignedEndpointCurrentQuadraticCoefficients
          lam base gamma beta pivot chart) 1 at hs
    rw [hupper] at hs
    simpa [K, w, chart,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients] using hs
  change (sixNodeExplicitFactorNormal lam w).eval rho = _
  rw [hnormal, heval]
  dsimp only [R, P, Q, D, w, chart]
  rw [show rho + K.coeff 1 = -lam beta by linarith]
  ring

/-! ## Reflected unit-gap shear and bracket -/

def sixNodeSignedEndpointUpperRawHorizontalRootGap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) : ℝ :=
  sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack (p, 0)) - lam gamma

def sixNodeSignedEndpointUpperRawHorizontalShear
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) : ℝ :=
  sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot (p, 0) /
    sixNodeSignedEndpointUpperRawHorizontalRootGap
      lam base gamma beta pivot p

theorem analyticAt_sixNodeSignedEndpointUpperRawHorizontalRootGap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawHorizontalRootGap
          lam base gamma beta pivot) 0 ∧
      sixNodeSignedEndpointUpperRawHorizontalRootGap
          lam base gamma beta pivot 0 ≠ 0 := by
  let embed : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (0, p.2))
  have hembed : AnalyticAt ℝ embed 0 := by
    exact analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  have hroot := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hroot0 := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  constructor
  · change AnalyticAt ℝ
      (fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot (embed p) - lam gamma) 0
    have hrootAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (embed 0) := by
      change AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot)
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)
      exact hroot
    exact (hrootAt.comp hembed).sub analyticAt_const
  · change sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta) -
      lam gamma ≠ 0
    rw [hroot0]
    exact sub_ne_zero.mpr horder.ne'

theorem eventually_sixNodeSignedEndpointUpperRawOppositeNormal_eq_gap_mul_shear
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ in nhds 0,
      sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot (p, 0) =
        sixNodeSignedEndpointUpperRawHorizontalRootGap
            lam base gamma beta pivot p *
          sixNodeSignedEndpointUpperRawHorizontalShear
            lam base gamma beta pivot p := by
  obtain ⟨hgapA, hgap0⟩ :=
    analyticAt_sixNodeSignedEndpointUpperRawHorizontalRootGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hne := hgapA.continuousAt.eventually_ne hgap0
  filter_upwards [hne] with p hp
  unfold sixNodeSignedEndpointUpperRawHorizontalShear
  calc
    _ = (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot (p, 0) /
        sixNodeSignedEndpointUpperRawHorizontalRootGap
          lam base gamma beta pivot p) *
        sixNodeSignedEndpointUpperRawHorizontalRootGap
          lam base gamma beta pivot p :=
      (div_mul_cancel₀ _ hp).symm
    _ = _ := by ring

theorem analyticAt_sixNodeSignedEndpointUpperRawHorizontalShear
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawHorizontalShear
        lam base gamma beta pivot) 0 := by
  let face : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ (p, 0)
  have hface : AnalyticAt ℝ face 0 :=
    analyticAt_id.prod analyticAt_const
  have hopp := analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  obtain ⟨hgap, hgap0⟩ :=
    analyticAt_sixNodeSignedEndpointUpperRawHorizontalRootGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hoppAt : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) (face 0) := by
    change AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0
    exact hopp
  exact (hoppAt.comp hface).div hgap hgap0

def sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) : ℝ :=
  let chart := sixNodeSignedEndpointUpperRawColonPack (p, 0)
  let w := sixNodeSignedEndpointWeight base gamma beta pivot chart
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot chart
  sixNodeAffineBracket (sixNodeExplicitFactorNormal lam w)
    (sixNodeBoundaryQuadraticQuotient sigma (lam gamma) (lam gamma))

theorem eventually_sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket_eq_neg_primary
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ in nhds 0,
      sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket
          lam base gamma beta pivot p =
        -sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot (p, 0) := by
  let face : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (0, p.2))
  have hface0 : face 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hfaceT : Tendsto face (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hc : ContinuousAt face 0 := by
      fun_prop
    simpa only [hface0] using hc.tendsto
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  obtain ⟨hgapA, hgap0⟩ :=
    analyticAt_sixNodeSignedEndpointUpperRawHorizontalRootGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hgapNe := hgapA.continuousAt.eventually_ne hgap0
  filter_upwards [hfaceT.eventually hregular, hgapNe] with p hpRegular hpGap
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (face p)
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (face p)
  have hdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hpRegular.1 hpRegular.2.1 hpRegular.2.2.1 hpRegular.2.2.2
  have hsg : sigma ≠ lam gamma := by
    change sigma - lam gamma ≠ 0 at hpGap
    exact sub_ne_zero.mp hpGap
  have hbracket := sixNode_boundaryBracket_endpointFace_eq_neg_rootNormal
    hdegree hsg
  simpa [sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket,
    sixNodeSignedEndpointUpperRawPrimaryNormal,
    sixNodeSignedEndpointCurrentUpperMovingNormal,
    sixNodeSignedEndpointUpperRawColonPack, face, w, sigma] using hbracket

theorem analyticAt_sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket
        lam base gamma beta pivot) 0 := by
  let face : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ (p, 0)
  have hface : AnalyticAt ℝ face 0 :=
    analyticAt_id.prod analyticAt_const
  have hprimary := analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have heq :=
    eventually_sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket_eq_neg_primary
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder
  have hprimaryAt : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) (face 0) := by
    change AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0
    exact hprimary
  have heq' :
      (fun p ↦ -sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot (p, 0)) =ᶠ[nhds 0]
      sixNodeSignedEndpointUpperRawHorizontalBoundaryBracket
        lam base gamma beta pivot := by
    filter_upwards [heq] with p hp
    exact hp.symm
  exact ((hprimaryAt.comp hface).neg).congr heq'

end

end ProofProject
