module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRegularSquare
public import ProofProject.PairSubmersionSquareCancellation
public import ProofProject.SixNodeBoundarySingleNormalFixedReturn
public import ProofProject.SixNodeSignedSourceHorizontalFace

@[expose] public section


/-!
# Horizontal-face vanishing for the root outer quotient

On a deleted endpoint face, vanishing of the remaining moving factor normal
makes the complete two-block return fixed. The root increment is
therefore zero. After its already-proved signed-amplitude square factor is
removed, the analytic outer quotient vanishes on the primary-normal face.

The only cancellation at the collision point is the elementary rank-two
pair-submersion cancellation between the signed amplitude and the primary
normal. No returned-normal pair core is used here.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- Elementary labelled factorization of a separated monic quadratic. -/
theorem monicQuadratic_eq_factored_formula_roots
    {K : Polynomial ℝ} (hK : K.IsMonicOfDegree 2)
    (horder :
      sixNodeLowerRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i) <
        sixNodeUpperRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i)) :
    K =
      (Polynomial.X - Polynomial.C
        (sixNodeLowerRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i))) *
      (Polynomial.X - Polynomial.C
        (sixNodeUpperRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i))) := by
  let k : Fin 2 → ℝ := fun i ↦ K.coeff i
  let rho := sixNodeLowerRootOfCoefficients k
  let sigma := sixNodeUpperRootOfCoefficients k
  have hsqrtPos : 0 < Real.sqrt (sixNodeQuadraticDiscriminant k) := by
    rw [← sixNodeUpperRoot_sub_lowerRoot]
    exact sub_pos.mpr horder
  have hdisc : 0 ≤ sixNodeQuadraticDiscriminant k :=
    (Real.sqrt_pos.1 hsqrtPos).le
  have hrho : K.eval rho = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hK]
    exact sixNodeLowerRootOfCoefficients_equation hdisc
  have hsigma : K.eval sigma = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hK]
    exact sixNodeUpperRootOfCoefficients_equation hdisc
  simpa [k, rho, sigma] using
    (monicQuadratic_eq_of_returnedRootPair hK
      ⟨hrho, hsigma, ne_of_lt horder⟩)

/-! ## Lower face -/

/-- On the lower collision-order horizontal face, the outer quotient
vanishes wherever the primary normal vanishes.  Rank two is used only to
make that primary normal transverse to the lower signed amplitude. -/
theorem eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_eq_zero_on_primary_face_of_rankTwo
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (horder : lam gamma < lam beta)
    (rankTwo : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
            lam base gamma beta pivot (p, 0) = 0 := by
  let normalS :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ p.2
  let normalZ :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot (p, 0)
  let q : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot (p, 0)
  let vS : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    (0, 1)
  let vZ : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    rankTwo.lowerZVector - rankTwo.lowerZVector.2 • vS
  have hnormalS : ContDiffAt ℝ 1 normalS 0 := by
    dsimp only [normalS]
    fun_prop
  have hnormalZTop : ContDiffAt ℝ ⊤ normalZ 0 := by
    let face :
        sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      fun p ↦ (p, 0)
    have hface : AnalyticAt ℝ face 0 :=
      analyticAt_id.prod analyticAt_const
    have hz := analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have hzAt : AnalyticAt ℝ
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) (face 0) := by
      rw [show face 0 = 0 by rfl]
      exact hz
    have hcomp := AnalyticAt.comp
      (g := sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) (f := face) hzAt hface
    simpa only [normalZ, face, Function.comp_def] using hcomp.contDiffAt
  have hnormalZ : ContDiffAt ℝ 1 normalZ 0 :=
    hnormalZTop.of_le (by norm_num)
  have hqTop : ContDiffAt ℝ ⊤ q 0 := by
    let face :
        sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      fun p ↦ (p, 0)
    have hface : AnalyticAt ℝ face 0 :=
      analyticAt_id.prod analyticAt_const
    have hqRaw :=
      analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
    have hqAt : AnalyticAt ℝ
        (sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
          lam base gamma beta pivot) (face 0) := by
      rw [show face 0 = 0 by rfl]
      exact hqRaw
    have hcomp := AnalyticAt.comp
      (g := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
        lam base gamma beta pivot) (f := face) hqAt hface
    simpa only [q, face, Function.comp_def] using hcomp.contDiffAt
  have hq : ContDiffAt ℝ 0 q 0 := hqTop.of_le (by norm_num)
  have hnormalS0 : normalS 0 = 0 := rfl
  have hnormalZ0 : normalZ 0 = 0 := by
    have hzero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
    change sixNodeSignedEndpointLowerRawPrimaryNormal lam base gamma beta pivot
      (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0)) = 0
    rw [show (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      0) : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
        0 by simp]
    exact hzero.1
  have hsnd : fderiv ℝ
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
      0 = ContinuousLinearMap.snd ℝ
        (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ := by
    exact (ContinuousLinearMap.snd ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ).hasFDerivAt.fderiv
  have hSS : fderiv ℝ normalS 0 vS = 1 := by
    rw [show normalS =
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
        by rfl, hsnd]
    rfl
  have hZS : fderiv ℝ normalZ 0 vS = 0 := by
    let zCurve : ℝ → ℝ := fun x ↦ normalZ (0, x)
    have hinner : HasDerivAt
        (fun x : ℝ ↦
          ((0, x) : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
        vS 0 := by
      have hin : HasFDerivAt
          (ContinuousLinearMap.inr ℝ
            (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ :
              ℝ → sixNodeSignedEndpointRetainedTangent gamma beta × ℝ)
          (ContinuousLinearMap.inr ℝ
            (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ) 0 :=
        (ContinuousLinearMap.inr ℝ
          (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ).hasFDerivAt
      change HasFDerivAt
        (fun x : ℝ ↦
          ((0, x) : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
        _ 0 at hin
      have hv : (ContinuousLinearMap.inr ℝ
          (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ) 1 = vS :=
        rfl
      simpa only [hv] using hin.hasDerivAt
    have hcurve : HasDerivAt zCurve (fderiv ℝ normalZ 0 vS) 0 := by
      have hout :=
        (hnormalZTop.differentiableAt (by norm_num)).hasFDerivAt
      simpa only [zCurve, Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hout hinner
    have heven : (fun x : ℝ ↦ zCurve (-x)) = zCurve := by
      funext x
      exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
        lam base gamma beta pivot 0 x 0).1
    exact ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hcurve (Filter.Eventually.of_forall (congrFun heven))
  have hSZ : fderiv ℝ normalS 0 vZ = 0 := by
    rw [show normalS =
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
        by rfl, hsnd]
    simp [vZ, vS]
  have hZZ : fderiv ℝ normalZ 0 vZ = 1 := by
    have hbaseDeriv :
        fderiv ℝ normalZ 0 rankTwo.lowerZVector = 1 := by
      have hrawDiff :=
        (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta).differentiableAt
      have happ := fderiv_horizontalFace_apply
        (f := sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot)
        (x₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
        (v := rankTwo.lowerZVector) hrawDiff
      rw [show (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
        0) : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
          0 by simp] at happ
      simpa only [normalZ] using happ.trans rankTwo.lower_ZZ
    rw [show vZ = rankTwo.lowerZVector -
        rankTwo.lowerZVector.2 • vS by rfl, map_sub, map_smul,
      hbaseDeriv, hZS]
    simp
  let qOuter :=
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  let pack :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    fun p ↦ ((p.1, 0), p.2)
  have hpack0 : pack 0 = 0 := rfl
  have hpack : Tendsto pack (nhds 0) (nhds 0) := by
    have hc : ContinuousAt pack 0 := by
      dsimp only [pack]
      fun_prop
    simpa only [hpack0] using hc.tendsto
  have houterFace := hpack.eventually houter
  let chart :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ sixNodeSignedEndpointLowerRawColonPack (p, 0)
  have hchart0 : chart 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hchart : Tendsto chart (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hc : ContinuousAt chart 0 := by
      change ContinuousAt
        (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
          (p.1, (p.2, 0))) 0
      fun_prop
    simpa only [hchart0] using hc.tendsto
  have hregularFace := hchart.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hupperFace :=
    eventually_sixNodeSignedEndpointLowerRaw_currentUpperRoot_face_eq_beta
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder
  have hlowerOrder : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
          (chart p) < lam beta := by
    let lower := sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot
    have hlowerSmooth : ContDiffAt ℝ ⊤ lower
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
      contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
        hlam hdet henergy hgb hbaseGamma hbaseBeta
    obtain ⟨hcoeff0, hcoeff1⟩ :=
      sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hlower0 : lower (sixNodeSignedEndpointWeightChartOrigin gamma beta) =
        lam gamma :=
      sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 horder
    have ht := hlowerSmooth.continuousAt.tendsto.comp hchart
    rw [hlower0] at ht
    exact ht.eventually (eventually_lt_nhds horder)
  have hproduct : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      normalZ p = 0 → normalS p ^ 2 * q p = 0 := by
    filter_upwards [houterFace, hregularFace, hupperFace, hlowerOrder] with
        p hpOuter hpRegular hpUpper hpOrder
    intro hz
    let w := sixNodeSignedEndpointWeight base gamma beta pivot (chart p)
    let rho := sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (chart p)
    let sigma := sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (chart p)
    have hsumW : ∑ i : Fin 6, w i = 1 :=
      sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (chart p)
    have hzero : w beta = 0 := by
      simpa [w, chart, sixNodeSignedEndpointLowerRawColonPack] using
        sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp (chart p)
    have hrs : rho < sigma := by
      rw [show sigma = lam beta by simpa only [sigma] using hpUpper]
      simpa only [rho] using hpOrder
    have hKmonic :
        (sixNodeExplicitRecoveredQuadratic lam w).IsMonicOfDegree 2 :=
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hpRegular.1 hpRegular.2.1
    have hK : sixNodeExplicitRecoveredQuadratic lam w =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C (lam beta)) := by
      have hroots := monicQuadratic_eq_factored_formula_roots hKmonic hrs
      have hcoeff :
          (fun i : Fin 2 ↦
            (sixNodeExplicitRecoveredQuadratic lam w).coeff (i : ℕ)) =
            sixNodeExplicitRecoveredQuadraticCoefficients lam w := rfl
      rw [hcoeff] at hroots
      have hroots' : sixNodeExplicitRecoveredQuadratic lam w =
          (Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma) := by
        simpa only [rho, sigma, w,
          sixNodeSignedEndpointCurrentLowerRoot,
          sixNodeSignedEndpointCurrentUpperRoot,
          sixNodeSignedEndpointCurrentQuadraticCoefficients] using hroots
      rw [show sigma = lam beta by simpa only [sigma] using hpUpper] at hroots'
      exact hroots'
    have hnormal :
        (sixNodeExplicitFactorNormal lam w).eval rho = 0 := by
      simpa [normalZ, w, rho, chart,
        sixNodeSignedEndpointLowerRawPrimaryNormal,
        sixNodeSignedEndpointLowerRawColonPack,
        sixNodeSignedEndpointCurrentLowerMovingNormal] using hz
    have hfixedReturn : threeStepWeightReturn lam w = w :=
      threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
        hlam hpRegular.1 hpRegular.2.1 hpRegular.2.2.1 hpRegular.2.2.2
          hsumW hzero rfl hK hnormal
    have hdelta : sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot (chart p) = 0 := by
      simp only [sixNodeSignedEndpointLowerRootIncrement,
        sixNodeSignedEndpointReturnedLowerRoot,
        sixNodeSignedEndpointCurrentLowerRoot,
        sixNodeSignedEndpointReturnedQuadraticCoefficients,
        sixNodeSignedEndpointCurrentQuadraticCoefficients]
      rw [show threeStepWeightReturn lam
          (sixNodeSignedEndpointWeight base gamma beta pivot (chart p)) =
            sixNodeSignedEndpointWeight base gamma beta pivot (chart p) by
        simpa only [w] using hfixedReturn]
      exact sub_self _
    change sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot (chart p) = normalS p ^ 2 * q p at hpOuter
    rw [← hpOuter, hdelta]
  exact eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
    hnormalS hnormalZ hnormalS0 hnormalZ0 hSS hSZ hZS hZZ hq hproduct

/-! ## Upper face -/

/-- Reflected upper collision-order horizontal-face vanishing. -/
theorem eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_eq_zero_on_primary_face_of_rankTwo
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (horder : lam gamma < lam beta)
    (rankTwo : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
            lam base gamma beta pivot (p, 0) = 0 := by
  let normalS :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ p.2
  let normalZ :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot (p, 0)
  let q : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot (p, 0)
  let vS : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    (0, 1)
  let vZ : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    rankTwo.upperZVector - rankTwo.upperZVector.2 • vS
  have hnormalS : ContDiffAt ℝ 1 normalS 0 := by
    dsimp only [normalS]
    fun_prop
  have hnormalZTop : ContDiffAt ℝ ⊤ normalZ 0 := by
    let face :
        sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      fun p ↦ (p, 0)
    have hface : AnalyticAt ℝ face 0 :=
      analyticAt_id.prod analyticAt_const
    have hz := analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have hzAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) (face 0) := by
      rw [show face 0 = 0 by rfl]
      exact hz
    have hcomp := AnalyticAt.comp
      (g := sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) (f := face) hzAt hface
    simpa only [normalZ, face, Function.comp_def] using hcomp.contDiffAt
  have hnormalZ : ContDiffAt ℝ 1 normalZ 0 :=
    hnormalZTop.of_le (by norm_num)
  have hqTop : ContDiffAt ℝ ⊤ q 0 := by
    let face :
        sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      fun p ↦ (p, 0)
    have hface : AnalyticAt ℝ face 0 :=
      analyticAt_id.prod analyticAt_const
    have hqRaw :=
      analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
    have hqAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
          lam base gamma beta pivot) (face 0) := by
      rw [show face 0 = 0 by rfl]
      exact hqRaw
    have hcomp := AnalyticAt.comp
      (g := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
        lam base gamma beta pivot) (f := face) hqAt hface
    simpa only [q, face, Function.comp_def] using hcomp.contDiffAt
  have hq : ContDiffAt ℝ 0 q 0 := hqTop.of_le (by norm_num)
  have hnormalS0 : normalS 0 = 0 := rfl
  have hnormalZ0 : normalZ 0 = 0 := by
    have hzero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
    change sixNodeSignedEndpointUpperRawPrimaryNormal lam base gamma beta pivot
      (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0)) = 0
    rw [show (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      0) : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
        0 by simp]
    exact hzero.2.2.1
  have hsnd : fderiv ℝ
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
      0 = ContinuousLinearMap.snd ℝ
        (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ := by
    exact (ContinuousLinearMap.snd ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ).hasFDerivAt.fderiv
  have hSS : fderiv ℝ normalS 0 vS = 1 := by
    rw [show normalS =
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
        by rfl, hsnd]
    rfl
  have hZS : fderiv ℝ normalZ 0 vS = 0 := by
    let zCurve : ℝ → ℝ := fun x ↦ normalZ (0, x)
    have hinner : HasDerivAt
        (fun x : ℝ ↦
          ((0, x) : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
        vS 0 := by
      have hin : HasFDerivAt
          (ContinuousLinearMap.inr ℝ
            (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ :
              ℝ → sixNodeSignedEndpointRetainedTangent gamma beta × ℝ)
          (ContinuousLinearMap.inr ℝ
            (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ) 0 :=
        (ContinuousLinearMap.inr ℝ
          (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ).hasFDerivAt
      change HasFDerivAt
        (fun x : ℝ ↦
          ((0, x) : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
        _ 0 at hin
      have hv : (ContinuousLinearMap.inr ℝ
          (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ) 1 = vS :=
        rfl
      simpa only [hv] using hin.hasDerivAt
    have hcurve : HasDerivAt zCurve (fderiv ℝ normalZ 0 vS) 0 := by
      have hout :=
        (hnormalZTop.differentiableAt (by norm_num)).hasFDerivAt
      simpa only [zCurve, Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hout hinner
    have heven : (fun x : ℝ ↦ zCurve (-x)) = zCurve := by
      funext x
      exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
        lam base gamma beta pivot 0 0 x).2
    exact ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hcurve (Filter.Eventually.of_forall (congrFun heven))
  have hSZ : fderiv ℝ normalS 0 vZ = 0 := by
    rw [show normalS =
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
        by rfl, hsnd]
    simp [vZ, vS]
  have hZZ : fderiv ℝ normalZ 0 vZ = 1 := by
    have hbaseDeriv :
        fderiv ℝ normalZ 0 rankTwo.upperZVector = 1 := by
      have hrawDiff :=
        (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta).differentiableAt
      have happ := fderiv_horizontalFace_apply
        (f := sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot)
        (x₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
        (v := rankTwo.upperZVector) hrawDiff
      rw [show (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
        0) : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
          0 by simp] at happ
      simpa only [normalZ] using happ.trans rankTwo.upper_ZZ
    rw [show vZ = rankTwo.upperZVector -
        rankTwo.upperZVector.2 • vS by rfl, map_sub, map_smul,
      hbaseDeriv, hZS]
    simp
  let qOuter :=
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  let pack :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    fun p ↦ ((p.1, 0), p.2)
  have hpack0 : pack 0 = 0 := rfl
  have hpack : Tendsto pack (nhds 0) (nhds 0) := by
    have hc : ContinuousAt pack 0 := by
      dsimp only [pack]
      fun_prop
    simpa only [hpack0] using hc.tendsto
  have houterFace := hpack.eventually houter
  let chart :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ sixNodeSignedEndpointUpperRawColonPack (p, 0)
  have hchart0 : chart 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hchart : Tendsto chart (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hc : ContinuousAt chart 0 := by
      change ContinuousAt
        (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
          (p.1, (0, p.2))) 0
      fun_prop
    simpa only [hchart0] using hc.tendsto
  have hregularFace := hchart.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hlowerFace :=
    eventually_sixNodeSignedEndpointUpperRaw_currentLowerRoot_face_eq_gamma
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder
  have hupperOrder : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      lam gamma < sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot (chart p) := by
    let upper := sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot
    have hupperSmooth : ContDiffAt ℝ ⊤ upper
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
      contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
        hlam hdet henergy hgb hbaseGamma hbaseBeta
    obtain ⟨hcoeff0, hcoeff1⟩ :=
      sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hupper0 : upper (sixNodeSignedEndpointWeightChartOrigin gamma beta) =
        lam beta :=
      sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 horder
    have ht := hupperSmooth.continuousAt.tendsto.comp hchart
    rw [hupper0] at ht
    exact ht.eventually (eventually_gt_nhds horder)
  have hproduct : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      normalZ p = 0 → normalS p ^ 2 * q p = 0 := by
    filter_upwards [houterFace, hregularFace, hlowerFace, hupperOrder] with
        p hpOuter hpRegular hpLower hpOrder
    intro hz
    let w := sixNodeSignedEndpointWeight base gamma beta pivot (chart p)
    let lower := sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (chart p)
    let upper := sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (chart p)
    have hsumW : ∑ i : Fin 6, w i = 1 :=
      sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (chart p)
    have hzero : w gamma = 0 := by
      simpa [w, chart, sixNodeSignedEndpointUpperRawColonPack] using
        sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp (chart p)
    have hrs : lower < upper := by
      rw [show lower = lam gamma by simpa only [lower] using hpLower]
      simpa only [upper] using hpOrder
    have hKmonic :
        (sixNodeExplicitRecoveredQuadratic lam w).IsMonicOfDegree 2 :=
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hpRegular.1 hpRegular.2.1
    have hK : sixNodeExplicitRecoveredQuadratic lam w =
        (Polynomial.X - Polynomial.C upper) *
          (Polynomial.X - Polynomial.C (lam gamma)) := by
      have hroots := monicQuadratic_eq_factored_formula_roots hKmonic hrs
      have hcoeff :
          (fun i : Fin 2 ↦
            (sixNodeExplicitRecoveredQuadratic lam w).coeff (i : ℕ)) =
            sixNodeExplicitRecoveredQuadraticCoefficients lam w := rfl
      rw [hcoeff] at hroots
      have hroots' : sixNodeExplicitRecoveredQuadratic lam w =
          (Polynomial.X - Polynomial.C lower) *
            (Polynomial.X - Polynomial.C upper) := by
        simpa only [lower, upper, w,
          sixNodeSignedEndpointCurrentLowerRoot,
          sixNodeSignedEndpointCurrentUpperRoot,
          sixNodeSignedEndpointCurrentQuadraticCoefficients] using hroots
      rw [show lower = lam gamma by simpa only [lower] using hpLower] at hroots'
      rw [hroots']
      ring
    have hnormal :
        (sixNodeExplicitFactorNormal lam w).eval upper = 0 := by
      simpa [normalZ, w, upper, chart,
        sixNodeSignedEndpointUpperRawPrimaryNormal,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointCurrentUpperMovingNormal] using hz
    have hfixedReturn : threeStepWeightReturn lam w = w :=
      threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
        hlam hpRegular.1 hpRegular.2.1 hpRegular.2.2.1 hpRegular.2.2.2
          hsumW hzero rfl hK hnormal
    have hdelta : sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot (chart p) = 0 := by
      simp only [sixNodeSignedEndpointUpperRootIncrement,
        sixNodeSignedEndpointReturnedUpperRoot,
        sixNodeSignedEndpointCurrentUpperRoot,
        sixNodeSignedEndpointReturnedQuadraticCoefficients,
        sixNodeSignedEndpointCurrentQuadraticCoefficients]
      rw [show threeStepWeightReturn lam
          (sixNodeSignedEndpointWeight base gamma beta pivot (chart p)) =
            sixNodeSignedEndpointWeight base gamma beta pivot (chart p) by
        simpa only [w] using hfixedReturn]
      exact sub_self _
    change sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot (chart p) = normalS p ^ 2 * q p at hpOuter
    rw [← hpOuter, hdelta]
  exact eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
    hnormalS hnormalZ hnormalS0 hnormalZ0 hSS hSZ hZS hZZ hq hproduct

end

end ProofProject
