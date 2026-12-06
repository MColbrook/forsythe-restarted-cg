module

public import ProofProject.SixNodeCompletionCubicFaceJets
public import ProofProject.SixNodeUpperFaceCoefficientSelectedSourceBridge

@[expose] public section


/-!
# Concrete incoming-cubic face jets

This file specializes the collision-safe deleted-face calculation to the
physical lower and upper normal coordinates of the chart.
-/

namespace ProofProject

noncomputable section

open Polynomial
open Filter
open scoped BigOperators

set_option maxHeartbeats 8000000

/-- Pointwise lower-deleted (`p = 0`) jet.  the hypothesis
`PhysicalQ = 0` kills the affine factor normal at the opposite recovered
root, exactly as required by the collision-safe five-node argument. -/
theorem sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_p_eq_zero_physicalQ_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0)
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    (hdet : (finiteMomentGram 3 lam
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)) ≠ 0)
    (hp : x.1.2 = 0)
    (hroot : sixNodeUpperFaceCoefficientCurrentLowerRoot
      lam base gamma beta pivot x = lam gamma)
    (hrootOrder : sixNodeUpperFaceCoefficientCurrentLowerRoot
        lam base gamma beta pivot x <
      sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x)
    (hq : sixNodeUpperFaceCoefficientPhysicalQ
      lam base gamma beta pivot x = 0)
    (j : Fin 3) :
    sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ) x = 0 ∧
      fderiv ℝ (sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ)) x = 0 := by
  let W := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let w := W x
  let rho := sixNodeUpperFaceCoefficientCurrentLowerRoot
    lam base gamma beta pivot x
  let sigma := sixNodeUpperFaceCoefficientCurrentUpperRoot
    lam base gamma beta pivot x
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let U := sixNodeExplicitFactorNormal lam w
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using
        sum_sixNodeSignedEndpointWeight hsum gamma beta pivot
          (x.1.1, (x.1.2, x.2))
  have hzero : w gamma = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (x.1.1, (x.1.2, x.2))
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hp] using hcoord
  have hKmonic : K.IsMonicOfDegree 2 := by
    simpa [K, w, W] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hKfactor : K =
      (X - C rho) * (X - C sigma) := by
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrootOrder
  have hnormal : U.eval sigma = 0 := by
    have hq' : -U.eval sigma / (sigma - rho) = 0 := by
      change -U.eval sigma / (sigma - rho) = 0 at hq
      exact hq
    have hgap : sigma - rho ≠ 0 := sub_ne_zero.mpr hrootOrder.ne'
    have hneg : -U.eval sigma = 0 :=
      (div_eq_zero_iff.mp hq').resolve_right hgap
    exact neg_eq_zero.mp hneg
  have hKswap : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C sigma) * (X - C rho) := by
    rw [show sixNodeExplicitRecoveredQuadratic lam w = K by rfl, hKfactor]
    ring
  have hWDiff : DifferentiableAt ℝ W x := by
    let pack : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
      fun q ↦ (q.1.1, (q.1.2, q.2))
    have hpack : Differentiable ℝ pack := by
      dsimp only [pack]
      fun_prop
    have hout := (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
    exact (hout (pack x)).comp x (hpack x)
  have hWtangent : ∀ v : SixNodeUpperFaceCoefficientConcreteChart gamma beta,
      (fderiv ℝ W x v) gamma = 0 := by
    intro v
    exact
      fderiv_sixNodeUpperFaceCoefficientCurrentWeight_gamma_eq_zero_of_p_eq_zero
        hbaseGamma hgb hgp hp v
  have hjets :=
    cubicCoefficientDrift_comp_zeroJets_of_deleted_root_single_normal_zero
      (E := SixNodeUpperFaceCoefficientConcreteChart gamma beta)
      (W := W) (x := x) (w := w) (alpha := gamma)
      (rho := sigma) (sigma := rho)
      hlam hdet henergy hdetNext henergyNext hmass hzero
        (by simpa [rho] using hroot.symm) hKswap hnormal rfl hWDiff
          hWtangent j
  rcases hjets with ⟨hvalue, hlinear⟩
  constructor
  · simpa [sixNodeUpperFaceCoefficientCubicCoefficientDrift, W, w] using hvalue
  · have heq :
        sixNodeUpperFaceCoefficientCubicCoefficientDrift
            lam base gamma beta pivot (j : ℕ) =
          (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam
                (threeStepWeightReturn lam u)).coeff (j : ℕ) -
              (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) ∘ W := by
        rfl
    rw [heq]
    exact hlinear

/-- Pointwise upper-deleted (`y = 0`) jet.  Here `PhysicalA = 0` kills
the affine factor normal at the opposite (lower) recovered root. -/
theorem sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_y_eq_zero_physicalA_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseBeta : base beta = 0)
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    (hdet : (finiteMomentGram 3 lam
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)) ≠ 0)
    (hy : x.2 = 0)
    (hroot : sixNodeUpperFaceCoefficientCurrentUpperRoot
      lam base gamma beta pivot x = lam beta)
    (hrootOrder : sixNodeUpperFaceCoefficientCurrentLowerRoot
        lam base gamma beta pivot x <
      sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x)
    (ha : sixNodeUpperFaceCoefficientPhysicalA
      lam base gamma beta pivot x = 0)
    (j : Fin 3) :
    sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ) x = 0 ∧
      fderiv ℝ (sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ)) x = 0 := by
  let W := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let w := W x
  let rho := sixNodeUpperFaceCoefficientCurrentLowerRoot
    lam base gamma beta pivot x
  let sigma := sixNodeUpperFaceCoefficientCurrentUpperRoot
    lam base gamma beta pivot x
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let U := sixNodeExplicitFactorNormal lam w
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using
        sum_sixNodeSignedEndpointWeight hsum gamma beta pivot
          (x.1.1, (x.1.2, x.2))
  have hzero : w beta = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (x.1.1, (x.1.2, x.2))
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hy] using hcoord
  have hKmonic : K.IsMonicOfDegree 2 := by
    simpa [K, w, W] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hKfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma) := by
    change K = _
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrootOrder
  have hnormal : U.eval rho = 0 := by
    change -U.eval rho = 0 at ha
    exact neg_eq_zero.mp ha
  have hWDiff : DifferentiableAt ℝ W x := by
    let pack : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
      fun q ↦ (q.1.1, (q.1.2, q.2))
    have hpack : Differentiable ℝ pack := by
      dsimp only [pack]
      fun_prop
    have hout := (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
    exact (hout (pack x)).comp x (hpack x)
  have hWtangent : ∀ v : SixNodeUpperFaceCoefficientConcreteChart gamma beta,
      (fderiv ℝ W x v) beta = 0 := by
    intro v
    exact
      fderiv_sixNodeUpperFaceCoefficientCurrentWeight_beta_eq_zero_of_y_eq_zero
        hbaseBeta hgb hbp hy v
  have hjets :=
    cubicCoefficientDrift_comp_zeroJets_of_deleted_root_single_normal_zero
      (E := SixNodeUpperFaceCoefficientConcreteChart gamma beta)
      (W := W) (x := x) (w := w) (alpha := beta)
      (rho := rho) (sigma := sigma)
      hlam hdet henergy hdetNext henergyNext hmass hzero
        (by simpa [sigma] using hroot.symm) hKfactor hnormal rfl hWDiff
          hWtangent j
  rcases hjets with ⟨hvalue, hlinear⟩
  constructor
  · simpa [sixNodeUpperFaceCoefficientCubicCoefficientDrift, W, w] using hvalue
  · have heq :
        sixNodeUpperFaceCoefficientCubicCoefficientDrift
            lam base gamma beta pivot (j : ℕ) =
          (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam
                (threeStepWeightReturn lam u)).coeff (j : ℕ) -
              (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) ∘ W := by
        rfl
    rw [heq]
    exact hlinear

/-! ## Uniform face germs near the two-face corner -/

/-- The four return denominators stay regular and the two labelled current
roots stay strictly ordered throughout a sufficiently small raw chart. -/
theorem eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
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
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      (finiteMomentGram 3 lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)).det ≠ 0 ∧
      threeStepWeightEnergy lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)) ≠ 0 ∧
      sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot x <
        sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let rho : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot
  let sigma : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun x : Raw ↦ (x.1.1, (x.1.2, x.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuousAt.tendsto
  have hregular := hpackT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hrho : AnalyticAt ℝ rho 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hsigma : AnalyticAt ℝ sigma 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hrootOrder : ∀ᶠ x in nhds 0, rho x < sigma x := by
    have hcont := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma 0 - rho 0 := by
      rw [hsigma0, hrho0]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with x hx
    exact sub_pos.mp hx
  filter_upwards [hregular, hrootOrder] with x hreg hrs
  exact ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2, hrs⟩

/-- The `(p,q)` branch: deleting the lower endpoint and killing the upper
physical normal annihilates the complete incoming-cubic drift jet. -/
theorem eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_pPhysicalQ
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) (j : Fin 3) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      x.1.2 = 0 →
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientCubicCoefficientDrift
          lam base gamma beta pivot (j : ℕ) x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientCubicCoefficientDrift
          lam base gamma beta pivot (j : ℕ)) x = 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let faceProjection : Raw →
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    fun x ↦ (x.1.1, x.2)
  have hfaceProjectionT : Tendsto faceProjection (nhds 0) (nhds 0) := by
    have hc : ContinuousAt faceProjection 0 := by
      dsimp only [faceProjection]
      fun_prop
    have hzero : faceProjection 0 = 0 := by rfl
    simpa only [hzero] using hc.tendsto
  have hfaceRoot := hfaceProjectionT.eventually
    (eventually_sixNodeSignedEndpointUpperRaw_currentLowerRoot_face_eq_gamma
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder)
  have hregularOrder :=
    eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder
  filter_upwards [hfaceRoot, hregularOrder] with x hrootFace hreg
  intro hp hq
  change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack (faceProjection x, 0)) =
    lam gamma at hrootFace
  have hroot : sixNodeUpperFaceCoefficientCurrentLowerRoot
      lam base gamma beta pivot x = lam gamma := by
    simpa [faceProjection, sixNodeUpperFaceCoefficientCurrentLowerRoot,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointUpperRawColonPack, hp] using hrootFace
  exact
    sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_p_eq_zero_physicalQ_eq_zero
      hlam hsum hgb hgp hbaseGamma hreg.1 hreg.2.1 hreg.2.2.1
        hreg.2.2.2.1 hp hroot hreg.2.2.2.2 hq j

/-- The `(a,y)` branch: deleting the upper endpoint and killing the lower
physical normal annihilates the complete incoming-cubic drift jet. -/
theorem eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_physicalAY
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) (j : Fin 3) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x = 0 →
      x.2 = 0 →
      sixNodeUpperFaceCoefficientCubicCoefficientDrift
          lam base gamma beta pivot (j : ℕ) x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientCubicCoefficientDrift
          lam base gamma beta pivot (j : ℕ)) x = 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let faceProjection : Raw →
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    fun x ↦ (x.1.1, x.1.2)
  have hfaceProjectionT : Tendsto faceProjection (nhds 0) (nhds 0) := by
    have hc : ContinuousAt faceProjection 0 := by
      dsimp only [faceProjection]
      fun_prop
    have hzero : faceProjection 0 = 0 := by rfl
    simpa only [hzero] using hc.tendsto
  have hfaceRoot := hfaceProjectionT.eventually
    (eventually_sixNodeSignedEndpointLowerRaw_currentUpperRoot_face_eq_beta
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder)
  have hregularOrder :=
    eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder
  filter_upwards [hfaceRoot, hregularOrder] with x hrootFace hreg
  intro ha hy
  change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack (faceProjection x, 0)) =
    lam beta at hrootFace
  have hroot : sixNodeUpperFaceCoefficientCurrentUpperRoot
      lam base gamma beta pivot x = lam beta := by
    simpa [faceProjection, sixNodeUpperFaceCoefficientCurrentUpperRoot,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hy] using hrootFace
  exact
    sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_y_eq_zero_physicalA_eq_zero
      hlam hsum hgb hbp hbaseBeta hreg.1 hreg.2.1 hreg.2.2.1
        hreg.2.2.2.1 hy hroot hreg.2.2.2.2 ha j

/-- Pointwise joint-face (`p = y = 0`) jet.  Two deleted coordinates make
the complete return the identity to first order on the probability chart;
no factor-normal equation is needed. -/
theorem sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_p_eq_zero_y_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    (hdet : (finiteMomentGram 3 lam
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)) ≠ 0)
    (hp : x.1.2 = 0) (hy : x.2 = 0) (j : Fin 3) :
    sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ) x = 0 ∧
      fderiv ℝ (sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ)) x = 0 := by
  let W := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let w := W x
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using
        sum_sixNodeSignedEndpointWeight hsum gamma beta pivot
          (x.1.1, (x.1.2, x.2))
  have hzeroGamma : w gamma = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (x.1.1, (x.1.2, x.2))
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hp] using hcoord
  have hzeroBeta : w beta = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (x.1.1, (x.1.2, x.2))
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hy] using hcoord
  have hWDiff : DifferentiableAt ℝ W x := by
    let pack : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
      fun q ↦ (q.1.1, (q.1.2, q.2))
    have hpack : Differentiable ℝ pack := by
      dsimp only [pack]
      fun_prop
    have hout := (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
    exact (hout (pack x)).comp x (hpack x)
  have hjets := cubicCoefficientDrift_comp_zeroJets_of_two_deleted_nodes
    (E := SixNodeUpperFaceCoefficientConcreteChart gamma beta)
    (W := W) (x := x) (w := w) (alpha := gamma) (beta := beta)
    hlam hgb hdet henergy hdetNext henergyNext hmass hzeroGamma hzeroBeta
      rfl hWDiff
      (fun v ↦
        fderiv_sixNodeUpperFaceCoefficientCurrentWeight_gamma_eq_zero_of_p_eq_zero
          hbaseGamma hgb hgp hp v)
      (fun v ↦
        fderiv_sixNodeUpperFaceCoefficientCurrentWeight_beta_eq_zero_of_y_eq_zero
          hbaseBeta hgb hbp hy v)
      (fun v ↦
        sum_fderiv_sixNodeUpperFaceCoefficientCurrentWeight_eq_zero
          hsum x v) j
  rcases hjets with ⟨hvalue, hlinear⟩
  constructor
  · simpa [sixNodeUpperFaceCoefficientCubicCoefficientDrift, W, w] using hvalue
  · have heq :
        sixNodeUpperFaceCoefficientCubicCoefficientDrift
            lam base gamma beta pivot (j : ℕ) =
          (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam
                (threeStepWeightReturn lam u)).coeff (j : ℕ) -
              (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) ∘ W := by
        rfl
    rw [heq]
    exact hlinear

/-- Uniform joint-face (`p,y`) zero jet near the two-face corner. -/
theorem eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_pY
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) (j : Fin 3) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      x.1.2 = 0 → x.2 = 0 →
      sixNodeUpperFaceCoefficientCubicCoefficientDrift
          lam base gamma beta pivot (j : ℕ) x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientCubicCoefficientDrift
          lam base gamma beta pivot (j : ℕ)) x = 0 := by
  have hregularOrder :=
    eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder
  filter_upwards [hregularOrder] with x hreg
  intro hp hy
  exact
    sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_p_eq_zero_y_eq_zero
      hlam hsum hgb hgp hbp hbaseGamma hbaseBeta hreg.1 hreg.2.1
        hreg.2.2.1 hreg.2.2.2.1 hp hy j

/-! ## Fixed-union square in any physical-normal chart -/

/-- The four concrete exact-return face jets discharge every analytic
division premise once an local chart exposes the physical coordinates
`(q,p,a,y)`. This is coefficientwise in the incoming monic cubic, so it can
be bundled into the `Fin 3` coefficient vector after choosing the concrete
rank-two (or normal-crossing) chart appropriate to the collision stratum. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientCubicCoefficientDrift_fixedUnion_of_chart
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    {phi : ((((P × ℝ) × ℝ) × ℝ) × ℝ) →
      SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    {psi : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      ((((P × ℝ) × ℝ) × ℝ) × ℝ)}
    (hphi : AnalyticAt ℝ phi 0) (hphi_zero : phi 0 = 0)
    (hpsi : AnalyticAt ℝ psi 0) (hpsi_base : psi 0 = 0)
    (hright : ∀ᶠ x in nhds 0, phi (psi x) = x)
    (hpcoord : ∀ᶠ x in nhds 0, (phi x).1.2 = x.1.1.2)
    (hycoord : ∀ᶠ x in nhds 0, (phi x).2 = x.2)
    (hacoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot (phi x) =
        x.1.2)
    (hqcoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot (phi x) =
        x.1.1.1.2)
    (j : Fin 3) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ))
      (sixNodeUpperFaceCoefficientFixedLowerGenerator
        lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator
        lam base gamma beta pivot) 0 := by
  let X := ((((P × ℝ) × ℝ) × ℝ) × ℝ)
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let f : Raw → ℝ := sixNodeUpperFaceCoefficientCubicCoefficientDrift
    lam base gamma beta pivot (j : ℕ)
  have hf : AnalyticAt ℝ f 0 :=
    analyticAt_sixNodeUpperFaceCoefficientCubicCoefficientDrift
      (gamma := gamma) (beta := beta) (pivot := pivot) (j : ℕ)
        hlam hdet henergy hdetNext henergyNext hfixed
  have hphiT : Tendsto phi (nhds (0 : X)) (nhds (0 : Raw)) := by
    simpa only [hphi_zero] using hphi.continuousAt.tendsto
  have hphiDiff : ∀ᶠ x in nhds (0 : X), DifferentiableAt ℝ phi x :=
    hphi.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hfDiff : ∀ᶠ x in nhds (0 : Raw), DifferentiableAt ℝ f x :=
    hf.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hAQ :=
    eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_physicalAQ
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder j
  have hPQ :=
    eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_pPhysicalQ
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb hgp
        hbaseGamma hbaseBeta horder j
  have hPY :=
    eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_pY
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb hgp
        hbp hbaseGamma hbaseBeta horder j
  have hAY :=
    eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_physicalAY
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb hbp
        hbaseGamma hbaseBeta horder j
  let insertAQ : (P × ℝ) × ℝ → X := fun yp ↦
    ((((yp.1.1, 0), yp.2), 0), yp.1.2)
  let insertPQ : (P × ℝ) × ℝ → X := fun ya ↦
    ((((ya.1.1, 0), 0), ya.2), ya.1.2)
  let insertPY : (P × ℝ) × ℝ → X := fun qa ↦
    (((qa.1, 0), qa.2), 0)
  let insertAY : (P × ℝ) × ℝ → X := fun qp ↦
    (((qp.1, qp.2), 0), 0)
  have insertT (insert : (P × ℝ) × ℝ → X)
      (hinsert : ContinuousAt insert 0) (hzero : insert 0 = 0) :
      Tendsto insert (nhds 0) (nhds (0 : X)) := by
    simpa only [hzero] using hinsert.tendsto
  have hinsertAQ : Tendsto insertAQ (nhds 0) (nhds (0 : X)) := by
    apply insertT
    · dsimp only [insertAQ]
      fun_prop
    · rfl
  have hinsertPQ : Tendsto insertPQ (nhds 0) (nhds (0 : X)) := by
    apply insertT
    · dsimp only [insertPQ]
      fun_prop
    · rfl
  have hinsertPY : Tendsto insertPY (nhds 0) (nhds (0 : X)) := by
    apply insertT
    · dsimp only [insertPY]
      fun_prop
    · rfl
  have hinsertAY : Tendsto insertAY (nhds 0) (nhds (0 : X)) := by
    apply insertT
    · dsimp only [insertAY]
      fun_prop
    · rfl
  have pullJet
      (insert : (P × ℝ) × ℝ → X)
      (hinsert : Tendsto insert (nhds 0) (nhds (0 : X)))
      (hjet : ∀ᶠ u in nhds 0,
        f (phi (insert u)) = 0 ∧ fderiv ℝ f (phi (insert u)) = 0) :
      ∀ᶠ u in nhds 0,
        f (phi (insert u)) = 0 ∧
          fderiv ℝ (f ∘ phi) (insert u) = 0 := by
    have hphiDiffPull := hinsert.eventually hphiDiff
    have hfDiffPull := (hphiT.comp hinsert).eventually hfDiff
    filter_upwards [hjet, hphiDiffPull, hfDiffPull] with u hu hpd hfd
    refine ⟨hu.1, ?_⟩
    rw [fderiv_comp (insert u) hfd hpd, hu.2]
    exact ContinuousLinearMap.zero_comp _
  have hAQPull : ∀ᶠ u : (P × ℝ) × ℝ in nhds 0,
      f (phi (insertAQ u)) = 0 ∧
        fderiv ℝ (f ∘ phi) (insertAQ u) = 0 := by
    apply pullJet insertAQ hinsertAQ
    have hraw := (hphiT.comp hinsertAQ).eventually hAQ
    have ha := hinsertAQ.eventually hacoord
    have hq := hinsertAQ.eventually hqcoord
    filter_upwards [hraw, ha, hq] with u hu hau hqu
    apply hu
    · simpa only [Function.comp_apply, insertAQ] using hau
    · simpa only [Function.comp_apply, insertAQ] using hqu
  have hPQPull : ∀ᶠ u : (P × ℝ) × ℝ in nhds 0,
      f (phi (insertPQ u)) = 0 ∧
        fderiv ℝ (f ∘ phi) (insertPQ u) = 0 := by
    apply pullJet insertPQ hinsertPQ
    have hraw := (hphiT.comp hinsertPQ).eventually hPQ
    have hp := hinsertPQ.eventually hpcoord
    have hq := hinsertPQ.eventually hqcoord
    filter_upwards [hraw, hp, hq] with u hu hpu hqu
    apply hu
    · simpa only [Function.comp_apply, insertPQ] using hpu
    · simpa only [Function.comp_apply, insertPQ] using hqu
  have hPYPull : ∀ᶠ u : (P × ℝ) × ℝ in nhds 0,
      f (phi (insertPY u)) = 0 ∧
        fderiv ℝ (f ∘ phi) (insertPY u) = 0 := by
    apply pullJet insertPY hinsertPY
    have hraw := (hphiT.comp hinsertPY).eventually hPY
    have hp := hinsertPY.eventually hpcoord
    have hy := hinsertPY.eventually hycoord
    filter_upwards [hraw, hp, hy] with u hu hpu hyu
    apply hu
    · simpa only [Function.comp_apply, insertPY] using hpu
    · simpa only [Function.comp_apply, insertPY] using hyu
  have hAYPull : ∀ᶠ u : (P × ℝ) × ℝ in nhds 0,
      f (phi (insertAY u)) = 0 ∧
        fderiv ℝ (f ∘ phi) (insertAY u) = 0 := by
    apply pullJet insertAY hinsertAY
    have hraw := (hphiT.comp hinsertAY).eventually hAY
    have ha := hinsertAY.eventually hacoord
    have hy := hinsertAY.eventually hycoord
    filter_upwards [hraw, ha, hy] with u hu hau hyu
    apply hu
    · simpa only [Function.comp_apply, insertAY] using hau
    · simpa only [Function.comp_apply, insertAY] using hyu
  let rawPoint := sixNodeUpperFaceCoefficientUpperRawPoint
    (gamma := gamma) (beta := beta)
  let primary := fun x : Raw ↦
    sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot (rawPoint x)
  let opposite := fun x : Raw ↦
    sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot (rawPoint x)
  let gap := fun x : Raw ↦
    sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint x)
  have hopposite : AnalyticAt ℝ opposite 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    exact houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hphysicalA : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot) 0 := by
    have heq : sixNodeUpperFaceCoefficientPhysicalA
        lam base gamma beta pivot = fun x ↦ -opposite x := by
      funext x
      simp [opposite, rawPoint, sixNodeUpperFaceCoefficientPhysicalA,
        sixNodeSignedEndpointUpperRawOppositeNormal,
        sixNodeSignedEndpointLowerRawPrimaryNormal,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]
    rw [heq]
    exact hopposite.neg
  have hprimary : AnalyticAt ℝ primary 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    exact houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hgap : AnalyticAt ℝ gap 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawCurrentGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawCurrentGap
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    exact houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hgap0 : gap 0 ≠ 0 := by
    have hne : lam beta - lam gamma ≠ 0 := sub_ne_zero.mpr horder.ne'
    change sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint 0) ≠ 0
    rw [show rawPoint 0 = 0 by rfl]
    rw [sixNodeSignedEndpointUpperRawCurrentGap_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder]
    exact hne
  have hphysicalQ : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot) 0 := by
    have heq : sixNodeUpperFaceCoefficientPhysicalQ
        lam base gamma beta pivot = fun x ↦ -primary x / gap x := by
      funext x
      simp [primary, gap, rawPoint, sixNodeUpperFaceCoefficientPhysicalQ,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeSignedEndpointUpperRawCurrentGap,
        sixNodeSignedEndpointUpperRawCurrentRoot,
        sixNodeUpperFaceCoefficientCurrentUpperRoot,
        sixNodeUpperFaceCoefficientCurrentLowerRoot,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]
    rw [heq]
    exact hprimary.neg.div hgap hgap0
  apply analyticPairSquareMembershipAt_of_independentFourProduct_chart_zeroJets
    hphi hphi_zero hpsi hpsi_base hright hf
  · exact (analyticAt_snd.comp analyticAt_fst).mul hphysicalA
  · exact analyticAt_snd.mul hphysicalQ
  · filter_upwards [hpcoord, hacoord] with x hp ha
    simp [sixNodeUpperFaceCoefficientFixedLowerGenerator, hp, ha]
  · filter_upwards [hycoord, hqcoord] with x hy hq
    simp [sixNodeUpperFaceCoefficientFixedUpperGenerator, hy, hq]
  · exact hAQPull.mono fun _ h ↦ h.1
  · exact hAQPull.mono fun _ h ↦ h.2
  · exact hPQPull.mono fun _ h ↦ h.1
  · exact hPQPull.mono fun _ h ↦ h.2
  · exact hPYPull.mono fun _ h ↦ h.1
  · exact hPYPull.mono fun _ h ↦ h.2
  · exact hAYPull.mono fun _ h ↦ h.1
  · exact hAYPull.mono fun _ h ↦ h.2

end

end ProofProject
