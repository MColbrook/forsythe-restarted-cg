module

public import ProofProject.AnalyticEvenLastFaceZeroJet
public import ProofProject.FiveNodeCurrentNormalNormalizedZeroJet
public import ProofProject.SixNodeUpperFaceCoefficientRawSourceJointFaceJet
public import ProofProject.SixNodeFiveNodeSameFaceTransverseIncidence
public import ProofProject.SixNodeSignedEndpointReconstructedReturn

@[expose] public section


/-!
# The two one-deleted face jets for the upper exceptional face

On either punctured one-deleted face, the concrete normalized six-node
source is the return increment of a collision-safe five-node transverse
coordinate.  The missing signed-amplitude derivative then vanishes by
evenness.  The doubly deleted corner is supplied by the joint-face result.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

/-! ## Five-node composition helpers -/

/-- Pull the collision-safe five-node transverse return increment through
an arbitrary differentiable weight chart.  The intrinsic five-node theorem
kills the complete ambient derivative, so no rank hypothesis on the chart
is needed. -/
theorem
    fiveNodeContinuedTransverseQ_returnIncrement_comp_zeroJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) {W : E → Fin 5 → ℝ} {x : E}
    (hW : DifferentiableAt ℝ W x)
    (hw : ∀ i, 0 < W x i)
    (hsum : ∑ i : Fin 5, W x i = 1)
    (heval : ∀ i, threeStepWeightEval mu (W x) (mu i) ≠ 0)
    (hnormal : fiveNodeContinuedFactorNormalAtCurrentPivot
      mu alpha (W x) = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu (W x)) :
    let q := fiveNodeContinuedTransverseQ mu alpha
    let source : E → ℝ := fun y ↦
      q (threeStepWeightReturn mu (W y)) - q (W y)
    source x = 0 ∧ fderiv ℝ source x = 0 := by
  dsimp only
  let w := W x
  let v := threeStepWeightMap mu w
  let R : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightReturn mu
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let outer : (Fin 5 → ℝ) → ℝ := fun z ↦ q (R z) - q z
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hHv : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, w] using
      fiveNode_threeStepWeightReturn_eq_self_of_currentFactorNormal_eq_zero
        hmu alpha hw hsum heval hnormal
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hHv.ne')
      |>.differentiableAt (by simp [R])
  have hqdiff : DifferentiableAt ℝ q w :=
    (contDiffAt_fiveNodeContinuedTransverseQ
      hmu hdet hH.ne' hdetv hgap).differentiableAt (by simp [q])
  have hqRdiff : DifferentiableAt ℝ (q ∘ R) w := by
    have hout : DifferentiableAt ℝ q (R w) := by
      rw [hreturn]
      exact hqdiff
    exact hout.comp w hRdiff
  have houterDiff : DifferentiableAt ℝ outer w := by
    change DifferentiableAt ℝ ((q ∘ R) - q) w
    exact hqRdiff.sub hqdiff
  have houterValue : outer w = 0 := by
    simp [outer, hreturn]
  have houterDeriv : fderiv ℝ outer w = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    exact
      fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_currentNormal_eq_zero
        hmu alpha hw hsum heval hnormal hgap
  have hcomp : fderiv ℝ (outer ∘ W) x =
      (fderiv ℝ outer w).comp (fderiv ℝ W x) := by
    simpa [w] using fderiv_comp x houterDiff hW
  constructor
  · simpa [outer, w, R, q] using houterValue
  · change fderiv ℝ (outer ∘ W) x = 0
    rw [hcomp, houterDeriv]
    exact ContinuousLinearMap.zero_comp _

/-- Reflected composition helper for the current-pivot normal divided by
its oriented missing-node gap. -/
private theorem
    fiveNodeCurrentPivotNormalizedNormal_returnIncrement_comp_zeroJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) {W : E → Fin 5 → ℝ} {x : E}
    (hW : DifferentiableAt ℝ W x)
    (hw : ∀ i, 0 < W x i)
    (hsum : ∑ i : Fin 5, W x i = 1)
    (heval : ∀ i, threeStepWeightEval mu (W x) (mu i) ≠ 0)
    (hnormal : fiveNodeContinuedFactorNormalAtCurrentPivot
      mu alpha (W x) = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu (W x)) :
    let q := fiveNodeCurrentPivotNormalizedNormal mu alpha
    let source : E → ℝ := fun y ↦
      q (threeStepWeightReturn mu (W y)) - q (W y)
    source x = 0 ∧ fderiv ℝ source x = 0 := by
  dsimp only
  let w := W x
  let v := threeStepWeightMap mu w
  let R : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightReturn mu
  let q : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCurrentPivotNormalizedNormal mu alpha
  let outer : (Fin 5 → ℝ) → ℝ := fun z ↦ q (R z) - q z
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hHv : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, w] using
      fiveNode_threeStepWeightReturn_eq_self_of_currentFactorNormal_eq_zero
        hmu alpha hw hsum heval hnormal
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hHv.ne')
      |>.differentiableAt (by simp [R])
  have hqdiff : DifferentiableAt ℝ q w :=
    (contDiffAt_fiveNodeCurrentPivotNormalizedNormal_of_regular
      hmu alpha hdet hH.ne' hdetv hgap).differentiableAt (by simp [q])
  have hqRdiff : DifferentiableAt ℝ (q ∘ R) w := by
    have hout : DifferentiableAt ℝ q (R w) := by
      rw [hreturn]
      exact hqdiff
    exact hout.comp w hRdiff
  have houterDiff : DifferentiableAt ℝ outer w := by
    change DifferentiableAt ℝ ((q ∘ R) - q) w
    exact hqRdiff.sub hqdiff
  have hzeroJet :=
    fiveNodeCurrentPivotNormalizedNormal_returnIncrement_zeroJet
      hmu alpha hw hsum heval hnormal hgap
  have houterValue : outer w = 0 := by
    simpa [outer, R, q, w] using hzeroJet.1
  have houterDeriv : fderiv ℝ outer w = 0 := by
    simpa [outer, R, q, w] using hzeroJet.2
  have hcomp : fderiv ℝ (outer ∘ W) x =
      (fderiv ℝ outer w).comp (fderiv ℝ W x) := by
    simpa [w] using fderiv_comp x houterDiff hW
  constructor
  · simpa [outer, w, R, q] using houterValue
  · change fderiv ℝ (outer ∘ W) x = 0
    rw [hcomp, houterDeriv]
    exact ContinuousLinearMap.zero_comp _

/-! ## Uniform data used on both deleted faces -/

/-- The returned labelled roots retain their strict order near
the two-face base point. -/
private theorem eventually_sixNodeUpperFaceCoefficient_returned_root_order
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
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack
              (sixNodeUpperFaceCoefficientLowerRawPoint x)) <
        sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack
              (sixNodeUpperFaceCoefficientLowerRawPoint x)) := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let rho : Raw → ℝ := fun x ↦
    sixNodeSignedEndpointReturnedLowerRoot
      lam base gamma beta pivot (pack x)
  let sigma : Raw → ℝ := fun x ↦
    sixNodeSignedEndpointReturnedUpperRoot
      lam base gamma beta pivot (pack x)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun x : Raw ↦ (x.1.1, (x.1.2, x.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hrho : ContinuousAt rho 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointReturnedLowerRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact (hout'.comp 0 hpack.contDiffAt).continuousAt
  have hsigma : ContinuousAt sigma 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointReturnedUpperRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact (hout'.comp 0 hpack.contDiffAt).continuousAt
  have hcoeff :=
    sixNodeSignedEndpointReturnedQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointReturnedLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeLowerRootOfCoefficients_eq hcoeff.1 hcoeff.2 horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointReturnedUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeUpperRootOfCoefficients_eq hcoeff.1 hcoeff.2 horder
  have hcont := hsigma.sub hrho
  have hpos : 0 < sigma 0 - rho 0 := by
    rw [hsigma0, hrho0]
    exact sub_pos.mpr horder
  filter_upwards [hcont (eventually_gt_nhds hpos)] with x hx
  change rho x < sigma x
  exact sub_pos.mp hx

/-- The current, intermediate, and returned cubics remain nonzero at all
six spectral nodes near the fixed two-face base. -/
private theorem eventually_sixNodeUpperFaceCoefficient_three_phase_evals_ne_zero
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
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      (∀ i, threeStepWeightEval lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)
            (lam i) ≠ 0) ∧
      (∀ i, threeStepWeightEval lam
          (threeStepWeightMap lam
            (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))
            (lam i) ≠ 0) ∧
      (∀ i, threeStepWeightEval lam
          (threeStepWeightReturn lam
            (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))
            (lam i) ≠ 0) := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let M : Raw → Fin 6 → ℝ := fun x ↦ threeStepWeightMap lam (W x)
  let R : Raw → Fin 6 → ℝ := fun x ↦ threeStepWeightReturn lam (W x)
  have hpack : ContDiffAt ℝ ⊤ pack 0 := by
    change ContDiffAt ℝ ⊤ (fun x : Raw ↦ (x.1.1, (x.1.2, x.2))) 0
    fun_prop
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    exact (contDiff_sixNodeSignedEndpointWeight base gamma beta pivot).contDiffAt
      |>.comp 0 hpack
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hM : ContDiffAt ℝ ⊤ M 0 := by
    have hout : ContDiffAt ℝ ⊤
        (fun w ↦ threeStepWeightMap lam w) (W 0) := by
      rw [hW0]
      exact contDiffAt_threeStepWeightMap lam hdet henergy
    exact hout.comp 0 hW
  have hM0 : M 0 = threeStepWeightMap lam base := by
    simp only [M, hW0]
  have hR : ContDiffAt ℝ ⊤ R 0 := by
    have hout : ContDiffAt ℝ ⊤
        (fun w ↦ threeStepWeightReturn lam w) (W 0) := by
      rw [hW0]
      exact contDiffAt_threeStepWeightReturn
        lam hdet henergy hdetNext henergyNext
    exact hout.comp 0 hW
  have hreturnBase : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hR0 : R 0 = base := by
    simp only [R, hW0, hreturnBase]
  have hcurrent : ∀ᶠ x in nhds (0 : Raw),
      ∀ i, threeStepWeightEval lam (W x) (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    have hne : threeStepWeightEval lam base (lam i) ≠ 0 := by
      intro hz
      rw [sixNodeCanonicalCubic_eval, sixNodeCanonicalCubic_eval, hz,
        zero_mul] at hprod
      exact henergy hprod.symm
    have ht : Tendsto (fun x : Raw ↦
        threeStepWeightEval lam (W x) (lam i)) (nhds 0)
        (nhds (threeStepWeightEval lam base (lam i))) := by
      have hc := (contDiffAt_threeStepWeightEval lam hdet (lam i)).continuousAt
      have hWt : Tendsto W (nhds 0) (nhds base) := by
        simpa only [hW0] using hW.continuousAt.tendsto
      simpa only [Function.comp_def] using hc.tendsto.comp hWt
    exact ht.eventually (eventually_ne_nhds hne)
  have hmiddle : ∀ᶠ x in nhds (0 : Raw),
      ∀ i, threeStepWeightEval lam (M x) (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    have hne : threeStepWeightEval lam
        (threeStepWeightMap lam base) (lam i) ≠ 0 := by
      intro hz
      rw [sixNodeCanonicalCubic_eval, sixNodeCanonicalCubic_eval, hz,
        mul_zero] at hprod
      exact henergy hprod.symm
    have ht : Tendsto (fun x : Raw ↦
        threeStepWeightEval lam (M x) (lam i)) (nhds 0)
        (nhds (threeStepWeightEval lam
          (threeStepWeightMap lam base) (lam i))) := by
      have hc :=
        (contDiffAt_threeStepWeightEval lam hdetNext (lam i)).continuousAt
      have hMt : Tendsto M (nhds 0)
          (nhds (threeStepWeightMap lam base)) := by
        simpa only [hM0] using hM.continuousAt.tendsto
      simpa only [Function.comp_def] using hc.tendsto.comp hMt
    exact ht.eventually (eventually_ne_nhds hne)
  have hreturned : ∀ᶠ x in nhds (0 : Raw),
      ∀ i, threeStepWeightEval lam (R x) (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    have hne : threeStepWeightEval lam base (lam i) ≠ 0 := by
      intro hz
      rw [sixNodeCanonicalCubic_eval, sixNodeCanonicalCubic_eval, hz,
        zero_mul] at hprod
      exact henergy hprod.symm
    have ht : Tendsto (fun x : Raw ↦
        threeStepWeightEval lam (R x) (lam i)) (nhds 0)
        (nhds (threeStepWeightEval lam base (lam i))) := by
      have hc := (contDiffAt_threeStepWeightEval lam hdet (lam i)).continuousAt
      have hRt : Tendsto R (nhds 0) (nhds base) := by
        simpa only [hR0] using hR.continuousAt.tendsto
      simpa only [Function.comp_def] using hc.tendsto.comp hRt
    exact ht.eventually (eventually_ne_nhds hne)
  filter_upwards [hcurrent, hmiddle, hreturned] with x hc hm hr
  exact ⟨hc, hm, hr⟩

/-- The four coordinates retained at the two-face corner stay positive in
the raw chart. -/
private theorem eventually_sixNodeUpperFaceCoefficient_retained_positive
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      ∀ i, i ≠ gamma → i ≠ beta →
        0 < sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x i := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  have hpack : ContDiffAt ℝ ⊤ pack 0 := by
    change ContDiffAt ℝ ⊤ (fun x : Raw ↦ (x.1.1, (x.1.2, x.2))) 0
    fun_prop
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    exact (contDiff_sixNodeSignedEndpointWeight base gamma beta pivot).contDiffAt
      |>.comp 0 hpack
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  rw [Filter.eventually_all]
  intro i
  by_cases hig : i = gamma
  · filter_upwards [] with x
    intro hne
    exact (hne hig).elim
  by_cases hib : i = beta
  · filter_upwards [] with x
    intro _ hne
    exact (hne hib).elim
  have ht : Tendsto (fun x : Raw ↦ W x i) (nhds 0) (nhds (base i)) := by
    have hc := (continuousAt_apply i (W 0)).tendsto.comp hW.continuousAt.tendsto
    simpa only [Function.comp_def, hW0] using hc
  have hpos := ht.eventually (eventually_gt_nhds (hbaseRetained i hig hib))
  filter_upwards [hpos] with x hx
  intro _ _
  change 0 < W x i
  exact hx

/-- If the upper labelled root is the deleted node, the lower labelled
root is the five-node recovery pivot.  This coefficient argument avoids
choosing an ordering before the identification is known. -/
private theorem sixNodeLowerRoot_eq_faceRecoveryPivot_of_upperRoot_eq_deleted
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hupper : sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = lam alpha) :
    sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
      fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  let theta := fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
    (sixNodeFaceRestriction alpha w)
  have hK := sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
    hlam hzero hw
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hK
  change (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 = _ at hcoeff
  have hcoeff' :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
        -(theta + lam alpha) := by
    simpa [theta] using hcoeff
  have hsum := sixNodeLowerRoot_add_upperRoot
    (sixNodeExplicitRecoveredQuadraticCoefficients lam w)
  rw [hupper, hcoeff'] at hsum
  change sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = theta
  linarith

/-- Reflected coefficient identification when the lower labelled root is
the deleted node. -/
private theorem sixNodeUpperRoot_eq_faceRecoveryPivot_of_lowerRoot_eq_deleted
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hlower : sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = lam alpha) :
    sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
      fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  let theta := fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
    (sixNodeFaceRestriction alpha w)
  have hK := sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
    hlam hzero hw
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hK
  change (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 = _ at hcoeff
  have hcoeff' :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
        -(theta + lam alpha) := by
    simpa [theta] using hcoeff
  have hsum := sixNodeLowerRoot_add_upperRoot
    (sixNodeExplicitRecoveredQuadraticCoefficients lam w)
  rw [hlower, hcoeff'] at hsum
  change sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = theta
  linarith

/-- On a positive deleted face, the six-node affine normal at the retained
five-node pivot is exactly the collision-safe current-pivot normal. -/
theorem sixNodeExplicitFactorNormal_face_eval_pivot_eq_continuedCurrent
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hthetaAlpha : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) ≠ lam alpha) :
    (sixNodeExplicitFactorNormal lam w).eval
        (fiveNodePivot (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)) =
      fiveNodeContinuedFactorNormalAtCurrentPivot
        (sixNodeFaceSpectrum alpha lam) (lam alpha)
        (sixNodeFaceRestriction alpha w) := by
  rw [sixNodeExplicitFactorNormal_face_eval_pivot_eq
    hlam hzero hw heval hthetaAlpha]
  rw [fiveNodeContinuedFactorNormalAtCurrentPivot_eq_pivotDisplacement
    (sixNodeFaceSpectrum_injective hlam alpha) (lam alpha) hw heval]

/-- On the positive part of the upper-deleted face, the normalized
six-node upper source is exactly the return increment of the collision-safe
five-node transverse coordinate. -/
theorem sixNodeUpperFaceCoefficientRawSourceDifference_upperFace_eq_fiveNodeIncrement
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseBeta : base beta = 0)
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    (hy : x.2 = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction beta
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) i)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum beta lam)
        (sixNodeFaceRestriction beta
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))
        (sixNodeFaceSpectrum beta lam i) ≠ 0)
    (hevalMap : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum beta lam)
        (threeStepWeightMap (sixNodeFaceSpectrum beta lam)
          (sixNodeFaceRestriction beta
            (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)))
        (sixNodeFaceSpectrum beta lam i) ≠ 0)
    (hcurrentOrder : fiveNodePivot (sixNodeFaceSpectrum beta lam)
      (sixNodeFaceRestriction beta
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)) <
        lam beta)
    (hreturnedOrder : fiveNodePivot (sixNodeFaceSpectrum beta lam)
      (threeStepWeightReturn (sixNodeFaceSpectrum beta lam)
        (sixNodeFaceRestriction beta
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))) <
        lam beta)
    (hcurrentUpper : sixNodeUpperFaceCoefficientCurrentUpperRoot
      lam base gamma beta pivot x = lam beta)
    (hreturnedUpper : sixNodeSignedEndpointReturnedUpperRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint x)) = lam beta)
    (hdetAfterReturn : (finiteMomentGram 3 lam
      (threeStepWeightMap lam
        (threeStepWeightReturn lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)))).det ≠ 0)
    (henergyAfterReturn : threeStepWeightEnergy lam
      (threeStepWeightMap lam
        (threeStepWeightReturn lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))) ≠ 0) :
    let w := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x
    let mu := sixNodeFaceSpectrum beta lam
    let wf := sixNodeFaceRestriction beta w
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
      fiveNodeContinuedTransverseQ mu (lam beta)
          (threeStepWeightReturn mu wf) -
        fiveNodeContinuedTransverseQ mu (lam beta) wf := by
  dsimp only
  let w := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x
  let mu := sixNodeFaceSpectrum beta lam
  let wf := sixNodeFaceRestriction beta w
  let wr := threeStepWeightReturn mu wf
  have hzero : w beta = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (x.1.1, (x.1.2, x.2))
    simpa [w, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hy] using hcoord
  have hzeroReturn : threeStepWeightReturn lam w beta = 0 :=
    threeStepWeightReturn_sixNode_deleted hzero
  have hfaceReturn : sixNodeFaceRestriction beta
      (threeStepWeightReturn lam w) = wr := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam beta
  have hH : 0 < threeStepWeightEnergy mu wf :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  let v := threeStepWeightMap mu wf
  have hv : ∀ i, 0 < v i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hHv : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hwr : ∀ i, 0 < wr i := fun i ↦ by
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hHv
  have hcurrentLower : sixNodeUpperFaceCoefficientCurrentLowerRoot
      lam base gamma beta pivot x = fiveNodePivot mu wf := by
    change sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = _
    exact sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_face_pivot
      hlam hzero hw hcurrentOrder
  have hreturnedLower : sixNodeSignedEndpointReturnedLowerRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint x)) =
        fiveNodePivot mu wr := by
    have hraw :=
      sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_face_pivot
        hlam hzeroReturn (by
          intro i
          rw [hfaceReturn]
          exact hwr i) (by
          rw [hfaceReturn]
          exact hreturnedOrder)
    change sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam w)) = _
    rw [hfaceReturn] at hraw
    exact hraw
  have hcurrentNormal :
      sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot
          (sixNodeUpperFaceCoefficientUpperRawPoint x) =
        fiveNodeContinuedFactorNormalAtMissingRoot mu (lam beta) wf := by
    change (sixNodeExplicitFactorNormal lam w).eval
        (sixNodeUpperFaceCoefficientCurrentUpperRoot
          lam base gamma beta pivot x) = _
    rw [hcurrentUpper]
    exact sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued
      hlam hzero hw
  have hdetReturn : (finiteMomentGram 3 lam
      (threeStepWeightReturn lam w)).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroReturn,
      hfaceReturn]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwr
  have henergyReturn : threeStepWeightEnergy lam
      (threeStepWeightReturn lam w) ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroReturn,
      hfaceReturn]
    exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwr).ne'
  have hdegreeReturn : (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam w)).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hdetReturn henergyReturn
        hdetAfterReturn henergyAfterReturn
  have hreturnedNormal :
      sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot
          (sixNodeUpperFaceCoefficientUpperRawPoint x) =
        fiveNodeContinuedFactorNormalAtMissingRoot mu (lam beta) wr := by
    unfold sixNodeSignedEndpointUpperRawReturnedNormal
      sixNodeSignedEndpointReturnedUpperMovingNormal
      sixNodeActualWeightMovingUpperRootNormalReturn
    dsimp only
    rw [show sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack
          (sixNodeUpperFaceCoefficientUpperRawPoint x)) = w by
      simp [w, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]]
    simp only [sixNodeExplicitFactorCoordinates]
    rw [show sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) = lam beta by
      simpa [sixNodeSignedEndpointReturnedUpperRoot,
        sixNodeSignedEndpointReturnedQuadraticCoefficients,
        w, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack] using hreturnedUpper]
    rw [sixNodeAffineCoefficientEval_apply]
    change (sixNodeExplicitFactorNormal lam
          (threeStepWeightReturn lam w)).coeff 1 * lam beta +
        (sixNodeExplicitFactorNormal lam
          (threeStepWeightReturn lam w)).coeff 0 = _
    rw [← affinePolynomial_eval_eq_coefficients hdegreeReturn (lam beta)]
    have hinc := sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued
      hlam hzeroReturn (by
        intro i
        rw [hfaceReturn]
        exact hwr i)
    rw [hfaceReturn] at hinc
    exact hinc
  have hgapCurrent : 0 < lam beta - fiveNodeCurrentRecoveryPivot mu wf := by
    rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw]
    exact sub_pos.mpr hcurrentOrder
  have hgapReturn : 0 < lam beta - fiveNodeCurrentRecoveryPivot mu wr := by
    rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwr]
    exact sub_pos.mpr hreturnedOrder
  unfold sixNodeUpperFaceCoefficientRawSourceDifference
    sixNodeUpperFaceCoefficientReturnedPhysicalQ sixNodeUpperFaceCoefficientPhysicalQ
  rw [hreturnedUpper, hreturnedLower, hcurrentUpper, hcurrentLower,
    hreturnedNormal, hcurrentNormal]
  unfold fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
  rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwr,
    fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw,
    Real.sign_of_pos (sub_pos.mpr hreturnedOrder),
    Real.sign_of_pos (sub_pos.mpr hcurrentOrder)]
  simp only [one_mul]
  rfl

/-- Near a two-face fixed state, the entire positive upper-deleted face
uses the same five-node current normal and transverse return increment.
This germ is also used to identify the endpoint coefficient by a limit
through positive fixed pairs. -/
theorem eventually_sixNodeUpperFaceCoefficient_upperFace_physicalIdentities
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∀ᶠ u in nhds (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      let x : SixNodeUpperFaceCoefficientConcreteChart gamma beta := (u, 0)
      let mu := sixNodeFaceSpectrum beta lam
      let wf := sixNodeFaceRestriction beta
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)
      (∀ i : Fin 5, 0 < wf i) →
        sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
            fiveNodeContinuedTransverseQ mu (lam beta)
                (threeStepWeightReturn mu wf) -
              fiveNodeContinuedTransverseQ mu (lam beta) wf ∧
          sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x =
            -fiveNodeContinuedFactorNormalAtCurrentPivot mu (lam beta) wf ∧
          sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot x =
            fiveNodeCurrentRecoveryPivot mu wf := by
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let insert : Face → Raw := fun u ↦ (u, 0)
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let mu := sixNodeFaceSpectrum beta lam
  have hmu := sixNodeFaceSpectrum_injective hlam beta
  have hinsert : Tendsto insert (nhds 0) (nhds (0 : Raw)) := by
    have hc : ContinuousAt insert 0 := by dsimp [insert]; fun_prop
    simpa only [show insert 0 = (0 : Raw) by rfl] using hc.tendsto
  have hregular := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder)
  have hreturnedOrder := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_returned_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder)
  have hevals := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_three_phase_evals_ne_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext hfixed)
  have hcurrentUpper :=
    eventually_sixNodeSignedEndpointLowerRaw_currentUpperRoot_face_eq_beta
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder
  have hupperIncrement :=
    eventually_sixNodeSignedEndpointUpperRootIncrement_upperFace_eq_zero
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  filter_upwards [hregular, hreturnedOrder, hevals, hcurrentUpper,
    hupperIncrement] with u hreg hro hev hcu hui
  dsimp only
  intro hw
  let w := W (insert u)
  let wf := sixNodeFaceRestriction beta w
  let v := threeStepWeightMap mu wf
  let wr := threeStepWeightReturn mu wf
  have hzero : w beta = 0 := by
    simpa [w, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint, sixNodeSignedEndpointLowerRawColonPack] using
        sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp (u.1, (u.2, (0 : ℝ)))
  have hcu' : sixNodeUpperFaceCoefficientCurrentUpperRoot
      lam base gamma beta pivot (insert u) = lam beta := by
    exact hcu
  have hcurrentLower : sixNodeUpperFaceCoefficientCurrentLowerRoot
      lam base gamma beta pivot (insert u) = fiveNodeCurrentRecoveryPivot mu wf :=
    sixNodeLowerRoot_eq_faceRecoveryPivot_of_upperRoot_eq_deleted
      hlam hzero hw hcu'
  have hcurrentOrder : fiveNodePivot mu wf < lam beta := by
    rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw,
      ← hcurrentLower, ← hcu']
    exact hreg.2.2.2.2
  have heval : ∀ i, threeStepWeightEval mu wf (mu i) ≠ 0 := by
    intro i
    have hi := hev.1 (beta.succAbove i)
    unfold threeStepWeightEval at hi ⊢
    rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero] at hi
    exact hi
  have hH := fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hzeroMap : threeStepWeightMap lam w beta = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hfaceMap : sixNodeFaceRestriction beta (threeStepWeightMap lam w) = v := by
    funext i
    exact threeStepWeightMap_sixNode_face hzero i
  have hevalMap : ∀ i, threeStepWeightEval mu v (mu i) ≠ 0 := by
    intro i
    have hi := hev.2.1 (beta.succAbove i)
    unfold threeStepWeightEval at hi ⊢
    rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzeroMap,
      hfaceMap] at hi
    exact hi
  have hwr : ∀ i, 0 < wr i := fun i ↦
    threeStepWeightMap_pos (hv i) (hevalMap i)
      (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv)
  have hzeroReturn : threeStepWeightReturn lam w beta = 0 :=
    threeStepWeightReturn_sixNode_deleted hzero
  have hfaceReturn : sixNodeFaceRestriction beta
      (threeStepWeightReturn lam w) = wr := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  have hevalReturn : ∀ i, threeStepWeightEval mu wr (mu i) ≠ 0 := by
    intro i
    have hi := hev.2.2 (beta.succAbove i)
    unfold threeStepWeightEval at hi ⊢
    rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzeroReturn,
      hfaceReturn] at hi
    exact hi
  have hreturnedUpper : sixNodeSignedEndpointReturnedUpperRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint (insert u))) = lam beta := by
    unfold sixNodeSignedEndpointUpperRootIncrement at hui
    change sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
        (u.1, (u.2, 0)) - sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot (u.1, (u.2, 0)) = 0 at hui
    change sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
      (u.1, (u.2, 0)) = lam beta at hcu
    rw [hcu] at hui
    exact sub_eq_zero.mp hui
  have hreturnedLower : sixNodeSignedEndpointReturnedLowerRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint (insert u))) =
        fiveNodeCurrentRecoveryPivot mu wr := by
    have hupper : sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) = lam beta := hreturnedUpper
    have hraw := sixNodeLowerRoot_eq_faceRecoveryPivot_of_upperRoot_eq_deleted
      hlam hzeroReturn (by
        intro i
        rw [hfaceReturn]
        exact hwr i) hupper
    change sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) = fiveNodeCurrentRecoveryPivot mu wr
    rw [← hfaceReturn]
    exact hraw
  have hreturnedOrder' : fiveNodePivot mu wr < lam beta := by
    rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwr,
      ← hreturnedLower, ← hreturnedUpper]
    exact hro
  have hafterPositive : ∀ i, 0 < threeStepWeightMap mu wr i := fun i ↦
    threeStepWeightMap_pos (hwr i) (hevalReturn i)
      (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwr)
  have hzeroAfter : threeStepWeightMap lam
      (threeStepWeightReturn lam w) beta = 0 :=
    threeStepWeightMap_sixNode_deleted hzeroReturn
  have hfaceAfter : sixNodeFaceRestriction beta
      (threeStepWeightMap lam (threeStepWeightReturn lam w)) =
        threeStepWeightMap mu wr := by
    funext i
    change threeStepWeightMap lam (threeStepWeightReturn lam w)
      (beta.succAbove i) = threeStepWeightMap mu wr i
    rw [threeStepWeightMap_sixNode_face hzeroReturn i, hfaceReturn]
  have hdetAfter : (finiteMomentGram 3 lam
      (threeStepWeightMap lam (threeStepWeightReturn lam w))).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroAfter,
      hfaceAfter]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hafterPositive
  have henergyAfter : threeStepWeightEnergy lam
      (threeStepWeightMap lam (threeStepWeightReturn lam w)) ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroAfter,
      hfaceAfter]
    exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hafterPositive).ne'
  refine ⟨?_, ?_, hcurrentLower⟩
  · exact sixNodeUpperFaceCoefficientRawSourceDifference_upperFace_eq_fiveNodeIncrement
      hlam hgb hbp hbaseBeta rfl hw heval hevalMap hcurrentOrder
        hreturnedOrder' hcu' hreturnedUpper hdetAfter henergyAfter
  · have hn := sixNodeExplicitFactorNormal_face_eval_pivot_eq_continuedCurrent
      hlam hzero hw heval (ne_of_lt hcurrentOrder)
    rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw, ← hcurrentLower] at hn
    exact congrArg Neg.neg hn

/-- On the positive part of the lower-deleted face, the normalized
six-node upper source is the return increment of the current-pivot normal
divided by its oriented gap from the deleted node. -/
theorem sixNodeUpperFaceCoefficientRawSourceDifference_lowerFace_eq_fiveNodeIncrement
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0)
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    (hp : x.1.2 = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction gamma
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) i)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum gamma lam)
        (sixNodeFaceRestriction gamma
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))
        (sixNodeFaceSpectrum gamma lam i) ≠ 0)
    (hevalMap : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum gamma lam)
        (threeStepWeightMap (sixNodeFaceSpectrum gamma lam)
          (sixNodeFaceRestriction gamma
            (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)))
        (sixNodeFaceSpectrum gamma lam i) ≠ 0)
    (hevalReturn : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum gamma lam)
        (threeStepWeightReturn (sixNodeFaceSpectrum gamma lam)
          (sixNodeFaceRestriction gamma
            (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)))
        (sixNodeFaceSpectrum gamma lam i) ≠ 0)
    (hcurrentOrder : lam gamma <
      fiveNodePivot (sixNodeFaceSpectrum gamma lam)
        (sixNodeFaceRestriction gamma
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)))
    (hreturnedOrder : lam gamma <
      fiveNodePivot (sixNodeFaceSpectrum gamma lam)
        (threeStepWeightReturn (sixNodeFaceSpectrum gamma lam)
          (sixNodeFaceRestriction gamma
            (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))))
    (hcurrentLower : sixNodeUpperFaceCoefficientCurrentLowerRoot
      lam base gamma beta pivot x = lam gamma)
    (hreturnedLower : sixNodeSignedEndpointReturnedLowerRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint x)) = lam gamma)
    (hdetAfterReturn : (finiteMomentGram 3 lam
      (threeStepWeightMap lam
        (threeStepWeightReturn lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)))).det ≠ 0)
    (henergyAfterReturn : threeStepWeightEnergy lam
      (threeStepWeightMap lam
        (threeStepWeightReturn lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))) ≠ 0) :
    let w := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x
    let mu := sixNodeFaceSpectrum gamma lam
    let wf := sixNodeFaceRestriction gamma w
    let q := fiveNodeCurrentPivotNormalizedNormal mu (lam gamma)
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
      q (threeStepWeightReturn mu wf) - q wf := by
  dsimp only
  let w := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x
  let mu := sixNodeFaceSpectrum gamma lam
  let wf := sixNodeFaceRestriction gamma w
  let wr := threeStepWeightReturn mu wf
  have hzero : w gamma = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (x.1.1, (x.1.2, x.2))
    simpa [w, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hp] using hcoord
  have hzeroReturn : threeStepWeightReturn lam w gamma = 0 :=
    threeStepWeightReturn_sixNode_deleted hzero
  have hfaceReturn : sixNodeFaceRestriction gamma
      (threeStepWeightReturn lam w) = wr := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam gamma
  have hH : 0 < threeStepWeightEnergy mu wf :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  let v := threeStepWeightMap mu wf
  have hv : ∀ i, 0 < v i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hHv : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hwr : ∀ i, 0 < wr i := fun i ↦ by
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hHv
  have hcurrentUpper : sixNodeUpperFaceCoefficientCurrentUpperRoot
      lam base gamma beta pivot x = fiveNodePivot mu wf := by
    change sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = _
    exact sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_face_pivot
      hlam hzero hw hcurrentOrder
  have hreturnedUpper : sixNodeSignedEndpointReturnedUpperRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint x)) =
        fiveNodePivot mu wr := by
    have hraw :=
      sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_face_pivot
        hlam hzeroReturn (by
          intro i
          rw [hfaceReturn]
          exact hwr i) (by
            rw [hfaceReturn]
            exact hreturnedOrder)
    change sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam w)) = _
    rw [hfaceReturn] at hraw
    exact hraw
  have hcurrentNormal :
      sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot
          (sixNodeUpperFaceCoefficientUpperRawPoint x) =
        fiveNodeContinuedFactorNormalAtCurrentPivot
          mu (lam gamma) wf := by
    change (sixNodeExplicitFactorNormal lam w).eval
        (sixNodeUpperFaceCoefficientCurrentUpperRoot
          lam base gamma beta pivot x) = _
    rw [hcurrentUpper]
    exact sixNodeExplicitFactorNormal_face_eval_pivot_eq_continuedCurrent
      hlam hzero hw heval (ne_of_gt hcurrentOrder)
  have hdetReturn : (finiteMomentGram 3 lam
      (threeStepWeightReturn lam w)).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroReturn,
      hfaceReturn]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwr
  have henergyReturn : threeStepWeightEnergy lam
      (threeStepWeightReturn lam w) ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroReturn,
      hfaceReturn]
    exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwr).ne'
  have hdegreeReturn : (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam w)).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hdetReturn henergyReturn hdetAfterReturn henergyAfterReturn
  have hreturnedNormal :
      sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot
          (sixNodeUpperFaceCoefficientUpperRawPoint x) =
        fiveNodeContinuedFactorNormalAtCurrentPivot
          mu (lam gamma) wr := by
    unfold sixNodeSignedEndpointUpperRawReturnedNormal
      sixNodeSignedEndpointReturnedUpperMovingNormal
      sixNodeActualWeightMovingUpperRootNormalReturn
    dsimp only
    rw [show sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack
          (sixNodeUpperFaceCoefficientUpperRawPoint x)) = w by
      simp [w, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]]
    simp only [sixNodeExplicitFactorCoordinates]
    rw [show sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) = fiveNodePivot mu wr by
      simpa [sixNodeSignedEndpointReturnedUpperRoot,
        sixNodeSignedEndpointReturnedQuadraticCoefficients,
        w, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack] using hreturnedUpper]
    rw [sixNodeAffineCoefficientEval_apply]
    change (sixNodeExplicitFactorNormal lam
          (threeStepWeightReturn lam w)).coeff 1 *
          fiveNodePivot mu wr +
        (sixNodeExplicitFactorNormal lam
          (threeStepWeightReturn lam w)).coeff 0 = _
    rw [← affinePolynomial_eval_eq_coefficients hdegreeReturn
      (fiveNodePivot mu wr)]
    have hinc :=
      sixNodeExplicitFactorNormal_face_eval_pivot_eq_continuedCurrent
        hlam hzeroReturn (by
          intro i
          rw [hfaceReturn]
          exact hwr i) (by
            intro i
            rw [hfaceReturn]
            exact hevalReturn i) (by
              rw [hfaceReturn]
              exact ne_of_gt hreturnedOrder)
    rw [hfaceReturn] at hinc
    exact hinc
  unfold sixNodeUpperFaceCoefficientRawSourceDifference
    sixNodeUpperFaceCoefficientReturnedPhysicalQ sixNodeUpperFaceCoefficientPhysicalQ
    fiveNodeCurrentPivotNormalizedNormal
  rw [hreturnedUpper, hreturnedLower, hcurrentUpper, hcurrentLower,
    hreturnedNormal, hcurrentNormal]
  rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwr,
    fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw]
  have hnegReturn : lam gamma - fiveNodePivot mu wr =
      -(fiveNodePivot mu wr - lam gamma) := by ring
  have hnegCurrent : lam gamma - fiveNodePivot mu wf =
      -(-lam gamma + fiveNodePivot mu wf) := by ring
  rw [hnegReturn, hnegCurrent, div_neg, div_neg]
  ring

/-! ## Complete first jets on the two one-deleted branches -/

/-- Complete first-jet vanishing of the normalized upper source on
the upper-deleted branch `PhysicalA = y = 0`. -/
theorem eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_physicalAY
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
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (horder : lam gamma < lam beta)
    (hsource : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot) 0) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x = 0 →
      x.2 = 0 →
      sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot) x = 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let insert : Face → Raw := fun u ↦ (u, 0)
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let mu := sixNodeFaceSpectrum beta lam
  let Wf : Face → Fin 5 → ℝ := fun u ↦
    sixNodeFaceRestriction beta (W (insert u))
  let source : Raw → ℝ :=
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
  let faceSource : Face → ℝ := source ∘ insert
  let q : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedTransverseQ mu (lam beta)
  let rhs : Face → ℝ := fun u ↦
    q (threeStepWeightReturn mu (Wf u)) - q (Wf u)
  have hinsert : Tendsto insert (nhds 0) (nhds (0 : Raw)) := by
    have hc : ContinuousAt insert 0 := by
      dsimp only [insert]
      fun_prop
    simpa only [show insert 0 = (0 : Raw) by rfl] using hc.tendsto
  have hregular := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder)
  have hreturnedOrder := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_returned_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder)
  have hevals := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_three_phase_evals_ne_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext hfixed)
  have hretained := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_retained_positive
      (pivot := pivot) hbaseRetained)
  have hcurrentUpper :=
    eventually_sixNodeSignedEndpointLowerRaw_currentUpperRoot_face_eq_beta
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder
  have hupperIncrement :=
    eventually_sixNodeSignedEndpointUpperRootIncrement_upperFace_eq_zero
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  have hall : ∀ᶠ u in nhds (0 : Face),
      ((finiteMomentGram 3 lam (W (insert u))).det ≠ 0 ∧
        threeStepWeightEnergy lam (W (insert u)) ≠ 0 ∧
        (finiteMomentGram 3 lam
          (threeStepWeightMap lam (W (insert u)))).det ≠ 0 ∧
        threeStepWeightEnergy lam
          (threeStepWeightMap lam (W (insert u))) ≠ 0 ∧
        sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot
            (insert u) <
          sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot
            (insert u)) ∧
      sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert u))) <
        sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert u))) ∧
      ((∀ i, threeStepWeightEval lam (W (insert u)) (lam i) ≠ 0) ∧
        (∀ i, threeStepWeightEval lam
          (threeStepWeightMap lam (W (insert u))) (lam i) ≠ 0) ∧
        (∀ i, threeStepWeightEval lam
          (threeStepWeightReturn lam (W (insert u))) (lam i) ≠ 0)) ∧
      (∀ i, i ≠ gamma → i ≠ beta → 0 < W (insert u) i) ∧
      sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot
          (insert u) = lam beta ∧
      sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
          (u.1, (u.2, 0)) = 0 := by
    filter_upwards [hregular, hreturnedOrder, hevals, hretained,
      hcurrentUpper, hupperIncrement] with u hreg hro hev hret hcu hui
    have hcu' : sixNodeUpperFaceCoefficientCurrentUpperRoot
        lam base gamma beta pivot (insert u) = lam beta := by
      change sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot (u.1, (u.2, 0)) = lam beta
      change sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot (u.1, (u.2, 0)) = lam beta at hcu
      exact hcu
    exact ⟨hreg, hro, hev, hret, hcu', hui⟩
  rcases mem_nhds_iff.1 hall with ⟨V, hVsub, hVopen, hzeroV⟩
  have hsourceDiff : ∀ᶠ x in nhds (0 : Raw),
      DifferentiableAt ℝ source x :=
    hsource.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hjoint :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pY
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb hgp
        hbp hbaseGamma hbaseBeta horder hsource
  let projection : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    fun x ↦ x.1
  have hprojection : Tendsto projection (nhds 0) (nhds 0) := by
    have hc : ContinuousAt projection 0 := by
      dsimp only [projection]
      fun_prop
    simpa only [show projection 0 = (0 : Face) by rfl] using hc.tendsto
  have hVraw := hprojection.eventually (hVopen.mem_nhds hzeroV)
  filter_upwards [hsourceDiff, hjoint, hVraw] with x hsd hj hxV
  intro ha hy
  rcases x with ⟨u, y⟩
  simp only at hy
  subst y
  change V u at hxV
  change source (insert u) = 0 ∧ fderiv ℝ source (insert u) = 0
  by_cases hp : u.2 = 0
  · exact hj hp rfl
  obtain ⟨hreg, hreturnedRootOrder, hevalRaw, hretainedRaw,
    hcurUpper, hupperInc⟩ := hVsub hxV
  let w := W (insert u)
  let wf := Wf u
  have hzero : w beta = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (u.1, (u.2, (0 : ℝ)))
    simpa [w, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using hcoord
  have hw : ∀ i : Fin 5, 0 < wf i := by
    intro i
    let j := beta.succAbove i
    by_cases hjg : j = gamma
    · have hcoord := sixNodeSignedEndpointWeight_gamma
        hbaseGamma hgb hgp (u.1, (u.2, (0 : ℝ)))
      change 0 < w j
      rw [hjg]
      have hwgamma : w gamma = u.2 ^ 2 := by
        simpa [w, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
          sixNodeUpperFaceCoefficientLowerRawPoint,
          sixNodeSignedEndpointLowerRawColonPack] using hcoord
      rw [hwgamma]
      exact sq_pos_of_ne_zero hp
    · change 0 < w j
      exact hretainedRaw j hjg (Fin.succAbove_ne beta i)
  have hsumFace : ∑ i : Fin 5, wf i = 1 := by
    have hm := sum_sixNodeSignedEndpointWeight hsum gamma beta pivot
      (u.1, (u.2, (0 : ℝ)))
    change ∑ i : Fin 6, w i = 1 at hm
    rw [sum_fin_six_eq_face_of_eq_zero beta w hzero] at hm
    exact hm
  have heval : ∀ i, threeStepWeightEval mu wf (mu i) ≠ 0 := by
    intro i
    have hr := hevalRaw.1 (beta.succAbove i)
    unfold threeStepWeightEval at hr ⊢
    rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero]
      at hr
    exact hr
  have hmu : Function.Injective mu := sixNodeFaceSpectrum_injective hlam beta
  have hcurrentLower : sixNodeUpperFaceCoefficientCurrentLowerRoot
      lam base gamma beta pivot (insert u) =
        fiveNodeCurrentRecoveryPivot mu wf := by
    exact sixNodeLowerRoot_eq_faceRecoveryPivot_of_upperRoot_eq_deleted
      hlam hzero hw hcurUpper
  have hcurrentOrder : fiveNodePivot mu wf < lam beta := by
    rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw,
      ← hcurrentLower, ← hcurUpper]
    exact hreg.2.2.2.2
  have hnormal : fiveNodeContinuedFactorNormalAtCurrentPivot
      mu (lam beta) wf = 0 := by
    have hU : (sixNodeExplicitFactorNormal lam w).eval
        (sixNodeUpperFaceCoefficientCurrentLowerRoot
          lam base gamma beta pivot (insert u)) = 0 := by
      change -(sixNodeExplicitFactorNormal lam w).eval
          (sixNodeUpperFaceCoefficientCurrentLowerRoot
            lam base gamma beta pivot (insert u)) = 0 at ha
      exact neg_eq_zero.mp ha
    have hface := sixNodeExplicitFactorNormal_face_eval_pivot_eq_continuedCurrent
      hlam hzero hw heval (ne_of_lt hcurrentOrder)
    rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw,
      ← hcurrentLower] at hface
    rw [← hface]
    exact hU
  have hgap : lam beta ≠ fiveNodeCurrentRecoveryPivot mu wf := by
    rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw]
    exact ne_of_gt hcurrentOrder
  have hWfDiff : DifferentiableAt ℝ Wf u := by
    have hin : DifferentiableAt ℝ insert u := by
      dsimp only [insert]
      fun_prop
    have hout : DifferentiableAt ℝ W (insert u) := by
      let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
        fun x ↦ (x.1.1, (x.1.2, x.2))
      have hpack : Differentiable ℝ pack := by
        dsimp only [pack]
        fun_prop
      have hweight := (contDiff_sixNodeSignedEndpointWeight
        base gamma beta pivot).differentiable (by simp)
      exact (hweight (pack (insert u))).comp (insert u) (hpack (insert u))
    have hcomp : DifferentiableAt ℝ (W ∘ insert) u :=
      hout.comp u hin
    rw [differentiableAt_pi]
    intro i
    change DifferentiableAt ℝ
      ((fun v : Fin 6 → ℝ ↦ v (beta.succAbove i)) ∘ (W ∘ insert)) u
    exact (differentiableAt_apply (beta.succAbove i) _).comp u hcomp
  have hrhsJet :=
    fiveNodeContinuedTransverseQ_returnIncrement_comp_zeroJet
      hmu (lam beta) hWfDiff hw hsumFace heval hnormal hgap
  have hfaceEq : faceSource =ᶠ[nhds u] rhs := by
    have hpLocal : ∀ᶠ z : Face in nhds u, z.2 ≠ 0 := by
      exact (continuousAt_snd.eventually (eventually_ne_nhds hp))
    filter_upwards [hVopen.mem_nhds hxV, hpLocal] with z hzV hzp
    obtain ⟨hzreg, hzreturnedRootOrder, hzevalRaw, hzretainedRaw,
      hzcurUpper, hzupperInc⟩ := hVsub hzV
    let wz := W (insert z)
    let wfz := Wf z
    let vz := threeStepWeightMap mu wfz
    let wrz := threeStepWeightReturn mu wfz
    have hzeroz : wz beta = 0 := by
      have hcoord := sixNodeSignedEndpointWeight_beta
        hbaseBeta hgb hbp (z.1, (z.2, (0 : ℝ)))
      simpa [wz, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack] using hcoord
    have hwz : ∀ i : Fin 5, 0 < wfz i := by
      intro i
      let j := beta.succAbove i
      by_cases hjg : j = gamma
      · change 0 < wz j
        rw [hjg]
        have hcoord := sixNodeSignedEndpointWeight_gamma
          hbaseGamma hgb hgp (z.1, (z.2, (0 : ℝ)))
        have hwgamma : wz gamma = z.2 ^ 2 := by
          simpa [wz, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
            sixNodeUpperFaceCoefficientLowerRawPoint,
            sixNodeSignedEndpointLowerRawColonPack] using hcoord
        rw [hwgamma]
        exact sq_pos_of_ne_zero hzp
      · change 0 < wz j
        exact hzretainedRaw j hjg (Fin.succAbove_ne beta i)
    have hevalz : ∀ i, threeStepWeightEval mu wfz (mu i) ≠ 0 := by
      intro i
      have hr := hzevalRaw.1 (beta.succAbove i)
      unfold threeStepWeightEval at hr ⊢
      rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzeroz]
        at hr
      exact hr
    have hHz : 0 < threeStepWeightEnergy mu wfz :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwz
    have hvz : ∀ i, 0 < vz i := fun i ↦
      threeStepWeightMap_pos (hwz i) (hevalz i) hHz
    have hzeroMapz : threeStepWeightMap lam wz beta = 0 :=
      threeStepWeightMap_sixNode_deleted hzeroz
    have hfaceMapz : sixNodeFaceRestriction beta
        (threeStepWeightMap lam wz) = vz := by
      funext i
      exact threeStepWeightMap_sixNode_face hzeroz i
    have hevalMapz : ∀ i, threeStepWeightEval mu vz (mu i) ≠ 0 := by
      intro i
      have hr := hzevalRaw.2.1 (beta.succAbove i)
      unfold threeStepWeightEval at hr ⊢
      rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero
        3 hzeroMapz, hfaceMapz] at hr
      exact hr
    have hHvz : 0 < threeStepWeightEnergy mu vz :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hvz
    have hwrz : ∀ i, 0 < wrz i := fun i ↦
      threeStepWeightMap_pos (hvz i) (hevalMapz i) hHvz
    have hzeroReturnz : threeStepWeightReturn lam wz beta = 0 :=
      threeStepWeightReturn_sixNode_deleted hzeroz
    have hfaceReturnz : sixNodeFaceRestriction beta
        (threeStepWeightReturn lam wz) = wrz := by
      funext i
      exact threeStepWeightReturn_sixNode_face hzeroz i
    have hevalReturnz : ∀ i,
        threeStepWeightEval mu wrz (mu i) ≠ 0 := by
      intro i
      have hr := hzevalRaw.2.2 (beta.succAbove i)
      unfold threeStepWeightEval at hr ⊢
      rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero
        3 hzeroReturnz, hfaceReturnz] at hr
      exact hr
    have hzreturnedUpper :
        sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert z))) = lam beta := by
      unfold sixNodeSignedEndpointUpperRootIncrement at hzupperInc
      change sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot (z.1, (z.2, 0)) -
        sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot (z.1, (z.2, 0)) = 0 at hzupperInc
      rw [show sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot (z.1, (z.2, 0)) = lam beta by
        simpa [insert, sixNodeUpperFaceCoefficientCurrentUpperRoot,
          sixNodeUpperFaceCoefficientLowerRawPoint,
          sixNodeSignedEndpointLowerRawColonPack] using hzcurUpper] at hzupperInc
      exact sub_eq_zero.mp hzupperInc
    have hzcurrentLower :=
      sixNodeLowerRoot_eq_faceRecoveryPivot_of_upperRoot_eq_deleted
        hlam hzeroz hwz hzcurUpper
    have hzcurrentOrder : fiveNodePivot mu wfz < lam beta := by
      rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwz,
        ← hzcurrentLower, ← hzcurUpper]
      exact hzreg.2.2.2.2
    have hzreturnedLower :
        sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert z))) =
          fiveNodeCurrentRecoveryPivot mu wrz := by
      have hzreturnedUpper' : sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam wz)) = lam beta := by
        simpa [wz, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
          sixNodeUpperFaceCoefficientLowerRawPoint,
          sixNodeSignedEndpointLowerRawColonPack,
          sixNodeSignedEndpointReturnedUpperRoot,
          sixNodeSignedEndpointReturnedQuadraticCoefficients] using
            hzreturnedUpper
      have hraw := sixNodeLowerRoot_eq_faceRecoveryPivot_of_upperRoot_eq_deleted
        hlam hzeroReturnz (by
          intro i
          rw [hfaceReturnz]
          exact hwrz i) hzreturnedUpper'
      change sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam wz)) =
        fiveNodeCurrentRecoveryPivot mu wrz
      rw [← hfaceReturnz]
      exact hraw
    have hzreturnedOrder : fiveNodePivot mu wrz < lam beta := by
      rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwrz,
        ← hzreturnedLower, ← hzreturnedUpper]
      exact hzreturnedRootOrder
    have hafterPos : ∀ i, 0 < threeStepWeightMap mu wrz i := fun i ↦
      threeStepWeightMap_pos (hwrz i) (hevalReturnz i)
        (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwrz)
    have hzeroAfter : threeStepWeightMap lam
        (threeStepWeightReturn lam wz) beta = 0 :=
      threeStepWeightMap_sixNode_deleted hzeroReturnz
    have hfaceAfter : sixNodeFaceRestriction beta
        (threeStepWeightMap lam (threeStepWeightReturn lam wz)) =
          threeStepWeightMap mu wrz := by
      funext i
      change threeStepWeightMap lam (threeStepWeightReturn lam wz)
          (beta.succAbove i) = threeStepWeightMap mu wrz i
      rw [threeStepWeightMap_sixNode_face hzeroReturnz i, hfaceReturnz]
    have hdetAfter : (finiteMomentGram 3 lam
        (threeStepWeightMap lam (threeStepWeightReturn lam wz))).det ≠ 0 := by
      rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroAfter,
        hfaceAfter]
      exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hafterPos
    have henergyAfter : threeStepWeightEnergy lam
        (threeStepWeightMap lam (threeStepWeightReturn lam wz)) ≠ 0 := by
      rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroAfter,
        hfaceAfter]
      exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hafterPos).ne'
    simpa [faceSource, rhs, source, q, Wf, wfz, wz, W, insert] using
      sixNodeUpperFaceCoefficientRawSourceDifference_upperFace_eq_fiveNodeIncrement
        (x := insert z) hlam hgb hbp hbaseBeta rfl hwz hevalz hevalMapz
          hzcurrentOrder hzreturnedOrder hzcurUpper hzreturnedUpper
            hdetAfter henergyAfter
  have hfaceValue : faceSource u = 0 := by
    rw [hfaceEq.self_of_nhds]
    simpa [rhs, q, Wf] using hrhsJet.1
  have hfaceDeriv : fderiv ℝ faceSource u = 0 := by
    rw [hfaceEq.fderiv_eq]
    simpa [rhs, q, Wf] using hrhsJet.2
  exact value_and_fderiv_zero_of_even_last_of_slice_zeroJet
    hsd (fun z ↦ sixNodeUpperFaceCoefficientRawSourceDifference_reflectSecond
      lam base gamma beta pivot z) hfaceValue hfaceDeriv

/-- Complete first-jet vanishing of the normalized upper source on
the lower-deleted branch `p = PhysicalQ = 0`. -/
theorem eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pPhysicalQ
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
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (horder : lam gamma < lam beta)
    (hsource : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot) 0) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      x.1.2 = 0 →
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot) x = 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let insert : Face → Raw := fun u ↦ ((u.1, 0), u.2)
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let mu := sixNodeFaceSpectrum gamma lam
  let Wf : Face → Fin 5 → ℝ := fun u ↦
    sixNodeFaceRestriction gamma (W (insert u))
  let source : Raw → ℝ :=
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
  let faceSource : Face → ℝ := source ∘ insert
  let q : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCurrentPivotNormalizedNormal mu (lam gamma)
  let rhs : Face → ℝ := fun u ↦
    q (threeStepWeightReturn mu (Wf u)) - q (Wf u)
  have hinsert : Tendsto insert (nhds 0) (nhds (0 : Raw)) := by
    have hc : ContinuousAt insert 0 := by
      dsimp only [insert]
      fun_prop
    simpa only [show insert 0 = (0 : Raw) by rfl] using hc.tendsto
  have hregular := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder)
  have hreturnedOrder := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_returned_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder)
  have hevals := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_three_phase_evals_ne_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext hfixed)
  have hretained := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_retained_positive
      (pivot := pivot) hbaseRetained)
  have hcurrentLower :=
    eventually_sixNodeSignedEndpointUpperRaw_currentLowerRoot_face_eq_gamma
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder
  have hlowerIncrement :=
    eventually_sixNodeSignedEndpointLowerRootIncrement_lowerFace_eq_zero
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  have hall : ∀ᶠ u in nhds (0 : Face),
      ((finiteMomentGram 3 lam (W (insert u))).det ≠ 0 ∧
        threeStepWeightEnergy lam (W (insert u)) ≠ 0 ∧
        (finiteMomentGram 3 lam
          (threeStepWeightMap lam (W (insert u)))).det ≠ 0 ∧
        threeStepWeightEnergy lam
          (threeStepWeightMap lam (W (insert u))) ≠ 0 ∧
        sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot
            (insert u) <
          sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot
            (insert u)) ∧
      sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert u))) <
        sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert u))) ∧
      ((∀ i, threeStepWeightEval lam (W (insert u)) (lam i) ≠ 0) ∧
        (∀ i, threeStepWeightEval lam
          (threeStepWeightMap lam (W (insert u))) (lam i) ≠ 0) ∧
        (∀ i, threeStepWeightEval lam
          (threeStepWeightReturn lam (W (insert u))) (lam i) ≠ 0)) ∧
      (∀ i, i ≠ gamma → i ≠ beta → 0 < W (insert u) i) ∧
      sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot
          (insert u) = lam gamma ∧
      sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
          (u.1, (0, u.2)) = 0 := by
    filter_upwards [hregular, hreturnedOrder, hevals, hretained,
      hcurrentLower, hlowerIncrement] with u hreg hro hev hret hcl hli
    have hcl' : sixNodeUpperFaceCoefficientCurrentLowerRoot
        lam base gamma beta pivot (insert u) = lam gamma := by
      change sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot (u.1, (0, u.2)) = lam gamma
      change sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot (u.1, (0, u.2)) = lam gamma at hcl
      exact hcl
    exact ⟨hreg, hro, hev, hret, hcl', hli⟩
  rcases mem_nhds_iff.1 hall with ⟨V, hVsub, hVopen, hzeroV⟩
  have hsourceDiff : ∀ᶠ x in nhds (0 : Raw),
      DifferentiableAt ℝ source x :=
    hsource.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hjoint :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pY
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb hgp
        hbp hbaseGamma hbaseBeta horder hsource
  let projection : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ :=
    fun x ↦ (x.1.1, x.2)
  have hprojection : Tendsto projection (nhds 0) (nhds 0) := by
    have hc : ContinuousAt projection 0 := by
      dsimp only [projection]
      fun_prop
    simpa only [show projection 0 = (0 : Face) by rfl] using hc.tendsto
  have hVraw := hprojection.eventually (hVopen.mem_nhds hzeroV)
  filter_upwards [hsourceDiff, hjoint, hVraw] with x hsd hj hxV
  intro hp hqzero
  rcases x with ⟨⟨v, p⟩, y⟩
  simp only at hp
  subst p
  change V (v, y) at hxV
  change source (insert (v, y)) = 0 ∧
    fderiv ℝ source (insert (v, y)) = 0
  by_cases hy : y = 0
  · exact hj rfl hy
  let u : Face := (v, y)
  obtain ⟨hreg, hreturnedRootOrder, hevalRaw, hretainedRaw,
    hcurLower, hlowerInc⟩ := hVsub hxV
  let w := W (insert u)
  let wf := Wf u
  have hzero : w gamma = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (u.1, ((0 : ℝ), u.2))
    simpa [w, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using hcoord
  have hw : ∀ i : Fin 5, 0 < wf i := by
    intro i
    let j := gamma.succAbove i
    by_cases hjb : j = beta
    · change 0 < w j
      rw [hjb]
      have hcoord := sixNodeSignedEndpointWeight_beta
        hbaseBeta hgb hbp (u.1, ((0 : ℝ), u.2))
      have hwbeta : w beta = u.2 ^ 2 := by
        simpa [w, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
          sixNodeUpperFaceCoefficientLowerRawPoint,
          sixNodeSignedEndpointLowerRawColonPack] using hcoord
      rw [hwbeta]
      exact sq_pos_of_ne_zero hy
    · change 0 < w j
      exact hretainedRaw j (Fin.succAbove_ne gamma i) hjb
  have hsumFace : ∑ i : Fin 5, wf i = 1 := by
    have hm := sum_sixNodeSignedEndpointWeight hsum gamma beta pivot
      (u.1, ((0 : ℝ), u.2))
    change ∑ i : Fin 6, w i = 1 at hm
    rw [sum_fin_six_eq_face_of_eq_zero gamma w hzero] at hm
    exact hm
  have heval : ∀ i, threeStepWeightEval mu wf (mu i) ≠ 0 := by
    intro i
    have hr := hevalRaw.1 (gamma.succAbove i)
    unfold threeStepWeightEval at hr ⊢
    rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero]
      at hr
    exact hr
  have hmu : Function.Injective mu := sixNodeFaceSpectrum_injective hlam gamma
  have hcurrentUpper : sixNodeUpperFaceCoefficientCurrentUpperRoot
      lam base gamma beta pivot (insert u) =
        fiveNodeCurrentRecoveryPivot mu wf := by
    exact sixNodeUpperRoot_eq_faceRecoveryPivot_of_lowerRoot_eq_deleted
      hlam hzero hw hcurLower
  have hcurrentOrder : lam gamma < fiveNodePivot mu wf := by
    rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw,
      ← hcurrentUpper, ← hcurLower]
    exact hreg.2.2.2.2
  have hnormal : fiveNodeContinuedFactorNormalAtCurrentPivot
      mu (lam gamma) wf = 0 := by
    have hU : (sixNodeExplicitFactorNormal lam w).eval
        (sixNodeUpperFaceCoefficientCurrentUpperRoot
          lam base gamma beta pivot (insert u)) = 0 := by
      have hquot : -(sixNodeExplicitFactorNormal lam w).eval
          (sixNodeUpperFaceCoefficientCurrentUpperRoot
            lam base gamma beta pivot (insert u)) /
          (sixNodeUpperFaceCoefficientCurrentUpperRoot
              lam base gamma beta pivot (insert u) -
            sixNodeUpperFaceCoefficientCurrentLowerRoot
              lam base gamma beta pivot (insert u)) = 0 := by
        exact hqzero
      have hgapRoot : sixNodeUpperFaceCoefficientCurrentUpperRoot
              lam base gamma beta pivot (insert u) -
            sixNodeUpperFaceCoefficientCurrentLowerRoot
              lam base gamma beta pivot (insert u) ≠ 0 :=
        sub_ne_zero.mpr hreg.2.2.2.2.ne'
      exact neg_eq_zero.mp
        ((div_eq_zero_iff.mp hquot).resolve_right hgapRoot)
    have hface := sixNodeExplicitFactorNormal_face_eval_pivot_eq_continuedCurrent
      hlam hzero hw heval (ne_of_gt hcurrentOrder)
    rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw,
      ← hcurrentUpper] at hface
    rw [← hface]
    exact hU
  have hgap : lam gamma ≠ fiveNodeCurrentRecoveryPivot mu wf := by
    rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw]
    exact ne_of_lt hcurrentOrder
  have hWfDiff : DifferentiableAt ℝ Wf u := by
    have hin : DifferentiableAt ℝ insert u := by
      dsimp only [insert]
      fun_prop
    have hout : DifferentiableAt ℝ W (insert u) := by
      let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
        fun x ↦ (x.1.1, (x.1.2, x.2))
      have hpack : Differentiable ℝ pack := by
        dsimp only [pack]
        fun_prop
      have hweight := (contDiff_sixNodeSignedEndpointWeight
        base gamma beta pivot).differentiable (by simp)
      exact (hweight (pack (insert u))).comp (insert u) (hpack (insert u))
    have hcomp : DifferentiableAt ℝ (W ∘ insert) u :=
      hout.comp u hin
    rw [differentiableAt_pi]
    intro i
    change DifferentiableAt ℝ
      ((fun z : Fin 6 → ℝ ↦ z (gamma.succAbove i)) ∘
        (W ∘ insert)) u
    exact (differentiableAt_apply (gamma.succAbove i) _).comp u hcomp
  have hrhsJet :=
    fiveNodeCurrentPivotNormalizedNormal_returnIncrement_comp_zeroJet
      hmu (lam gamma) hWfDiff hw hsumFace heval hnormal hgap
  have hfaceEq : faceSource =ᶠ[nhds u] rhs := by
    have hyLocal : ∀ᶠ z : Face in nhds u, z.2 ≠ 0 :=
      continuousAt_snd.eventually (eventually_ne_nhds hy)
    filter_upwards [hVopen.mem_nhds hxV, hyLocal] with z hzV hzy
    obtain ⟨hzreg, hzreturnedRootOrder, hzevalRaw, hzretainedRaw,
      hzcurLower, hzlowerInc⟩ := hVsub hzV
    let wz := W (insert z)
    let wfz := Wf z
    let vz := threeStepWeightMap mu wfz
    let wrz := threeStepWeightReturn mu wfz
    have hzeroz : wz gamma = 0 := by
      have hcoord := sixNodeSignedEndpointWeight_gamma
        hbaseGamma hgb hgp (z.1, ((0 : ℝ), z.2))
      simpa [wz, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack] using hcoord
    have hwz : ∀ i : Fin 5, 0 < wfz i := by
      intro i
      let j := gamma.succAbove i
      by_cases hjb : j = beta
      · change 0 < wz j
        rw [hjb]
        have hcoord := sixNodeSignedEndpointWeight_beta
          hbaseBeta hgb hbp (z.1, ((0 : ℝ), z.2))
        have hwbeta : wz beta = z.2 ^ 2 := by
          simpa [wz, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
            sixNodeUpperFaceCoefficientLowerRawPoint,
            sixNodeSignedEndpointLowerRawColonPack] using hcoord
        rw [hwbeta]
        exact sq_pos_of_ne_zero hzy
      · change 0 < wz j
        exact hzretainedRaw j (Fin.succAbove_ne gamma i) hjb
    have hevalz : ∀ i, threeStepWeightEval mu wfz (mu i) ≠ 0 := by
      intro i
      have hr := hzevalRaw.1 (gamma.succAbove i)
      unfold threeStepWeightEval at hr ⊢
      rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzeroz]
        at hr
      exact hr
    have hHz : 0 < threeStepWeightEnergy mu wfz :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwz
    have hvz : ∀ i, 0 < vz i := fun i ↦
      threeStepWeightMap_pos (hwz i) (hevalz i) hHz
    have hzeroMapz : threeStepWeightMap lam wz gamma = 0 :=
      threeStepWeightMap_sixNode_deleted hzeroz
    have hfaceMapz : sixNodeFaceRestriction gamma
        (threeStepWeightMap lam wz) = vz := by
      funext i
      exact threeStepWeightMap_sixNode_face hzeroz i
    have hevalMapz : ∀ i, threeStepWeightEval mu vz (mu i) ≠ 0 := by
      intro i
      have hr := hzevalRaw.2.1 (gamma.succAbove i)
      unfold threeStepWeightEval at hr ⊢
      rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero
        3 hzeroMapz, hfaceMapz] at hr
      exact hr
    have hHvz : 0 < threeStepWeightEnergy mu vz :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hvz
    have hwrz : ∀ i, 0 < wrz i := fun i ↦
      threeStepWeightMap_pos (hvz i) (hevalMapz i) hHvz
    have hzeroReturnz : threeStepWeightReturn lam wz gamma = 0 :=
      threeStepWeightReturn_sixNode_deleted hzeroz
    have hfaceReturnz : sixNodeFaceRestriction gamma
        (threeStepWeightReturn lam wz) = wrz := by
      funext i
      exact threeStepWeightReturn_sixNode_face hzeroz i
    have hevalReturnz : ∀ i,
        threeStepWeightEval mu wrz (mu i) ≠ 0 := by
      intro i
      have hr := hzevalRaw.2.2 (gamma.succAbove i)
      unfold threeStepWeightEval at hr ⊢
      rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero
        3 hzeroReturnz, hfaceReturnz] at hr
      exact hr
    have hzreturnedLower :
        sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert z))) = lam gamma := by
      unfold sixNodeSignedEndpointLowerRootIncrement at hzlowerInc
      change sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot (z.1, (0, z.2)) -
        sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot (z.1, (0, z.2)) = 0 at hzlowerInc
      rw [show sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot (z.1, (0, z.2)) = lam gamma by
        simpa [insert, sixNodeUpperFaceCoefficientCurrentLowerRoot,
          sixNodeUpperFaceCoefficientLowerRawPoint,
          sixNodeSignedEndpointLowerRawColonPack] using hzcurLower] at hzlowerInc
      exact sub_eq_zero.mp hzlowerInc
    have hzcurrentUpper :=
      sixNodeUpperRoot_eq_faceRecoveryPivot_of_lowerRoot_eq_deleted
        hlam hzeroz hwz hzcurLower
    have hzcurrentOrder : lam gamma < fiveNodePivot mu wfz := by
      rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwz,
        ← hzcurrentUpper, ← hzcurLower]
      exact hzreg.2.2.2.2
    have hzreturnedLower' : sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam wz)) = lam gamma := by
      simpa [wz, W, insert, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack,
        sixNodeSignedEndpointReturnedLowerRoot,
        sixNodeSignedEndpointReturnedQuadraticCoefficients] using
          hzreturnedLower
    have hzreturnedUpper :
        sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack
            (sixNodeUpperFaceCoefficientLowerRawPoint (insert z))) =
          fiveNodeCurrentRecoveryPivot mu wrz := by
      have hraw := sixNodeUpperRoot_eq_faceRecoveryPivot_of_lowerRoot_eq_deleted
        hlam hzeroReturnz (by
          intro i
          rw [hfaceReturnz]
          exact hwrz i) hzreturnedLower'
      change sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam wz)) =
        fiveNodeCurrentRecoveryPivot mu wrz
      rw [← hfaceReturnz]
      exact hraw
    have hzreturnedOrder : lam gamma < fiveNodePivot mu wrz := by
      rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hwrz,
        ← hzreturnedUpper, ← hzreturnedLower]
      exact hzreturnedRootOrder
    have hafterPos : ∀ i, 0 < threeStepWeightMap mu wrz i := fun i ↦
      threeStepWeightMap_pos (hwrz i) (hevalReturnz i)
        (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwrz)
    have hzeroAfter : threeStepWeightMap lam
        (threeStepWeightReturn lam wz) gamma = 0 :=
      threeStepWeightMap_sixNode_deleted hzeroReturnz
    have hfaceAfter : sixNodeFaceRestriction gamma
        (threeStepWeightMap lam (threeStepWeightReturn lam wz)) =
          threeStepWeightMap mu wrz := by
      funext i
      change threeStepWeightMap lam (threeStepWeightReturn lam wz)
          (gamma.succAbove i) = threeStepWeightMap mu wrz i
      rw [threeStepWeightMap_sixNode_face hzeroReturnz i, hfaceReturnz]
    have hdetAfter : (finiteMomentGram 3 lam
        (threeStepWeightMap lam (threeStepWeightReturn lam wz))).det ≠ 0 := by
      rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroAfter,
        hfaceAfter]
      exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hafterPos
    have henergyAfter : threeStepWeightEnergy lam
        (threeStepWeightMap lam (threeStepWeightReturn lam wz)) ≠ 0 := by
      rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroAfter,
        hfaceAfter]
      exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hafterPos).ne'
    simpa [faceSource, rhs, source, q, Wf, wfz, wz, W, insert] using
      sixNodeUpperFaceCoefficientRawSourceDifference_lowerFace_eq_fiveNodeIncrement
        (x := insert z) hlam hgb hgp hbaseGamma rfl hwz hevalz hevalMapz
          hevalReturnz hzcurrentOrder hzreturnedOrder hzcurLower
            hzreturnedLower hdetAfter henergyAfter
  have hfaceValue : faceSource u = 0 := by
    rw [hfaceEq.self_of_nhds]
    simpa [rhs, q, Wf] using hrhsJet.1
  have hfaceDeriv : fderiv ℝ faceSource u = 0 := by
    rw [hfaceEq.fderiv_eq]
    simpa [rhs, q, Wf] using hrhsJet.2
  exact value_and_fderiv_zero_of_even_middle_of_slice_zeroJet
    hsd (fun z ↦ sixNodeUpperFaceCoefficientRawSourceDifference_reflectFirst
      lam base gamma beta pivot z) hfaceValue hfaceDeriv

end

end ProofProject
