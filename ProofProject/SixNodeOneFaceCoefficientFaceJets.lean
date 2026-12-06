module

public import ProofProject.SixNodeOneFaceCoefficientFaceCoordinates
public import ProofProject.SixNodeUpperFaceCoefficientRawSourceFaceJets

@[expose] public section


/-!
# Complete one-face jets of the actual normalized edge return

The Boolean orientation selects which ordered recovery root is the missing
node.  Both orientations use the same five-node transverse coordinate.
The remaining four directions are ordinary probability-face directions;
evenness supplies the derivative in the missing signed amplitude.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 8000000

def sixNodeOneFaceCoefficientDeletedSource (upper : Bool)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6) :=
  if upper then sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot
    else sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot

def sixNodeOneFaceCoefficientRetainedNormal (upper : Bool)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6) :=
  if upper then sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
    else sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot

def fiveNodeFaceCoefficientPivotOrder (upper : Bool) (alpha theta : ℝ) : Prop :=
  if upper then theta < alpha else alpha < theta

theorem fiveNodeFaceCoefficientPivotOrder.ne {upper : Bool} {alpha theta : ℝ}
    (h : fiveNodeFaceCoefficientPivotOrder upper alpha theta) : alpha ≠ theta := by
  cases upper
  · exact ne_of_lt h
  · exact ne_of_gt h

theorem sixNodeOneFaceCoefficientDeletedSource_even
    (upper : Bool) (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) :
    sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot (p.1, -p.2) =
      sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p := by
  obtain ⟨hcl, hcu, hrl, hru⟩ := sixNodeOneFace_movingNormals_neg
    lam base alpha pivot p.1 p.2
  have hgc : sixNodeOneFaceCurrentGap lam base alpha pivot (p.1, -p.2) =
      sixNodeOneFaceCurrentGap lam base alpha pivot p := by
    simp only [sixNodeOneFaceCurrentGap, sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot, sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeOneFaceWeight_neg, Prod.mk.eta]
  have hgr : sixNodeOneFaceReturnedGap lam base alpha pivot (p.1, -p.2) =
      sixNodeOneFaceReturnedGap lam base alpha pivot p := by
    simp only [sixNodeOneFaceReturnedGap, sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceReturnedUpperRoot, sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceWeight_neg, Prod.mk.eta]
  cases upper <;>
    simp only [sixNodeOneFaceCoefficientDeletedSource, Bool.false_eq_true, if_false, if_true,
      sixNodeOneFaceLowerFaceCoefficientRawSource, sixNodeOneFaceUpperFaceCoefficientRawSource,
      hgc, hgr, hcl, hcu, hrl, hru, Prod.mk.eta]

/-- Positive five-node restriction of the exact return, with the retained
normal identified at the same moving pivot. -/
theorem sixNodeOneFaceCoefficient_faceEquations_of_positive
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (p : SixNodeOneFaceWeightChartSpace alpha)
    (hlam : Function.Injective lam)
    (hzero : sixNodeOneFaceWeight base alpha pivot p alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha
      (sixNodeOneFaceWeight base alpha pivot p) i)
    (heval : ∀ i : Fin 5, threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hwr : ∀ i : Fin 5, 0 < threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) i)
    (hevalr : ∀ i : Fin 5, threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
      (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)))
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (horder : fiveNodeFaceCoefficientPivotOrder upper (lam alpha)
      (fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))))
    (horderr : fiveNodeFaceCoefficientPivotOrder upper (lam alpha)
      (fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))))) :
    sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p =
        fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))) -
        fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) ∧
      sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p =
        fiveNodeContinuedFactorNormalAtCurrentPivot (sixNodeFaceSpectrum alpha lam)
          (lam alpha) (sixNodeFaceRestriction alpha
            (sixNodeOneFaceWeight base alpha pivot p)) := by
  let w := sixNodeOneFaceWeight base alpha pivot p
  let mu := sixNodeFaceSpectrum alpha lam
  let wr := threeStepWeightReturn mu (sixNodeFaceRestriction alpha w)
  have hmu : Function.Injective mu := sixNodeFaceSpectrum_injective hlam alpha
  have hzr : threeStepWeightReturn lam w alpha = 0 :=
    threeStepWeightReturn_sixNode_deleted hzero
  have hfr : sixNodeFaceRestriction alpha (threeStepWeightReturn lam w) = wr := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  have hfrNext : sixNodeFaceRestriction alpha
      (threeStepWeightMap lam (threeStepWeightReturn lam w)) = threeStepWeightMap mu wr := by
    funext i
    rw [show sixNodeFaceRestriction alpha _ i =
      threeStepWeightMap lam (threeStepWeightReturn lam w) (alpha.succAbove i) by rfl,
      threeStepWeightMap_sixNode_face hzr, hfr]
  have hzrNext := threeStepWeightMap_sixNode_deleted (lam := lam) hzr
  have hHr := fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwr
  have hnext : ∀ i, 0 < threeStepWeightMap mu wr i := fun i ↦
    threeStepWeightMap_pos (hwr i) (hevalr i) hHr
  have hdegree : (sixNodeExplicitFactorNormal lam (threeStepWeightReturn lam w)).natDegree ≤ 1 := by
    apply sixNodeExplicitFactorNormal_natDegree_le_one_of_regular hlam
    · rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzr, hfr]
      exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwr
    · rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzr, hfr]
      exact hHr.ne'
    · rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzrNext, hfrNext]
      exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hnext
    · rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzrNext, hfrNext]
      exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hnext).ne'
  have hnormal := sixNodeExplicitFactorNormal_face_eval_pivot_eq_continuedCurrent
    hlam hzero hw heval (by
      rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw]
      exact horder.ne.symm)
  rw [← fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw] at hnormal
  cases upper
  · have hroots := sixNodeWeightFaceCoefficient_face_roots_of_lowerDeleted hlam hzero hw horder
    refine ⟨sixNodeOneFaceLowerFaceCoefficientRawSource_face_eq_fiveNodeIncrement p hlam hzero hw hwr
      horder horderr hdegree, ?_⟩
    change (sixNodeExplicitFactorNormal lam w).eval
      (sixNodeUpperRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) = _
    rw [hroots.2]
    exact hnormal
  · have hroots := sixNodeWeightFaceCoefficient_face_roots_of_upperDeleted hlam hzero hw horder
    refine ⟨sixNodeOneFaceUpperFaceCoefficientRawSource_face_eq_fiveNodeIncrement p hlam hzero hw hwr
      horder horderr hdegree, ?_⟩
    change (sixNodeExplicitFactorNormal lam w).eval
      (sixNodeLowerRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) = _
    rw [hroots.1]
    exact hnormal

def sixNodeOneFaceFiveWeight (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (v : sixNodeOneFaceRetainedTangent alpha) : Fin 5 → ℝ :=
  sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot (v, 0))

theorem contDiff_sixNodeOneFaceFiveWeight
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    ContDiff ℝ ⊤ (sixNodeOneFaceFiveWeight base alpha pivot) := by
  have hw := (contDiff_sixNodeOneFaceWeight base alpha pivot).comp
    (show ContDiff ℝ ⊤ (fun v : sixNodeOneFaceRetainedTangent alpha ↦ (v, (0 : ℝ))) by
      fun_prop)
  rw [contDiff_pi]
  intro i
  exact (contDiff_apply ℝ (fun _ ↦ ℝ) (alpha.succAbove i)).comp hw

@[simp]
theorem sixNodeOneFaceFiveWeight_zero (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    sixNodeOneFaceFiveWeight base alpha pivot 0 = sixNodeFaceRestriction alpha base := by
  unfold sixNodeOneFaceFiveWeight
  rw [show ((0 : sixNodeOneFaceRetainedTangent alpha), (0 : ℝ)) =
    sixNodeOneFaceWeightChartOrigin alpha by rfl, sixNodeOneFaceWeight_origin]

/-- The exact face equations hold on one common neighbourhood, with all
five-node regularity and orientation conditions retained there. -/
theorem eventually_sixNodeOneFaceCoefficient_faceEquations
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hw0 : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha base i)
    (heval0 : ∀ i : Fin 5, threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hreturn0 : threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) = sixNodeFaceRestriction alpha base)
    (horder0 : fiveNodeFaceCoefficientPivotOrder upper (lam alpha)
      (fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha base))) :
    let W := sixNodeOneFaceFiveWeight base alpha pivot
    let mu := sixNodeFaceSpectrum alpha lam
    ∀ᶠ v in nhds (0 : sixNodeOneFaceRetainedTangent alpha),
      (∀ i, 0 < W v i) ∧
      (∀ i, threeStepWeightEval mu (W v) (mu i) ≠ 0) ∧
      fiveNodeFaceCoefficientPivotOrder upper (lam alpha) (fiveNodeCurrentRecoveryPivot mu (W v)) ∧
      sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot (v, 0) =
        fiveNodeContinuedTransverseQ mu (lam alpha) (threeStepWeightReturn mu (W v)) -
          fiveNodeContinuedTransverseQ mu (lam alpha) (W v) ∧
      sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot (v, 0) =
        fiveNodeContinuedFactorNormalAtCurrentPivot mu (lam alpha) (W v) := by
  dsimp only
  let W := sixNodeOneFaceFiveWeight base alpha pivot
  let mu := sixNodeFaceSpectrum alpha lam
  let w0 := sixNodeFaceRestriction alpha base
  let R := threeStepWeightReturn mu
  have hmu : Function.Injective mu := sixNodeFaceSpectrum_injective hlam alpha
  have hdet := finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw0
  have hH := fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw0
  have hnext : ∀ i, 0 < threeStepWeightMap mu w0 i := fun i ↦
    threeStepWeightMap_pos (hw0 i) (heval0 i) hH
  have hdetNext := finiteMomentGram_three_det_ne_zero_of_positive_five hmu hnext
  have hHNext := fiveNode_threeStepWeightEnergy_pos_of_positive hmu hnext
  have hR : ContinuousAt R w0 :=
    (contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetNext hHNext.ne').continuousAt
  have hW : Tendsto W (nhds 0) (nhds w0) := by
    simpa only [W, w0, sixNodeOneFaceFiveWeight_zero] using
      (contDiff_sixNodeOneFaceFiveWeight base alpha pivot).continuous.continuousAt.tendsto
        (x := (0 : sixNodeOneFaceRetainedTangent alpha))
  have hRW : Tendsto (fun v ↦ R (W v)) (nhds 0) (nhds w0) := by
    simpa only [R, mu, w0, hreturn0, Function.comp_def] using hR.tendsto.comp hW
  have hpos : ∀ᶠ w : Fin 5 → ℝ in nhds w0, ∀ i, 0 < w i := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt (eventually_gt_nhds (hw0 i))
  have heval : ∀ᶠ w : Fin 5 → ℝ in nhds w0,
      ∀ i, threeStepWeightEval mu w (mu i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (contDiffAt_threeStepWeightEval mu hdet (mu i)).continuousAt
      (eventually_ne_nhds (heval0 i))
  have horder : ∀ᶠ w : Fin 5 → ℝ in nhds w0,
      fiveNodeFaceCoefficientPivotOrder upper (lam alpha) (fiveNodeCurrentRecoveryPivot mu w) := by
    have hc := (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne').continuousAt
    cases upper
    · exact hc (eventually_gt_nhds horder0)
    · exact hc (eventually_lt_nhds horder0)
  filter_upwards [hW.eventually hpos, hRW.eventually hpos, hW.eventually heval,
    hRW.eventually heval, hW.eventually horder, hRW.eventually horder] with
      v hv hrv he hevReturn ho hor
  have hzero : sixNodeOneFaceWeight base alpha pivot (v, 0) alpha = 0 := by
    rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap]
    norm_num
  exact ⟨hv, he, ho, sixNodeOneFaceCoefficient_faceEquations_of_positive upper (v, 0)
    hlam hzero hv he hrv hevReturn ho hor⟩

/-- Complete value and derivative cancellation on the positive one-face
fixed stratum.  The statement treats both deleted-root orientations. -/
theorem eventually_sixNodeOneFaceCoefficientDeletedSource_zeroJets_on_face
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hw0 : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha base i)
    (heval0 : ∀ i : Fin 5, threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hreturn0 : threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) = sixNodeFaceRestriction alpha base)
    (horder0 : fiveNodeFaceCoefficientPivotOrder upper (lam alpha)
      (fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha base)))
    (hsource : AnalyticAt ℝ (sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot) 0) :
    ∀ᶠ p in nhds (0 : SixNodeOneFaceWeightChartSpace alpha), p.2 = 0 →
      sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p = 0 →
      sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p = 0 ∧
        HasFDerivAt (sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot)
          (0 : SixNodeOneFaceWeightChartSpace alpha →L[ℝ] ℝ) p := by
  let W := sixNodeOneFaceFiveWeight base alpha pivot
  let mu := sixNodeFaceSpectrum alpha lam
  let f := sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot
  let a := sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot
  let rhs := fun v ↦ fiveNodeContinuedTransverseQ mu (lam alpha)
      (threeStepWeightReturn mu (W v)) - fiveNodeContinuedTransverseQ mu (lam alpha) (W v)
  have hlocal := eventually_sixNodeOneFaceCoefficient_faceEquations upper
    hlam hap hbaseAlpha hw0 heval0 hreturn0 horder0
  obtain ⟨S, hSsub, hSopen, hS0⟩ := mem_nhds_iff.mp hlocal
  have hproj : Tendsto (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1)
      (nhds 0) (nhds (0 : sixNodeOneFaceRetainedTangent alpha)) := continuousAt_fst
  filter_upwards [hproj.eventually (hSopen.mem_nhds hS0), hsource.eventually_analyticAt] with
    p hp hfp
  intro hp0 hap0
  obtain ⟨v, x⟩ := p
  change x = 0 at hp0
  subst x
  obtain ⟨hv, he, ho, hfv, hav⟩ := hSsub hp
  have hnormal : fiveNodeContinuedFactorNormalAtCurrentPivot mu (lam alpha) (W v) = 0 :=
    hav.symm.trans hap0
  have hmass : ∑ i : Fin 5, W v i = 1 := by
    have hm := sum_sixNodeOneFaceWeight hsum alpha pivot (v, (0 : ℝ))
    rw [sum_fin_six_eq_face_of_eq_zero alpha _ (by
      rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap]; norm_num)] at hm
    exact hm
  have hjet := fiveNodeContinuedTransverseQ_returnIncrement_comp_zeroJet
    (sixNodeFaceSpectrum_injective hlam alpha) (lam alpha)
      ((contDiff_sixNodeOneFaceFiveWeight base alpha pivot).differentiable (by simp) v)
      hv hmass he hnormal ho.ne
  have heq : (fun z ↦ f (z, 0)) =ᶠ[nhds v] rhs := by
    filter_upwards [hSopen.mem_nhds hp] with z hz
    exact (hSsub hz).2.2.2.1
  have hvalue : f (v, 0) = 0 := heq.self_of_nhds.trans hjet.1
  have hderiv : fderiv ℝ (fun z ↦ f (z, 0)) v = 0 := by
    rw [heq.fderiv_eq]
    exact hjet.2
  have hz := value_and_fderiv_zero_of_even_last_of_slice_zeroJet
    hfp.differentiableAt (sixNodeOneFaceCoefficientDeletedSource_even upper lam base alpha pivot)
      hvalue hderiv
  exact ⟨hz.1, hz.2 ▸ hfp.differentiableAt.hasFDerivAt⟩

/-- The positive face data used above follow from the actual regular
six-node fixed equation and its ordered recovery roots. -/
theorem sixNodeOneFaceCoefficient_regular_faceData
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hdeleted : (if upper then sigma else rho) = lam alpha) :
    (∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha base i) ∧
    (∀ i : Fin 5, threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) (sixNodeFaceSpectrum alpha lam i) ≠ 0) ∧
    threeStepWeightReturn (sixNodeFaceSpectrum alpha lam) (sixNodeFaceRestriction alpha base) =
      sixNodeFaceRestriction alpha base ∧
    fiveNodeFaceCoefficientPivotOrder upper (lam alpha)
      (fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha base)) := by
  have hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha base i := fun i ↦
    hbaseRetained (alpha.succAbove i) (Fin.succAbove_ne alpha i)
  have heval : ∀ i : Fin 6, threeStepWeightEval lam base (lam i) ≠ 0 := by
    intro i hi
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed i
    rw [sixNodeCanonicalCubic_eval, sixNodeCanonicalCubic_eval, hi, zero_mul] at hp
    exact henergy hp.symm
  have hevalFace : ∀ i : Fin 5, threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) (sixNodeFaceSpectrum alpha lam i) ≠ 0 := by
    intro i
    have hi := heval (alpha.succAbove i)
    unfold threeStepWeightEval at hi ⊢
    rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hbaseAlpha] at hi
    exact hi
  have hr := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hreturn : threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha base) = sixNodeFaceRestriction alpha base := by
    funext i
    rw [← threeStepWeightReturn_sixNode_face hbaseAlpha i, hr]
    rfl
  have hKface := sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul hlam hbaseAlpha hw
  have hc := congrArg (fun K : ℝ[X] ↦ K.coeff 1) (hK.symm.trans hKface)
  have hsumRoots : rho + sigma =
      fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha base) + lam alpha := by
    simp at hc
    linarith
  refine ⟨hw, hevalFace, hreturn, ?_⟩
  cases upper
  · change rho = lam alpha at hdeleted
    change lam alpha < _
    linarith
  · change sigma = lam alpha at hdeleted
    change _ < lam alpha
    linarith

end

end ProofProject
