module

public import ProofProject.SixNodeOneFaceRegularSquare
public import ProofProject.SixNodeSignedSourceReturnedNormalTransverseProductCoprime

@[expose] public section


/-!
# Coefficients in the one-face chart

At a positive coprime fixed point, a one-face pair-square coefficient is
the corresponding intrinsic root curvature. Unlike the two-face signed
chart, there is no second signed-amplitude weight in this identity. The
endpoint root-gap factor is recovered later by approaching the one-face
boundary through actual fixed-sheet weights.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

/-- Continuity of the direct one-face source along an arbitrary continuous
mass-one family. -/
theorem continuousAt_sixNodeOneFaceSourceOfWeight
    {E : Type*} [TopologicalSpace E]
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {W : E → Fin 6 → ℝ} {x : E}
    (hW : ContinuousAt W x)
    (hWSum : ∀ z, ∑ i : Fin 6, W z i = 1) :
    ContinuousAt
      (fun z ↦ sixNodeOneFaceSourceOfWeight
        base alpha pivot hbaseAlpha hap hbaseSum (W z) (hWSum z)) x := by
  have hraw : ContinuousAt
      (fun z ↦ sixNodeOneFaceRetainedRaw base alpha pivot (W z)) x :=
    (continuous_sixNodeOneFaceRetainedRaw base alpha pivot).continuousAt.comp hW
  have htangent : ContinuousAt
      (fun z ↦ sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hbaseSum (W z) (hWSum z)) x := by
    rw [ContinuousAt, tendsto_subtype_rng]
    exact hraw
  have hcoord : ContinuousAt (fun z ↦ W z alpha) x :=
    (continuous_apply alpha).continuousAt.comp hW
  have hsqrt : ContinuousAt (fun z ↦ Real.sqrt (W z alpha)) x :=
    Real.continuous_sqrt.continuousAt.comp hcoord
  exact htangent.prodMk hsqrt

/-- A continuous lower one-face square coefficient at a positive coprime
fixed point equals the intrinsic pure-upper curvature. -/
theorem lower_oneFace_squareCoefficient_eq_curvature_of_canonicalAt
    {lam base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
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
    {R Q : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hQ : ContinuousAt Q
      (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum))
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum w hwsum),
      sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p =
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p * R p +
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ^ 2 *
            Q p) :
    Q (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum) =
      (sixNodeActualRootCurvatureB
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![0, 1])
          (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval rho := by
  let W : ℝ → Fin 6 → ℝ := sixNodeLowerPureNormalWeightCurve
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  let p : ℝ → SixNodeOneFaceWeightChartSpace alpha := fun s ↦
    sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hbaseSum
      (W s) (sixNodeLowerPureNormalWeightCurve_sum
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma s)
  let F : ℝ → ℝ := fun s ↦
    sixNodeActualMovingLowerRootNormalReturn
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
        rho sigma (s • (![0, 1] : Fin 2 → ℝ))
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
    continuousAt_sixNodeOneFaceSourceOfWeight hbaseAlpha hap hbaseSum
      hWcont (fun s ↦ sixNodeLowerPureNormalWeightCurve_sum
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma s)
  have hpzero : p 0 = sixNodeOneFaceSourceOfWeight
      base alpha pivot hbaseAlpha hap hbaseSum w hwsum := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change sixNodeOneFaceRetainedRaw base alpha pivot (W 0) i =
        sixNodeOneFaceRetainedRaw base alpha pivot w i
      rw [hWzero]
    · change Real.sqrt (W 0 alpha) = Real.sqrt (w alpha)
      rw [hWzero]
  have hpT : Tendsto p (nhds 0) (nhds
      (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum)) := by
    simpa only [hpzero] using hpcont.tendsto
  have hcanonical := hpT.eventually hcanonicalAt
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
  have hfactor : ∀ᶠ s in nhds (0 : ℝ), F s = s ^ 2 * q s := by
    filter_upwards [hWpos, hKevent, hUevent, hcanonical] with
      s hs hKs hUs hcan
    have hmass := sixNodeLowerPureNormalWeightCurve_sum
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma s
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
      hbaseSum hmass (hs alpha).le
    have hlowerRoot : sixNodeOneFaceCurrentLowerRoot
        lam base alpha pivot (p s) = rho := by
      apply sixNodeLowerRootOfCoefficients_eq
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 0 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_zero _ _
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 1 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_one _ _
      · exact hrs
    have hupperRoot : sixNodeOneFaceCurrentUpperRoot
        lam base alpha pivot (p s) = sigma := by
      apply sixNodeUpperRootOfCoefficients_eq
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 0 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_zero _ _
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 1 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_one _ _
      · exact hrs
    have hlower : sixNodeOneFaceCurrentLowerMovingNormal
        lam base alpha pivot (p s) = 0 := by
      unfold sixNodeOneFaceCurrentLowerMovingNormal
      rw [hweight, hlowerRoot, hUs]
      simp [sixNodeAffineFromRootValues]
    have hupper : sixNodeOneFaceCurrentUpperMovingNormal
        lam base alpha pivot (p s) = s := by
      unfold sixNodeOneFaceCurrentUpperMovingNormal
      rw [hweight, hupperRoot, hUs]
      simp [sixNodeAffineFromRootValues]
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr hrs.ne')]
      simp
    have hreturned : sixNodeOneFaceReturnedLowerMovingNormal
        lam base alpha pivot (p s) = F s := by
      unfold sixNodeOneFaceReturnedLowerMovingNormal
      rw [hweight]
      have hreconstruct : sixNodeActualCoordinateWeight
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            (sixNodeRootValueNormalFibre lam w rho sigma
              (s • (![0, 1] : Fin 2 → ℝ))) = W s := by
        rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
        rfl
      exact (sixNodeActualMovingLowerRootNormalReturn_eq_weight
        (lam := lam) (baseWeight := w) (v := W s)
          hlam hw hwsum hfixed hcoprime rho sigma
            (s • (![0, 1] : Fin 2 → ℝ)) hreconstruct).symm
    rw [hreturned, hlower, hupper] at hcan
    simpa only [zero_mul, zero_add, q] using hcan
  have hq : ContinuousAt q 0 := hQ.comp_of_eq hpcont hpzero
  have hcurvature := lower_pureNormal_squareCoefficient_eq_curvature
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime hK hrs
      (a := fun _ ↦ (1 : ℝ)) (q := q) continuousAt_const hq
      (by simpa only [F, q, one_mul] using hfactor)
  simpa [q, hpzero] using hcurvature

/-- A continuous upper one-face square coefficient at a positive coprime
fixed point equals the intrinsic pure-lower curvature. -/
theorem upper_oneFace_squareCoefficient_eq_curvature_of_canonicalAt
    {lam base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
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
    {R Q : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hQ : ContinuousAt Q
      (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum))
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum w hwsum),
      sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p =
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p * R p +
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ^ 2 *
            Q p) :
    Q (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum) =
      (sixNodeActualRootCurvatureB
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![1, 0])
          (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma := by
  let W : ℝ → Fin 6 → ℝ := sixNodeUpperPureNormalWeightCurve
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma
  let p : ℝ → SixNodeOneFaceWeightChartSpace alpha := fun s ↦
    sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hbaseSum
      (W s) (sixNodeUpperPureNormalWeightCurve_sum
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma s)
  let F : ℝ → ℝ := fun s ↦
    sixNodeActualMovingUpperRootNormalReturn
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
        rho sigma (s • (![1, 0] : Fin 2 → ℝ))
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
    continuousAt_sixNodeOneFaceSourceOfWeight hbaseAlpha hap hbaseSum
      hWcont (fun s ↦ sixNodeUpperPureNormalWeightCurve_sum
        (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma s)
  have hpzero : p 0 = sixNodeOneFaceSourceOfWeight
      base alpha pivot hbaseAlpha hap hbaseSum w hwsum := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change sixNodeOneFaceRetainedRaw base alpha pivot (W 0) i =
        sixNodeOneFaceRetainedRaw base alpha pivot w i
      rw [hWzero]
    · change Real.sqrt (W 0 alpha) = Real.sqrt (w alpha)
      rw [hWzero]
  have hpT : Tendsto p (nhds 0) (nhds
      (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum)) := by
    simpa only [hpzero] using hpcont.tendsto
  have hcanonical := hpT.eventually hcanonicalAt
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
  have hfactor : ∀ᶠ s in nhds (0 : ℝ), F s = s ^ 2 * q s := by
    filter_upwards [hWpos, hKevent, hUevent, hcanonical] with
      s hs hKs hUs hcan
    have hmass := sixNodeUpperPureNormalWeightCurve_sum
      (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime rho sigma s
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
      hbaseSum hmass (hs alpha).le
    have hlowerRoot : sixNodeOneFaceCurrentLowerRoot
        lam base alpha pivot (p s) = rho := by
      apply sixNodeLowerRootOfCoefficients_eq
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 0 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_zero _ _
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 1 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_one _ _
      · exact hrs
    have hupperRoot : sixNodeOneFaceCurrentUpperRoot
        lam base alpha pivot (p s) = sigma := by
      apply sixNodeUpperRootOfCoefficients_eq
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 0 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_zero _ _
      · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot (p s))).coeff 1 = _
        rw [hweight, hKs]
        exact sixNode_factoredMonicQuadratic_coeff_one _ _
      · exact hrs
    have hlower : sixNodeOneFaceCurrentLowerMovingNormal
        lam base alpha pivot (p s) = s := by
      unfold sixNodeOneFaceCurrentLowerMovingNormal
      rw [hweight, hlowerRoot, hUs]
      simp [sixNodeAffineFromRootValues]
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr hrs.ne)]
      simp
    have hupper : sixNodeOneFaceCurrentUpperMovingNormal
        lam base alpha pivot (p s) = 0 := by
      unfold sixNodeOneFaceCurrentUpperMovingNormal
      rw [hweight, hupperRoot, hUs]
      simp [sixNodeAffineFromRootValues]
    have hreturned : sixNodeOneFaceReturnedUpperMovingNormal
        lam base alpha pivot (p s) = F s := by
      unfold sixNodeOneFaceReturnedUpperMovingNormal
      rw [hweight]
      have hreconstruct : sixNodeActualCoordinateWeight
          (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime
            (sixNodeRootValueNormalFibre lam w rho sigma
              (s • (![1, 0] : Fin 2 → ℝ))) = W s := by
        rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
        rfl
      exact (sixNodeActualMovingUpperRootNormalReturn_eq_weight
        (lam := lam) (baseWeight := w) (v := W s)
          hlam hw hwsum hfixed hcoprime rho sigma
            (s • (![1, 0] : Fin 2 → ℝ)) hreconstruct).symm
    rw [hreturned, hupper, hlower] at hcan
    simpa only [zero_mul, zero_add, q] using hcan
  have hq : ContinuousAt q 0 := hQ.comp_of_eq hpcont hpzero
  have hcurvature := upper_pureNormal_squareCoefficient_eq_curvature
    (lam := lam) (w := w) hlam hw hwsum hfixed hcoprime hK hrs
      (a := fun _ ↦ (1 : ℝ)) (q := q) continuousAt_const hq
      (by simpa only [F, q, one_mul] using hfactor)
  simpa [q, hpzero] using hcurvature

/-- Interior transverse product identities in the one-face chart: the lower square coefficient is
the upper root-gap weight times the endpoint-regular scalar coefficient. -/
theorem lower_oneFace_squareCoefficient_eq_upperGap_mul_regularized
    {lam base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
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
    {R Q : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hQ : ContinuousAt Q
      (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum))
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum w hwsum),
      sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p =
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p * R p +
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ^ 2 *
            Q p) :
    Q (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum) =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam w)
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
            (threeStepWeightEnergy lam w) rho sigma := by
  let P := sixNodeCanonicalCubic lam w
  let Qc := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  let q₀ := Q (sixNodeOneFaceSourceOfWeight base alpha pivot
    hbaseAlpha hap hbaseSum w hwsum)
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
    lower_oneFace_squareCoefficient_eq_curvature_of_canonicalAt
      hord.injective hbaseAlpha hap hbaseSum hw hwsum hfixed hcoprime
        hK hrs hQ hcanonicalAt
  have hcurvature := sixNodeActualRootCurvatureB_secondBasis_eval_rho
    hord.injective hw hwsum hfixed hcoprime hrs.ne hcurv
  have hweighted : q₀ = (sigma - rho)⁻¹ ^ 2 *
      sixNodeFirstRootCurvature P Qc D C rho sigma := by
    exact hcoefficient.trans hcurvature
  have hd : sixNodeUpperRootGapWeight lam sigma ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hroots.2).ne'
  have hregularized :
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
          lam P Qc C rho sigma =
        sixNodeFirstRootCurvature P Qc D C rho sigma /
          ((sigma - rho) ^ 2 *
            sixNodeUpperRootGapWeight lam sigma) := by
    simpa only [D] using
      (sixNodeLowerReturnedNormalRegularizedTransverseCoefficient_eq_curvature_div
        (lam := lam) (P := P) (Q := Qc) (C := C)
          (rho := rho) (sigma := sigma) hC.ne' hd)
  change q₀ = sixNodeUpperRootGapWeight lam sigma * _
  rw [hweighted]
  rw [hregularized]
  field_simp [hrs.ne, hd]

/-- Reflected interior transverse product identities in the one-face chart. -/
theorem upper_oneFace_squareCoefficient_eq_lowerGap_mul_regularized
    {lam base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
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
    {R Q : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hQ : ContinuousAt Q
      (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum))
    (hcanonicalAt : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum w hwsum),
      sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p =
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p * R p +
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ^ 2 *
            Q p) :
    Q (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
        hbaseSum w hwsum) =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam w)
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
            (threeStepWeightEnergy lam w) rho sigma := by
  let P := sixNodeCanonicalCubic lam w
  let Qc := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  let q₀ := Q (sixNodeOneFaceSourceOfWeight base alpha pivot
    hbaseAlpha hap hbaseSum w hwsum)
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
    upper_oneFace_squareCoefficient_eq_curvature_of_canonicalAt
      hord.injective hbaseAlpha hap hbaseSum hw hwsum hfixed hcoprime
        hK hrs hQ hcanonicalAt
  have hcurvature := sixNodeActualRootCurvatureB_firstBasis_eval_sigma
    hord.injective hw hwsum hfixed hcoprime hrs.ne hcurv
  have hweighted : q₀ = (rho - sigma)⁻¹ ^ 2 *
      sixNodeSecondRootCurvature P Qc D C rho sigma := by
    exact hcoefficient.trans hcurvature
  have hd : sixNodeLowerRootGapWeight lam rho ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hroots.1).ne'
  have hregularized :
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
          lam P Qc C rho sigma =
        sixNodeSecondRootCurvature P Qc D C rho sigma /
          ((sigma - rho) ^ 2 *
            sixNodeLowerRootGapWeight lam rho) := by
    simpa only [D] using
      (sixNodeUpperReturnedNormalRegularizedTransverseCoefficient_eq_curvature_div
        (lam := lam) (P := P) (Q := Qc) (C := C)
          (rho := rho) (sigma := sigma) hC.ne' hd)
  change q₀ = sixNodeLowerRootGapWeight lam rho * _
  rw [hweighted, hregularized,
    show (sigma - rho) ^ 2 = (rho - sigma) ^ 2 by ring, ← div_div, inv_pow]
  rw [mul_comm (sixNodeLowerRootGapWeight lam rho), div_mul_cancel₀ _ hd, div_eq_mul_inv]
  ring

end

end ProofProject
