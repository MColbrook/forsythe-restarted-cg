module

public import ProofProject.RestartFourCurrentParametricLogRemainders
public import ProofProject.RestartFourCurrentParametricExternalMultiplierJet

@[expose] public section


/-!
# The moving-parameter logarithmic multiplier remainder

The logarithmic external coordinates are singular on the zero-mass face.
We therefore factor the return in physical mass, take the logarithm
of its analytic multiplier, and only then restrict to the positive weighted
scaling germ.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Polynomial Set
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)

set_option maxHeartbeats 8000000

/-- The current scalar chart sends every point of the nearby fixed sheet to
the embedded `P` weight whenever that coefficient point lies in the
selected joint source. -/
theorem restartFourCurrentIntrinsicScalarChartToWeight_fixedSheet_of_source
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source) :
    restartFourCurrentIntrinsicScalarChartToWeight hd q
        (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) =
      restartFourEmbeddedWeightP d q a := by
  let c₀ := restartFourPhaseCoefficientBase a
  have hraw : restartFourCurrentIntrinsicScalarToRawState d q
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) =
        restartFourIntrinsicLeadingEquilibrium d q a := by
    funext i
    fin_cases i <;>
      simp [restartFourCurrentIntrinsicScalarToRawState,
        restartFourAffineFixedSheetState,
        restartFourIntrinsicLeadingEquilibrium,
        restartFourIntrinsicStateOfPhaseExternal,
        restartFourPhaseIntrinsicBase]
  have hphase : restartFourIntrinsicPhaseState
      (restartFourIntrinsicLeadingEquilibrium d q a) =
        restartFourPhaseCoordinateMap d q c₀ := by
    simp only [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicPhaseState_stateOfPhaseExternal]
    change restartFourPhaseIntrinsicBase d q a =
      restartFourPhaseCoordinateMap d q c₀
    simpa only [c₀, restartFourPhaseIntrinsicBase] using
      (restartFourPhaseCoordinateMap_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ).symm
  have hinverse : restartFourCurrentPhaseCoordinateInverse hd q
      (restartFourIntrinsicPhaseState
        (restartFourIntrinsicLeadingEquilibrium d q a)) = c₀ := by
    rw [hphase]
    exact restartFourCurrentPhaseCoordinateInverse_left_inv_of_source hd hsource
  unfold restartFourCurrentIntrinsicScalarChartToWeight
  rw [hraw, restartFourCurrentIntrinsicChartToWeight_zeroExternal hd]
  · rw [hinverse]
    change restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q c₀) =
      restartFourEmbedCoreWeight (restartFourWeightP d q a)
    congr 1
    change restartFourPhaseCoefficientWeight d q c₀.1
          (generalMonicPolynomial 4 c₀.2) = restartFourWeightP d q a
    rw [show c₀.1 = a by rfl,
      show generalMonicPolynomial 4 c₀.2 = restartFourP by
        simpa only [c₀] using restartFourPhaseCoefficientBase_polynomial a]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  · simp [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal]
  · simp [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal]

/-- The analytic physical multiplier equals one at every regular point of
the moving fixed sheet. -/
theorem restartFourCurrentPhysicalExternalMultiplier_fixedSheet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} (h : Fin 2)
    (hq : q ∈ restartFourQInterval)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hregular : RestartFourPhaseTwoStepRegularData d
      (q, restartFourPhaseCoefficientBase a)) :
    restartFourCurrentPhysicalExternalMultiplier d hd q
        (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) h = 1 := by
  let c₀ := restartFourPhaseCoefficientBase a
  have hw : restartFourPhaseCoefficientChartToWeight d q c₀ =
      restartFourWeightP d q a := by
    change restartFourPhaseCoefficientWeight d q c₀.1
      (generalMonicPolynomial 4 c₀.2) = restartFourWeightP d q a
    rw [show c₀.1 = a by rfl,
      show generalMonicPolynomial 4 c₀.2 = restartFourP by
        simpa only [c₀] using restartFourPhaseCoefficientBase_polynomial a]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  unfold restartFourCurrentPhysicalExternalMultiplier
  rw [restartFourCurrentIntrinsicScalarChartToWeight_fixedSheet_of_source
    hd hq hfactor hcore hdetQ hsource]
  change degreeFourNormalizedTwoStepMultiplier
      (restartFourSelectedSpectrum d q)
      (restartFourEmbedCoreWeight (restartFourWeightP d q a))
      (restartFourSelectedExternalIndex h) = 1
  rw [← hw]
  rw [degreeFourNormalizedTwoStepMultiplier_embedCoefficientWeight h hregular]
  exact restartFourPhaseNormalizedExternalMultiplier_base h hplus hfactor
    hcore hdetQ

/-- Transport of the multiplier jet at an arbitrary point of the
nearby fixed sheet. All hypotheses are open regular-locus data, so the
statement can be applied uniformly after shrinking the parameter collar. -/
theorem fderiv_restartFourCurrentPhysicalExternalMultiplier_fixedSheet_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} (h : Fin 2)
    (hq : q ∈ restartFourQInterval)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hxa : restartFourExternalRoot d q h ≠ a)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hopen : ∀ᶠ qc in nhds (q, restartFourPhaseCoefficientBase a),
      RestartFourPhaseOpenTripleData d qc)
    (hanalytic : AnalyticAt ℝ
      (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd q z h)
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a))
    (u deltaC deltaH0 deltaH1 : ℝ) :
    (fderiv ℝ (fun z ↦
      restartFourCurrentPhysicalExternalMultiplier d hd q z h)
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a))
        ![0, u, deltaC, deltaH0, deltaH1, 0, 0] =
      restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1] := by
  let c₀ := restartFourPhaseCoefficientBase a
  let target : RestartFourPhaseCoefficientState :=
    (0, ![u, deltaC, deltaH0, deltaH1])
  let L := restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ
  let v : RestartFourPhaseCoefficientState := L.symm target
  have hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v =
      target := by
    rw [← restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
      hq hfactor hcore hdetQ]
    simp [L, v]
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let phaseCurve : ℝ → RestartFourPhaseCoefficientState :=
    restartFourPhaseCoordinateMap d q ∘ line
  let scalarCurve : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0])
  let base := restartFourAffineFixedSheetState (restartFourCriticalB d q) a
  let direction : RestartFourState :=
    ![0, u, deltaC, deltaH0, deltaH1, 0, 0]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hlineZero : line 0 = c₀ := by simp [line]
  have hphase : HasDerivAt phaseCurve target 0 := by
    have ht := (restartFourPhaseCoordinateMap_analyticAt_base
      hfactor hcore hdetQ).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    rw [hv] at ht
    simpa only [phaseCurve] using ht
  have hpacked := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
    hphase (by rfl)
  have hscalar : HasDerivAt scalarCurve direction 0 := by
    have ht := hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      (d := d) (q := q) hpacked (by rfl)
    convert ht using 1
    ext i
    fin_cases i <;> simp [direction, target]
  have hphaseBase : restartFourPhaseCoordinateMap d q c₀ =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa only [c₀] using restartFourPhaseCoordinateMap_base
      (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hscalarZero : scalarCurve 0 = base := by
    funext i
    fin_cases i <;>
      simp [scalarCurve, phaseCurve, line, c₀, base,
        restartFourAffineFixedSheetState,
        restartFourCurrentIntrinsicRawToScalarState,
        restartFourIntrinsicStateOfPhaseExternal, hphaseBase]
  have hinverse :=
    restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
      hd hsource v
  have hpairTendsto : Tendsto (fun s ↦ (q, line s)) (nhds (0 : ℝ))
      (nhds (q, c₀)) := by
    simpa only [hlineZero] using
      (continuousAt_const.prodMk hline.continuousAt).tendsto
  have hopenLine : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, line s) :=
    hpairTendsto.eventually hopen
  have heq :
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd q
        (scalarCurve s) h) =ᶠ[nhds 0]
      fun s ↦ restartFourPhaseNormalizedExternalMultiplier d q h (line s) := by
    filter_upwards [hinverse, hopenLine] with s hs hregular
    have hraw : restartFourCurrentIntrinsicScalarToRawState d q
        (scalarCurve s) =
      restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0] := by
      simp [scalarCurve]
    have hphaseState : restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q (scalarCurve s)) =
      restartFourPhaseCoordinateMap d q (line s) := by
      rw [hraw, restartFourIntrinsicPhaseState_stateOfPhaseExternal]
      rfl
    have hweight : restartFourCurrentIntrinsicScalarChartToWeight hd q
        (scalarCurve s) =
      restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q (line s)) := by
      unfold restartFourCurrentIntrinsicScalarChartToWeight
      rw [restartFourCurrentIntrinsicChartToWeight_zeroExternal hd]
      · rw [hphaseState, hs]
      · rw [hraw]
        rfl
      · rw [hraw]
        rfl
    unfold restartFourCurrentPhysicalExternalMultiplier
    rw [hweight]
    exact degreeFourNormalizedTwoStepMultiplier_embedCoefficientWeight
      h (hregular.twoStepRegular hd)
  have hexplicit :=
    hasDerivAt_restartFourPhaseNormalizedExternalMultiplier_of_phaseJet
      hq hplus hfactor hcore hdetP hdetQ hroot hroot_ne hxa hv
  have hactualExplicit : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd q
        (scalarCurve s) h)
      (restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1]) 0 :=
    hexplicit.congr_of_eventuallyEq heq
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd q
        (scalarCurve s) h)
      ((fderiv ℝ (fun z ↦
        restartFourCurrentPhysicalExternalMultiplier d hd q z h)
          base) direction) 0 :=
    hanalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hscalar hscalarZero.symm
  have hunique := hchain.unique hactualExplicit
  simpa only [base, direction] using hunique

/-- The phase-coordinate multiplier appearing in the fixed-sheet logarithmic
defect has the same moving-parameter core jet. -/
theorem fderiv_restartFourCurrentScalarExternalMultiplierAt_fixedSheet_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} (h : Fin 2)
    (hq : q ∈ restartFourQInterval)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hxa : restartFourExternalRoot d q h ≠ a)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hanalytic : AnalyticAt ℝ
      (restartFourCurrentScalarExternalMultiplierAt d hd q h)
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a))
    (u deltaC deltaH0 deltaH1 : ℝ) :
    (fderiv ℝ (restartFourCurrentScalarExternalMultiplierAt d hd q h)
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a))
        ![0, u, deltaC, deltaH0, deltaH1, 0, 0] =
      restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1] := by
  let c₀ := restartFourPhaseCoefficientBase a
  let target : RestartFourPhaseCoefficientState :=
    (0, ![u, deltaC, deltaH0, deltaH1])
  let L := restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ
  let v : RestartFourPhaseCoefficientState := L.symm target
  have hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v =
      target := by
    rw [← restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
      hq hfactor hcore hdetQ]
    simp [L, v]
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let phaseCurve : ℝ → RestartFourPhaseCoefficientState :=
    restartFourPhaseCoordinateMap d q ∘ line
  let scalarCurve : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0])
  let base := restartFourAffineFixedSheetState (restartFourCriticalB d q) a
  let direction : RestartFourState :=
    ![0, u, deltaC, deltaH0, deltaH1, 0, 0]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hlineZero : line 0 = c₀ := by simp [line]
  have hphase : HasDerivAt phaseCurve target 0 := by
    have ht := (restartFourPhaseCoordinateMap_analyticAt_base
      hfactor hcore hdetQ).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    rw [hv] at ht
    simpa only [phaseCurve] using ht
  have hpacked := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
    hphase (by rfl)
  have hscalar : HasDerivAt scalarCurve direction 0 := by
    have ht := hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      (d := d) (q := q) hpacked (by rfl)
    convert ht using 1
    ext i
    fin_cases i <;> simp [direction, target]
  have hphaseBase : restartFourPhaseCoordinateMap d q c₀ =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa only [c₀] using restartFourPhaseCoordinateMap_base
      (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hscalarZero : scalarCurve 0 = base := by
    funext i
    fin_cases i <;>
      simp [scalarCurve, phaseCurve, line, c₀, base,
        restartFourAffineFixedSheetState,
        restartFourCurrentIntrinsicRawToScalarState,
        restartFourIntrinsicStateOfPhaseExternal, hphaseBase]
  have hinverse :=
    restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
      hd hsource v
  have heq :
      (fun s ↦ restartFourCurrentScalarExternalMultiplierAt d hd q h
        (scalarCurve s)) =ᶠ[nhds 0]
      fun s ↦ restartFourPhaseExternalMultiplier d q h (line s) := by
    filter_upwards [hinverse] with s hs
    have hraw : restartFourCurrentIntrinsicScalarToRawState d q
        (scalarCurve s) =
      restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0] := by
      simp [scalarCurve]
    have hphaseState : restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q (scalarCurve s)) =
      restartFourPhaseCoordinateMap d q (line s) := by
      rw [hraw, restartFourIntrinsicPhaseState_stateOfPhaseExternal]
      rfl
    unfold restartFourCurrentScalarExternalMultiplierAt
    rw [hphaseState, hs]
  have hexplicit := hasDerivAt_restartFourPhaseExternalMultiplier_of_phaseJet
    hq hplus hfactor hcore hdetQ hxa hv
  have hactualExplicit : HasDerivAt
      (fun s ↦ restartFourCurrentScalarExternalMultiplierAt d hd q h
        (scalarCurve s))
      (restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1]) 0 :=
    hexplicit.congr_of_eventuallyEq heq
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentScalarExternalMultiplierAt d hd q h
        (scalarCurve s))
      ((fderiv ℝ (restartFourCurrentScalarExternalMultiplierAt d hd q h)
          base) direction) 0 :=
    hanalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hscalar hscalarZero.symm
  have hunique := hchain.unique hactualExplicit
  simpa only [base, direction] using hunique

/-- Fixed-parameter analyticity of the phase multiplier at an arbitrary
moving fixed-sheet point, obtained from the selected joint inverse. -/
theorem restartFourCurrentScalarExternalMultiplierAt_fixedSheet_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} (h : Fin 2)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hinverseAnalytic : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qc.1 qc.2)
      (q, restartFourPhaseCoordinateMap d q
        (restartFourPhaseCoefficientBase a))) :
    AnalyticAt ℝ (restartFourCurrentScalarExternalMultiplierAt d hd q h)
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let z₀ := restartFourAffineFixedSheetState (restartFourCriticalB d q) a
  let phaseState : RestartFourState → RestartFourPhaseCoefficientState :=
    fun z ↦ restartFourIntrinsicPhaseState
      (restartFourCurrentIntrinsicScalarToRawState d q z)
  let joint : RestartFourState → RestartFourParameterCoefficientState :=
    fun z ↦ (q, phaseState z)
  let coeff : RestartFourState → RestartFourPhaseCoefficientState :=
    fun z ↦ restartFourCurrentPhaseCoordinateInverse hd q (phaseState z)
  have hphaseState : AnalyticAt ℝ phaseState z₀ := by
    apply AnalyticAt.prod
    · exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 7)).analyticAt z₀)
    · apply AnalyticAt.pi
      intro i
      fin_cases i
      · exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 7)).analyticAt z₀)
      · exact analyticAt_const.add
          ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 7)).analyticAt z₀)
          |>.sub analyticAt_const
      · exact analyticAt_const.add
          ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 7)).analyticAt z₀)
          |>.sub analyticAt_const
      · exact analyticAt_const.add
          ((ContinuousLinearMap.proj (R := ℝ) (4 : Fin 7)).analyticAt z₀)
          |>.sub analyticAt_const
  have hjoint : AnalyticAt ℝ joint z₀ :=
    analyticAt_const.prod hphaseState
  have hjointBase : joint z₀ =
      (q, restartFourPhaseCoordinateMap d q c₀) := by
    apply Prod.ext
    · rfl
    · change phaseState z₀ = restartFourPhaseCoordinateMap d q c₀
      simp only [phaseState, z₀]
      have hraw : restartFourCurrentIntrinsicScalarToRawState d q z₀ =
          restartFourIntrinsicLeadingEquilibrium d q a := by
        funext i
        fin_cases i <;>
          simp [z₀, restartFourCurrentIntrinsicScalarToRawState,
            restartFourAffineFixedSheetState,
            restartFourIntrinsicLeadingEquilibrium,
            restartFourIntrinsicStateOfPhaseExternal,
            restartFourPhaseIntrinsicBase]
      rw [hraw]
      simp only [restartFourIntrinsicLeadingEquilibrium,
        restartFourIntrinsicPhaseState_stateOfPhaseExternal]
      simpa only [c₀, restartFourPhaseIntrinsicBase] using
        (restartFourPhaseCoordinateMap_base
          (d := d) (q := q) (a := a) hfactor hcore hdetQ).symm
  have hcoeff : AnalyticAt ℝ coeff z₀ := by
    change AnalyticAt ℝ
      ((fun qc : RestartFourParameterCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qc.1 qc.2) ∘ joint) z₀
    exact hinverseAnalytic.comp_of_eq hjoint hjointBase
  have hcoeffBase : coeff z₀ = c₀ := by
    change restartFourCurrentPhaseCoordinateInverse hd q (phaseState z₀) = c₀
    have hsnd := congrArg Prod.snd hjointBase
    have hsnd' : phaseState z₀ = restartFourPhaseCoordinateMap d q c₀ := by
      simpa only [joint] using hsnd
    rw [hsnd']
    exact restartFourCurrentPhaseCoordinateInverse_left_inv_of_source hd hsource
  have hmultiplier := restartFourPhaseExternalMultiplier_analyticAt_base h
    hfactor hcore hdetQ
  change AnalyticAt ℝ
    ((restartFourPhaseExternalMultiplier d q h) ∘ coeff) z₀
  exact hmultiplier.comp_of_eq hcoeff hcoeffBase

/-- The phase multiplier used in the fixed-sheet defect is one at every
regular moving fixed-sheet point. -/
theorem restartFourCurrentScalarExternalMultiplierAt_fixedSheet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} (h : Fin 2)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source) :
    restartFourCurrentScalarExternalMultiplierAt d hd q h
        (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) = 1 := by
  let c₀ := restartFourPhaseCoefficientBase a
  have hraw : restartFourCurrentIntrinsicScalarToRawState d q
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) =
        restartFourIntrinsicLeadingEquilibrium d q a := by
    funext i
    fin_cases i <;>
      simp [restartFourCurrentIntrinsicScalarToRawState,
        restartFourAffineFixedSheetState,
        restartFourIntrinsicLeadingEquilibrium,
        restartFourIntrinsicStateOfPhaseExternal,
        restartFourPhaseIntrinsicBase]
  have hphase : restartFourIntrinsicPhaseState
      (restartFourIntrinsicLeadingEquilibrium d q a) =
        restartFourPhaseCoordinateMap d q c₀ := by
    simp only [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicPhaseState_stateOfPhaseExternal]
    simpa only [c₀, restartFourPhaseIntrinsicBase] using
      (restartFourPhaseCoordinateMap_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ).symm
  unfold restartFourCurrentScalarExternalMultiplierAt
  rw [hraw, hphase,
    restartFourCurrentPhaseCoordinateInverse_left_inv_of_source hd hsource]
  exact restartFourPhaseExternalMultiplier_base h hplus hfactor hcore hdetQ

/-- The physical multiplier is analytic at every point of one nearby moving
fixed-sheet collar. -/
theorem restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      AnalyticAt ℝ
        (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → ℝ × RestartFourState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have hjoint : ∀ᶠ qz in nhds
      (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      AnalyticAt ℝ
        (fun qz : ℝ × RestartFourState ↦
          restartFourCurrentPhysicalExternalMultiplier d hd qz.1 qz.2 h) qz :=
    (restartFourCurrentPhysicalExternalMultiplier_joint_analyticAt hd h
      ).eventually_analyticAt
  filter_upwards [hbase.eventually hjoint] with qa ha
  let insert : RestartFourState → ℝ × RestartFourState :=
    fun z ↦ (qa.1, z)
  have hi : AnalyticAt ℝ insert
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2) :=
    analyticAt_const.prod analyticAt_id
  change AnalyticAt ℝ
    ((fun qz : ℝ × RestartFourState ↦
      restartFourCurrentPhysicalExternalMultiplier d hd qz.1 qz.2 h) ∘
        insert) _
  exact ha.comp_of_eq hi (by
    simp [insert, base, restartFourCurrentQuadraticCoefficientBase])

/-- The selected joint inverse is analytic at the image of every nearby
fixed-sheet coefficient point. -/
theorem restartFourCurrentPhaseCoordinateInverse_fixedSheet_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      AnalyticAt ℝ
        (fun qc : RestartFourParameterCoefficientState ↦
          restartFourCurrentPhaseCoordinateInverse hd qc.1 qc.2)
        (restartFourPhaseCoordinateJointMap d
          (restartFourCurrentFixedSheetCoefficientPoint qa)) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let cp := restartFourCurrentFixedSheetCoefficientPoint
  let target : (ℝ × ℝ) → RestartFourParameterCoefficientState :=
    fun qa ↦ restartFourPhaseCoordinateJointMap d (cp qa)
  have hcp : Tendsto cp (nhds p)
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
    change ContinuousAt restartFourCurrentFixedSheetCoefficientPoint p
    exact restartFourCurrentFixedSheetCoefficientPoint_continuous.continuousAt
  have ht : Tendsto target (nhds p)
      (nhds (restartFourPhaseCoordinateJointMap d
        (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)))) := by
    exact (restartFourPhaseCoordinateJointMap_analyticAt hd).continuousAt.tendsto.comp
      hcp
  have hi : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qc.1 qc.2)
      (restartFourPhaseCoordinateJointMap d
        (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
    let proj : RestartFourParameterCoefficientState →L[ℝ]
        RestartFourPhaseCoefficientState :=
      ContinuousLinearMap.snd ℝ ℝ RestartFourPhaseCoefficientState
    change AnalyticAt ℝ
      (proj ∘ (restartFourPhaseCoordinateJointHomeomorph hd).symm) _
    exact (proj.analyticAt _).comp
      (restartFourPhaseCoordinateJointHomeomorph_symm_analyticAt_base hd)
  simpa only [target, cp] using ht.eventually hi.eventually_analyticAt

/-- The fixed-sheet phase multiplier is analytic throughout the same nearby
two-dimensional collar. -/
theorem restartFourCurrentScalarExternalMultiplierAt_fixedSheet_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      AnalyticAt ℝ
        (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  have hopen := restartFourPhaseOpenTripleData_eventually_fixedSheetGerm hd
  have hsource :=
    restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source hd
  have hinverse :=
    restartFourCurrentPhaseCoordinateInverse_fixedSheet_eventually_analyticAt hd
  filter_upwards [hopen, hsource, hinverse] with qa hopen hsource hinverse
  have hopenAt : RestartFourPhaseOpenTripleData d
      (restartFourCurrentFixedSheetCoefficientPoint qa) := hopen.self_of_nhds
  have hregular : RestartFourPhaseTwoStepRegularData d
      (restartFourCurrentFixedSheetCoefficientPoint qa) :=
    (hopenAt.twoStepRegular hd)
  have hq : qa.1 ∈ restartFourQInterval := hopenAt.parameter_mem
  have hdata := hd.2.2.2.2.2.1 qa.1 hq
  have hcore : Function.Injective (restartFourCoreRoot d qa.1) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightQ d qa.1 qa.2)).det ≠ 0 := by
    have ht := hregular.first.partner_raw_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourPhasePartnerRawWeight d qa.1 qa.2
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase qa.2).2))).det ≠ 0 at ht
    rw [restartFourPhaseCoefficientBase_polynomial,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hdata.2.2.1 hcore] at ht
    exact ht
  exact restartFourCurrentScalarExternalMultiplierAt_fixedSheet_analyticAt
    hd h hdata.2.2.1 hcore hdetQ hsource hinverse

/-- The state used in the fixed-sheet logarithmic defect: the recovery root
is the critical root `alpha(q)`, the normal coordinate and external masses
are zero, and only the three tangent coordinates are displaced. -/
def restartFourCurrentParametricFixedDefectState
    (d : RestartFourAlgebraicData) (q : ℝ)
    (x : RestartFourCoreDisplacement) : RestartFourState :=
  ![d.alpha q, 0,
    restartFourCriticalB d q 0 + x 1,
    restartFourCriticalB d q 1 + x 2,
    restartFourCriticalB d q 2 + x 3,
    0, 0]

@[simp]
theorem restartFourCurrentParametricFixedDefectState_zero
    (d : RestartFourAlgebraicData) (q : ℝ) :
    restartFourCurrentParametricFixedDefectState d q 0 =
      restartFourLeadingEquilibrium d q := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentParametricFixedDefectState,
      restartFourLeadingEquilibrium]

theorem restartFourCurrentParametricFixedDefectState_analyticAt
    (d : RestartFourAlgebraicData) (q : ℝ) :
    AnalyticAt ℝ (restartFourCurrentParametricFixedDefectState d q)
      (0 : RestartFourCoreDisplacement) := by
  apply AnalyticAt.pi
  intro i
  have hcoord (j : Fin 4) : AnalyticAt ℝ
      (fun x : RestartFourCoreDisplacement ↦ x j) 0 := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ proj 0
    exact proj.analyticAt 0
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const.add (hcoord 1)
  · exact analyticAt_const.add (hcoord 2)
  · exact analyticAt_const.add (hcoord 3)
  · exact analyticAt_const
  · exact analyticAt_const

/-- Analytic physical extension of the named logarithmic external
remainder. Its second term is exactly the fixed-sheet defect. -/
def restartFourCurrentPhysicalLogMultiplierRemainder
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (h : Fin 2)
    (w : RestartFourWeightedDisplacement) : ℝ :=
  Real.log (restartFourCurrentPhysicalExternalMultiplier d hd qa.1
      (restartFourCurrentParametricPhysicalState d qa w) h) -
    Real.log (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
      (restartFourCurrentParametricFixedDefectState d qa.1 w.1)) -
    restartFourEll d qa.1 qa.2 h * w.1 0

set_option maxHeartbeats 800000 in
/-- Analyticity of the physical logarithmic remainder from analyticity and
unit base values of its two multipliers. -/
theorem restartFourCurrentPhysicalLogMultiplierRemainder_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (h : Fin 2)
    (hactual : AnalyticAt ℝ
      (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2))
    (hold : AnalyticAt ℝ
      (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
      (restartFourLeadingEquilibrium d qa.1))
    (hactualOne : restartFourCurrentPhysicalExternalMultiplier d hd qa.1
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2) h = 1)
    (holdOne : restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
      (restartFourLeadingEquilibrium d qa.1) = 1) :
    AnalyticAt ℝ
      (restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h)
      (0 : RestartFourWeightedDisplacement) := by
  have hstate : AnalyticAt ℝ
      (restartFourCurrentParametricPhysicalState d qa)
      (0 : RestartFourWeightedDisplacement) := by
    apply AnalyticAt.pi
    intro i
    have hcore (j : Fin 4) : AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.1 j) 0 := by
      let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) j
      change AnalyticAt ℝ (proj ∘ Prod.fst) 0
      exact (proj.analyticAt _).comp analyticAt_fst
    have hext (g : Fin 2) : AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.2 g) 0 := by
      let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) g
      change AnalyticAt ℝ (proj ∘ Prod.snd) 0
      exact (proj.analyticAt _).comp analyticAt_snd
    fin_cases i
    · exact analyticAt_const
    · change AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.1 0) 0
      exact hcore 0
    · change AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦
          restartFourCriticalB d qa.1 0 + w.1 1) 0
      exact analyticAt_const.add (hcore 1)
    · change AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦
          restartFourCriticalB d qa.1 1 + w.1 2) 0
      exact analyticAt_const.add (hcore 2)
    · change AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦
          restartFourCriticalB d qa.1 2 + w.1 3) 0
      exact analyticAt_const.add (hcore 3)
    · change AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.2 0) 0
      exact hext 0
    · change AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.2 1) 0
      exact hext 1
  have hstateZero : restartFourCurrentParametricPhysicalState d qa 0 =
      restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2 :=
    restartFourCurrentParametricPhysicalState_zero d qa
  have hactualComp := hactual.comp_of_eq hstate hstateZero
  have hactualLog : AnalyticAt ℝ
      (fun w : RestartFourWeightedDisplacement ↦
        Real.log (restartFourCurrentPhysicalExternalMultiplier d hd qa.1
          (restartFourCurrentParametricPhysicalState d qa w) h)) 0 := by
    have hcompOne :
        ((fun z ↦ restartFourCurrentPhysicalExternalMultiplier
          d hd qa.1 z h) ∘ restartFourCurrentParametricPhysicalState d qa)
            0 = 1 := by
      rw [Function.comp_apply, hstateZero, hactualOne]
    have ht := (analyticAt_log (show 0 < (1 : ℝ) by norm_num)).comp_of_eq
      hactualComp hcompOne
    simpa only [Function.comp_def] using ht
  have hfixed : AnalyticAt ℝ
      (fun w : RestartFourWeightedDisplacement ↦
        restartFourCurrentParametricFixedDefectState d qa.1 w.1) 0 := by
    have hfst : AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.1) 0 := analyticAt_fst
    have ht := (restartFourCurrentParametricFixedDefectState_analyticAt d qa.1
      ).comp_of_eq hfst (by rfl)
    simpa only [Function.comp_def] using ht
  have hfixedZero : restartFourCurrentParametricFixedDefectState d qa.1
      (0 : RestartFourWeightedDisplacement).1 =
        restartFourLeadingEquilibrium d qa.1 := by simp
  have holdComp := hold.comp_of_eq hfixed hfixedZero
  have holdLog : AnalyticAt ℝ
      (fun w : RestartFourWeightedDisplacement ↦
        Real.log (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
          (restartFourCurrentParametricFixedDefectState d qa.1 w.1))) 0 := by
    have hcompOne :
        ((restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h) ∘
          (fun w : RestartFourWeightedDisplacement ↦
            restartFourCurrentParametricFixedDefectState d qa.1 w.1)) 0 = 1 := by
      rw [Function.comp_apply, hfixedZero, holdOne]
    have ht := (analyticAt_log (show 0 < (1 : ℝ) by norm_num)).comp_of_eq
      holdComp hcompOne
    simpa only [Function.comp_def] using ht
  have hlinear : AnalyticAt ℝ
      (fun w : RestartFourWeightedDisplacement ↦
        restartFourEll d qa.1 qa.2 h * w.1 0) 0 := by
    have hc : AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.1 0) 0 := by
      let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) 0
      change AnalyticAt ℝ (proj ∘ Prod.fst) 0
      exact (proj.analyticAt _).comp analyticAt_fst
    exact analyticAt_const.mul hc
  exact (hactualLog.sub holdLog).sub hlinear

/-- Cancellation of the complete weight-one differential of the physical
logarithmic remainder. -/
theorem restartFourCurrentPhysicalLogMultiplierRemainder_coreFirstZero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (h : Fin 2)
    (hrem : AnalyticAt ℝ
      (restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h)
      (0 : RestartFourWeightedDisplacement))
    (hactual : AnalyticAt ℝ
      (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2))
    (hold : AnalyticAt ℝ
      (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
      (restartFourLeadingEquilibrium d qa.1))
    (hactualOne : restartFourCurrentPhysicalExternalMultiplier d hd qa.1
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2) h = 1)
    (holdOne : restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
      (restartFourLeadingEquilibrium d qa.1) = 1)
    (hactualJet : ∀ u deltaC deltaH0 deltaH1 : ℝ,
      (fderiv ℝ (fun z ↦
        restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2))
          ![0, u, deltaC, deltaH0, deltaH1, 0, 0] =
        restartFourEll d qa.1 qa.2 h * u +
          restartFourDApply d qa.1 h ![deltaC, deltaH0, deltaH1])
    (holdJet : ∀ deltaC deltaH0 deltaH1 : ℝ,
      (fderiv ℝ
        (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
        (restartFourLeadingEquilibrium d qa.1))
          ![0, 0, deltaC, deltaH0, deltaH1, 0, 0] =
        restartFourDApply d qa.1 h ![deltaC, deltaH0, deltaH1]) :
    ∀ x : RestartFourCoreDisplacement,
      (fderiv ℝ
        (restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h) 0)
          (x, 0) = 0 := by
  intro x
  let wline : ℝ → RestartFourWeightedDisplacement :=
    fun s ↦ (s • x, 0)
  let actualState : ℝ → RestartFourState := fun s ↦
    restartFourCurrentParametricPhysicalState d qa (wline s)
  let fixedState : ℝ → RestartFourState := fun s ↦
    restartFourCurrentParametricFixedDefectState d qa.1 (s • x)
  let actualDirection : RestartFourState :=
    ![0, x 0, x 1, x 2, x 3, 0, 0]
  let fixedDirection : RestartFourState :=
    ![0, 0, x 1, x 2, x 3, 0, 0]
  have hwline : HasDerivAt wline (x, 0) 0 := by
    simpa [wline] using
      (((hasDerivAt_id (x := (0 : ℝ))).smul_const x).prodMk
        (hasDerivAt_const (x := (0 : ℝ))
          (0 : RestartFourExternalDisplacement)))
  have hwlineZero : wline 0 = 0 := by simp [wline]
  have hactualState : HasDerivAt actualState actualDirection 0 := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState] using
        (hasDerivAt_const (x := (0 : ℝ)) qa.2)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        (hasDerivAt_id (x := (0 : ℝ))).mul_const (x 0)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 1)).const_add
          (restartFourCriticalB d qa.1 0)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 2)).const_add
          (restartFourCriticalB d qa.1 1)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 3)).const_add
          (restartFourCriticalB d qa.1 2)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  have hactualStateZero : actualState 0 =
      restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2 := by
    funext i
    fin_cases i <;>
      simp [actualState, wline, restartFourCurrentParametricPhysicalState,
        restartFourAffineFixedSheetState]
  have hfixedState : HasDerivAt fixedState fixedDirection 0 := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [fixedState, fixedDirection,
        restartFourCurrentParametricFixedDefectState] using
        (hasDerivAt_const (x := (0 : ℝ)) (d.alpha qa.1))
    · simpa [fixedState, fixedDirection,
        restartFourCurrentParametricFixedDefectState] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    · simpa [fixedState, fixedDirection,
        restartFourCurrentParametricFixedDefectState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 1)).const_add
          (restartFourCriticalB d qa.1 0)
    · simpa [fixedState, fixedDirection,
        restartFourCurrentParametricFixedDefectState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 2)).const_add
          (restartFourCriticalB d qa.1 1)
    · simpa [fixedState, fixedDirection,
        restartFourCurrentParametricFixedDefectState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 3)).const_add
          (restartFourCriticalB d qa.1 2)
    · simpa [fixedState, fixedDirection,
        restartFourCurrentParametricFixedDefectState] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    · simpa [fixedState, fixedDirection,
        restartFourCurrentParametricFixedDefectState] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  have hfixedStateZero : fixedState 0 =
      restartFourLeadingEquilibrium d qa.1 := by
    simp [fixedState]
  have hactualMul : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1
        (actualState s) h)
      (restartFourEll d qa.1 qa.2 h * x 0 +
        restartFourDApply d qa.1 h ![x 1, x 2, x 3]) 0 := by
    have ht := hactual.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hactualState hactualStateZero.symm
    rw [hactualJet (x 0) (x 1) (x 2) (x 3)] at ht
    change HasDerivAt
      ((fun z ↦ restartFourCurrentPhysicalExternalMultiplier
        d hd qa.1 z h) ∘ actualState) _ 0
    simpa only [actualDirection] using ht
  have holdMul : HasDerivAt
      (fun s ↦ restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
        (fixedState s))
      (restartFourDApply d qa.1 h ![x 1, x 2, x 3]) 0 := by
    have ht := hold.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hfixedState hfixedStateZero.symm
    rw [holdJet (x 1) (x 2) (x 3)] at ht
    change HasDerivAt
      ((restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h) ∘
        fixedState) _ 0
    simpa only [fixedDirection] using ht
  have hactualLog : HasDerivAt
      (fun s ↦ Real.log
        (restartFourCurrentPhysicalExternalMultiplier d hd qa.1
          (actualState s) h))
      (restartFourEll d qa.1 qa.2 h * x 0 +
        restartFourDApply d qa.1 h ![x 1, x 2, x 3]) 0 := by
    have ht := hactualMul.log (by
      rw [hactualStateZero, hactualOne]
      norm_num)
    simpa [hactualStateZero, hactualOne] using ht
  have holdLog : HasDerivAt
      (fun s ↦ Real.log
        (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
          (fixedState s)))
      (restartFourDApply d qa.1 h ![x 1, x 2, x 3]) 0 := by
    have ht := holdMul.log (by
      rw [hfixedStateZero, holdOne]
      norm_num)
    simpa [hfixedStateZero, holdOne] using ht
  have hlinear : HasDerivAt
      (fun s : ℝ ↦ restartFourEll d qa.1 qa.2 h * (s * x 0))
      (restartFourEll d qa.1 qa.2 h * x 0) 0 := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 0)).const_mul
        (restartFourEll d qa.1 qa.2 h))
  have hexplicit : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalLogMultiplierRemainder
      d hd qa h (wline s)) 0 0 := by
    have ht := (hactualLog.sub holdLog).sub hlinear
    have hzeroDeriv :
        restartFourEll d qa.1 qa.2 h * x 0 +
            restartFourDApply d qa.1 h ![x 1, x 2, x 3] -
          restartFourDApply d qa.1 h ![x 1, x 2, x 3] -
          restartFourEll d qa.1 qa.2 h * x 0 = 0 := by ring
    have ht' := ht.congr_deriv hzeroDeriv
    change HasDerivAt
      (((fun s : ℝ ↦ Real.log
          (restartFourCurrentPhysicalExternalMultiplier d hd qa.1
            (restartFourCurrentParametricPhysicalState d qa (s • x, 0)) h)) -
        (fun s : ℝ ↦ Real.log
          (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
            (restartFourCurrentParametricFixedDefectState d qa.1 (s • x))))) -
        (fun s : ℝ ↦ restartFourEll d qa.1 qa.2 h * (s * x 0))) 0 0
    simpa only [actualState, fixedState, wline] using ht'
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalLogMultiplierRemainder
        d hd qa h (wline s))
      ((fderiv ℝ
        (restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h) 0)
          (x, 0)) 0 :=
    hrem.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hwline hwlineZero.symm
  exact hchain.unique hexplicit

/-- The analytic multiplier remainder has weighted order two once its two
unit base values and the cancelled core differential are known. -/
theorem restartFourCurrentPhysicalLogMultiplierRemainder_weightedOrder
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (h : Fin 2)
    (hrem : AnalyticAt ℝ
      (restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h)
      (0 : RestartFourWeightedDisplacement))
    (hactualOne : restartFourCurrentPhysicalExternalMultiplier d hd qa.1
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2) h = 1)
    (holdOne : restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h
      (restartFourLeadingEquilibrium d qa.1) = 1)
    (hcore : ∀ x : RestartFourCoreDisplacement,
      (fderiv ℝ
        (restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h) 0)
          (x, 0) = 0)
    (x : RestartFourCoreDisplacement)
    (e : RestartFourExternalDisplacement) :
    (fun t : ℝ ↦ restartFourCurrentPhysicalLogMultiplierRemainder
      d hd qa h (t • x, t ^ 2 • e)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 2) := by
  apply weightedQuadraticAlongScaling_of_coreFirstZero
    (restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h)
    hrem.contDiffAt
  · simp [restartFourCurrentPhysicalLogMultiplierRemainder,
      restartFourCurrentParametricPhysicalState_zero,
      hactualOne, holdOne]
  · exact hcore

/-- Replace the recovery coordinate by the critical fixed-sheet graph while
retaining the spectral parameter. -/
def restartFourCurrentCriticalSheetProjection
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ) : ℝ × ℝ :=
  (qa.1, d.alpha qa.1)

theorem restartFourCurrentCriticalSheetProjection_tendsto
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Tendsto (restartFourCurrentCriticalSheetProjection d)
      (nhds (d.qStar, d.alpha d.qStar))
      (nhds (d.qStar, d.alpha d.qStar)) := by
  have hd' := hd
  obtain ⟨_hminusAnalytic, _hplusAnalytic, halphaAnalytic,
      _hamplitudeAnalytic, _htangentAnalytic, _hall, hqStar,
      _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
      _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩ := hd'
  have ha : ContinuousAt d.alpha d.qStar :=
    (halphaAnalytic d.qStar hqStar).continuousAt
  change Tendsto (fun qa : ℝ × ℝ ↦ (qa.1, d.alpha qa.1)) _ _
  exact continuousAt_fst.tendsto.prodMk_nhds
    (ha.comp (f := fun qa : ℝ × ℝ ↦ qa.1) continuousAt_fst).tendsto

set_option maxHeartbeats 3000000 in
/-- The physical logarithmic multiplier remainder has weighted order two at
every point of one common nearby parameter/recovery collar. -/
theorem restartFourCurrentPhysicalLogMultiplierRemainder_weightedOrder_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ h : Fin 2, ∀ x : RestartFourCoreDisplacement,
        ∀ e : RestartFourExternalDisplacement,
          (fun t : ℝ ↦ restartFourCurrentPhysicalLogMultiplierRemainder
            d hd qa h (t • x, t ^ 2 • e)) =O[nhds 0]
              (fun t : ℝ ↦ t ^ 2) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let critical := restartFourCurrentCriticalSheetProjection d
  have hcritical : Tendsto critical (nhds p) (nhds p) := by
    simpa only [critical, p] using
      restartFourCurrentCriticalSheetProjection_tendsto hd
  have eActualAnalytic : ∀ᶠ qa in nhds p, ∀ h : Fin 2,
      AnalyticAt ℝ
        (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
    rw [Filter.eventually_all]
    intro h
    exact restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_analyticAt
      hd h
  have eOldAnalytic : ∀ᶠ qa in nhds p, ∀ h : Fin 2,
      AnalyticAt ℝ
        (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
    rw [Filter.eventually_all]
    intro h
    exact restartFourCurrentScalarExternalMultiplierAt_fixedSheet_eventually_analyticAt
      hd h
  have eOldCritical : ∀ᶠ qa in nhds p, ∀ h : Fin 2,
      AnalyticAt ℝ
        (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
        (restartFourLeadingEquilibrium d qa.1) := by
    have ht := hcritical.eventually eOldAnalytic
    filter_upwards [ht] with qa hqa
    intro h
    simpa [critical, restartFourCurrentCriticalSheetProjection,
      restartFourLeadingEquilibrium, restartFourAffineFixedSheetState]
      using hqa h
  have eOpen := restartFourPhaseOpenTripleData_eventually_fixedSheetGerm hd
  have eOpenCritical := hcritical.eventually eOpen
  have eSource :=
    restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source hd
  have eSourceCritical := hcritical.eventually eSource
  have eqmem : ∀ᶠ qa in nhds p, qa.1 ∈ restartFourQInterval :=
    continuousAt_fst.tendsto.eventually (by
      simpa only [p] using restartFour_eventually_parameter_mem hd)
  have eamem : ∀ᶠ qa in nhds p, qa.2 ∈ restartFourAlphaInterval := by
    have ht : Tendsto (fun qa : ℝ × ℝ ↦ qa.2) (nhds p)
        (nhds (d.alpha d.qStar)) := continuousAt_snd
    apply Filter.mem_of_superset
      (ht.eventually (isOpen_Ioo.mem_nhds halphaInterior))
    intro qa hqa
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ⟨hqa.1.le, hqa.2.le⟩
  have erootNe := restartFourCoreRoot_ne_fixedSheet_eventually hd
  filter_upwards [eActualAnalytic, eOldCritical, eOpen, eOpenCritical,
      eSource, eSourceCritical, eqmem, eamem, erootNe] with
      qa hactual hold hopen hopenCritical hsource hsourceCritical hq ha hrootNe
  intro h x e
  have hopenAt : RestartFourPhaseOpenTripleData d
      (restartFourCurrentFixedSheetCoefficientPoint qa) := hopen.self_of_nhds
  have hregular : RestartFourPhaseTwoStepRegularData d
      (restartFourCurrentFixedSheetCoefficientPoint qa) :=
    hopenAt.twoStepRegular hd
  have hcriticalEq : critical qa = (qa.1, d.alpha qa.1) := rfl
  have hopenCriticalAt : RestartFourPhaseOpenTripleData d
      (restartFourCurrentFixedSheetCoefficientPoint (critical qa)) :=
    (hopenCritical.self_of_nhds)
  have hregularCritical : RestartFourPhaseTwoStepRegularData d
      (restartFourCurrentFixedSheetCoefficientPoint (critical qa)) :=
    hopenCriticalAt.twoStepRegular hd
  obtain ⟨hminus, hplus, hfactor, halphaMem, _hcriticalEqns,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hd.2.2.2.2.2.1 qa.1 hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d qa.1) :=
    (hminus.1.comp hcoreIndex).injective
  have hweightP : restartFourPhaseCoefficientChartToWeight d qa.1
      (restartFourPhaseCoefficientBase qa.2) =
        restartFourWeightP d qa.1 qa.2 := by
    unfold restartFourPhaseCoefficientChartToWeight
    rw [show (restartFourPhaseCoefficientBase qa.2).1 = qa.2 by rfl,
      show generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase qa.2).2 = restartFourP by
        exact restartFourPhaseCoefficientBase_polynomial qa.2]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := qa.1) (a := qa.2) hfactor hcore).2
  have hdetP : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightP d qa.1 qa.2)).det ≠ 0 := by
    simpa only [restartFourCurrentFixedSheetCoefficientPoint, hweightP] using
      hregular.first.incoming_weight_det_ne
  have hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightQ d qa.1 qa.2)).det ≠ 0 := by
    have ht := hregular.first.partner_raw_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourPhasePartnerRawWeight d qa.1 qa.2
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase qa.2).2))).det ≠ 0 at ht
    rw [restartFourPhaseCoefficientBase_polynomial,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore] at ht
    exact ht
  have hdetQCritical : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightQ d qa.1 (d.alpha qa.1))).det ≠ 0 :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun q' ↦ restartFourCoreRoot d q' i) qa.1 := by
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourCoreIndex i)
    change AnalyticAt ℝ (proj ∘ d.minusRoots) qa.1
    exact (proj.analyticAt _).comp (hd.1 qa.1 hq)
  have hxa : restartFourExternalRoot d qa.1 h ≠ qa.2 :=
    (hdenom qa.2 ha h).1
  have hxaCritical : restartFourExternalRoot d qa.1 h ≠ d.alpha qa.1 :=
    (hdenom (d.alpha qa.1) halphaMem h).1
  have hsourceCritical' :
      (qa.1, restartFourPhaseCoefficientBase (d.alpha qa.1)) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    simpa only [critical, restartFourCurrentCriticalSheetProjection,
      restartFourCurrentFixedSheetCoefficientPoint] using hsourceCritical
  have holdFixed : AnalyticAt ℝ
      (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) (d.alpha qa.1)) := by
    simpa [restartFourLeadingEquilibrium, restartFourAffineFixedSheetState]
      using hold h
  have hactualOne :=
    restartFourCurrentPhysicalExternalMultiplier_fixedSheet hd h hq hplus
      hfactor hcore hdetQ hsource hregular
  have holdOne :=
    restartFourCurrentScalarExternalMultiplierAt_fixedSheet hd h hplus
      hfactor hcore hdetQCritical hsourceCritical'
  have hactualJet (u deltaC deltaH0 deltaH1 : ℝ) :=
    fderiv_restartFourCurrentPhysicalExternalMultiplier_fixedSheet_apply
      hd h hq hplus hfactor hcore hdetP hdetQ hroot hrootNe hxa
      hsource hopen (hactual h) u deltaC deltaH0 deltaH1
  have holdJet (deltaC deltaH0 deltaH1 : ℝ) :=
    fderiv_restartFourCurrentScalarExternalMultiplierAt_fixedSheet_apply
      hd h hq hplus hfactor hcore hdetQCritical hxaCritical
      hsourceCritical' holdFixed 0 deltaC deltaH0 deltaH1
  have holdJet' (deltaC deltaH0 deltaH1 : ℝ) :
      (fderiv ℝ
        (restartFourCurrentScalarExternalMultiplierAt d hd qa.1 h)
        (restartFourLeadingEquilibrium d qa.1))
          ![0, 0, deltaC, deltaH0, deltaH1, 0, 0] =
        restartFourDApply d qa.1 h ![deltaC, deltaH0, deltaH1] := by
    simpa [restartFourLeadingEquilibrium, restartFourAffineFixedSheetState]
      using holdJet deltaC deltaH0 deltaH1
  have hrem := restartFourCurrentPhysicalLogMultiplierRemainder_analyticAt
    hd qa h (hactual h) (hold h) hactualOne holdOne
  have hcoreFirst :=
    restartFourCurrentPhysicalLogMultiplierRemainder_coreFirstZero
      hd qa h hrem (hactual h) (hold h) hactualOne holdOne hactualJet holdJet'
  exact restartFourCurrentPhysicalLogMultiplierRemainder_weightedOrder
    hd qa h hrem hactualOne holdOne hcoreFirst x e

set_option maxHeartbeats 2000000 in
/-- On one joint neighborhood of the certified fixed sheet, every selected
external output coordinate is exactly its input mass times the analytic
physical multiplier. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_external_factor_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qz in nhds
        (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      ∀ h : Fin 2,
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2
            (restartFourScalarExternalIndex h) =
          qz.2 (restartFourScalarExternalIndex h) *
            restartFourCurrentPhysicalExternalMultiplier d hd qz.1 qz.2 h := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let z₀ := restartFourLeadingEquilibrium d q₀
  let p : ℝ × RestartFourState := (q₀, z₀)
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let wQ := restartFourEmbeddedWeightQ d q₀ a₀
  let lam : (ℝ × RestartFourState) → Fin 8 → ℝ := fun qz ↦
    restartFourSelectedSpectrum d qz.1
  let w : (ℝ × RestartFourState) → Fin 8 → ℝ := fun qz ↦
    restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2
  let raw : (ℝ × RestartFourState) → Fin 8 → ℝ := fun qz ↦
    degreeFourUnnormalizedNextWeight (lam qz) (w qz)
  let first : (ℝ × RestartFourState) → Fin 8 → ℝ := fun qz ↦
    generalSquaredWeightMap 4 (lam qz) (w qz)
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    restartFourCoreRoot_injective_of_certificate hd hq₀
  have hfactor := hdata.2.2.1
  have hchartBase : w p = wP := by
    simpa only [w, p, q₀, z₀, wP, a₀] using
      restartFourCurrentIntrinsicScalarChartToWeight_base hd
  have hdetP₀ : (finiteMomentGram 4 (lam p) wP).det ≠ 0 := by
    simpa only [lam, p, q₀, wP] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetP : (finiteMomentGram 4 (lam p) (w p)).det ≠ 0 := by
    rwa [hchartBase]
  have hdetQ : (finiteMomentGram 4 (lam p) wQ).det ≠ 0 := by
    simpa only [lam, p, q₀, wQ] using
      restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hzeroP : (canonicalMonicPolynomial 4 (lam p) (w p)).eval 0 ≠ 0 := by
    rw [hchartBase]
    rw [show canonicalMonicPolynomial 4 (lam p) wP = restartFourP by
      simpa only [lam, p, q₀, wP] using
        (restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
          hfactor hcore hdetP₀).symm]
    exact restartFourP_eval_zero_ne
  have henergyP : canonicalMonicEnergy 4 (lam p) (w p) ≠ 0 := by
    rw [hchartBase]
    rw [canonicalMonicEnergy]
    rw [show canonicalMonicPolynomial 4 (lam p) wP = restartFourP by
      simpa only [lam, p, q₀, wP] using
        (restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
          hfactor hcore hdetP₀).symm]
    rw [show (∑ i, wP i * restartFourP.eval (lam p i) ^ 2) =
        restartFourC by
      simpa only [lam, p, q₀, wP] using
        restartFourEmbeddedWeightP_monicEnergy_eq_C
          (a := a₀) hfactor hcore]
    norm_num [restartFourC]
  have hresidualP : canonicalResidualEnergy 4 (lam p) (w p) ≠ 0 := by
    rw [hchartBase]
    rw [show canonicalResidualEnergy 4 (lam p) wP =
        (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC by
      simpa only [lam, p, q₀, wP] using
        restartFourCanonicalResidualEnergy_embeddedWeightP
          hfactor hcore hdetP₀]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero restartFourP_eval_zero_ne))
      (by norm_num [restartFourC])
  have hfirstBase : first p = wQ := by
    change generalSquaredWeightMap 4 (lam p) (w p) = wQ
    rw [hchartBase]
    simpa only [lam, p, q₀, wP, wQ] using
      restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
        hfactor hcore hdetP₀
          restartFourP_eval_zero_ne
  have hdetRaw : (finiteMomentGram 4 (lam p) (raw p)).det ≠ 0 := by
    simpa only [raw, lam, w, p, q₀, z₀, hchartBase] using
      restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
        hd hq₀
  have hzeroQ : (canonicalMonicPolynomial 4 (lam p) (first p)).eval 0 ≠ 0 := by
    rw [hfirstBase]
    rw [show canonicalMonicPolynomial 4 (lam p) wQ = restartFourQ q₀ by
      simpa only [lam, p, q₀, wQ] using
        (restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
          hfactor hcore hdetQ).symm]
    exact restartFourQ_eval_zero_ne_of_mem hq₀
  have hlam (i : Fin 8) : AnalyticAt ℝ (fun y ↦ lam y i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourSelectedSpectrum d q i) ∘
        fun qz : ℝ × RestartFourState ↦ qz.1) p
    exact (restartFourSelectedSpectrum_analyticAt_of_certificate hd i).comp
      (f := fun qz : ℝ × RestartFourState ↦ qz.1) analyticAt_fst
  have hw (i : Fin 8) : AnalyticAt ℝ (fun y ↦ w y i) p := by
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ w) p
    exact (proj.analyticAt _).comp (by
      simpa only [w, p, q₀, z₀] using
        restartFourCurrentIntrinsicScalarChartToWeight_joint_analyticAt hd)
  have hP (i : Fin 8) : AnalyticAt ℝ
      (fun y ↦ (canonicalMonicPolynomial 4 (lam y) (w y)).eval
        (lam y i)) p :=
    analyticAt_canonicalMonicPolynomial_comp_eval 4 lam w
      (fun y ↦ lam y i) hlam hw (hlam i) hdetP
  have hraw (i : Fin 8) : AnalyticAt ℝ (fun y ↦ raw y i) p := by
    change AnalyticAt ℝ
      (fun y ↦ w y i *
        (canonicalMonicPolynomial 4 (lam y) (w y)).eval (lam y i) ^ 2) p
    exact (hw i).mul ((hP i).pow 2)
  have hfirst : AnalyticAt ℝ first p :=
    analyticAt_generalSquaredWeightMap_comp 4 lam w hlam hw hdetP hzeroP
      hresidualP
  have hfirstCoord (i : Fin 8) : AnalyticAt ℝ
      (fun y ↦ first y i) p := by
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ first) p
    exact (proj.analyticAt _).comp hfirst
  have adet := analyticAt_finiteMomentGram_comp_det 4 lam w hlam hw
  have azero := analyticAt_canonicalMonicPolynomial_comp_eval 4 lam w
    (fun _ ↦ 0) hlam hw analyticAt_const hdetP
  have aenergy : AnalyticAt ℝ
      (fun y ↦ canonicalMonicEnergy 4 (lam y) (w y)) p := by
    unfold canonicalMonicEnergy
    exact Finset.univ.analyticAt_fun_sum fun i _ ↦
      (hw i).mul ((hP i).pow 2)
  have adetRaw := analyticAt_finiteMomentGram_comp_det 4 lam raw hlam hraw
  have adetFirst := analyticAt_finiteMomentGram_comp_det 4 lam first hlam
    hfirstCoord
  have azeroFirst := analyticAt_canonicalMonicPolynomial_comp_eval 4 lam first
    (fun _ ↦ 0) hlam hfirstCoord analyticAt_const (by
      simpa only [hfirstBase] using hdetQ)
  filter_upwards [adet.continuousAt.eventually_ne hdetP,
      azero.continuousAt.eventually_ne hzeroP,
      aenergy.continuousAt.eventually_ne henergyP,
      adetRaw.continuousAt.eventually_ne hdetRaw,
      adetFirst.continuousAt.eventually_ne (by
        simpa only [hfirstBase] using hdetQ),
      azeroFirst.continuousAt.eventually_ne hzeroQ] with
      qz hdet hzero henergy hdetRaw hdetFirst hzeroFirst
  intro h
  exact restartFourCurrentCertifiedIntrinsicScalarReturn_external_factor
    hd h hdet hzero henergy hdetRaw hdetFirst hzeroFirst

/-- The unit fixed-sheet value of the physical multiplier holds throughout
one nearby collar. -/
theorem restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_one
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar), ∀ h : Fin 2,
      restartFourCurrentPhysicalExternalMultiplier d hd qa.1
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) h = 1 := by
  have hopen := restartFourPhaseOpenTripleData_eventually_fixedSheetGerm hd
  have hsource :=
    restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source hd
  filter_upwards [hopen, hsource] with qa hopen hsource
  intro h
  have hopenAt : RestartFourPhaseOpenTripleData d
      (restartFourCurrentFixedSheetCoefficientPoint qa) := hopen.self_of_nhds
  have hregular := hopenAt.twoStepRegular hd
  have hq : qa.1 ∈ restartFourQInterval := hopenAt.parameter_mem
  have hdata := hd.2.2.2.2.2.1 qa.1 hq
  have hcore := restartFourCoreRoot_injective_of_certificate hd hq
  have hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightQ d qa.1 qa.2)).det ≠ 0 := by
    have ht := hregular.first.partner_raw_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourPhasePartnerRawWeight d qa.1 qa.2
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase qa.2).2))).det ≠ 0 at ht
    rw [restartFourPhaseCoefficientBase_polynomial,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hdata.2.2.1 hcore] at ht
    exact ht
  exact restartFourCurrentPhysicalExternalMultiplier_fixedSheet hd h hq
    hdata.2.1 hdata.2.2.1 hcore hdetQ hsource hregular

/-- After passing from physical mass to logarithmic amplitude, the external
increment is exactly the logarithm of the analytic multiplier. -/
theorem restartFourCurrentExactLogChartReturnAt_external_increment
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) (h : Fin 2)
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hfactor :
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourLogExternalToPhysical d q c)
          (restartFourScalarExternalIndex h) =
        (restartFourLogExternalToPhysical d q c)
            (restartFourScalarExternalIndex h) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) h)
    (hmul : 0 < restartFourCurrentPhysicalExternalMultiplier d hd q
      (restartFourLogExternalToPhysical d q c) h) :
    restartFourCurrentExactLogChartReturnAt d hd q c
          (restartFourScalarExternalIndex h) -
        c (restartFourScalarExternalIndex h) =
      Real.log (restartFourCurrentPhysicalExternalMultiplier d hd q
        (restartFourLogExternalToPhysical d q c) h) := by
  rw [restartFourCurrentExactLogChartReturnAt_eq_physical]
  fin_cases h
  · change Real.log
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourLogExternalToPhysical d q c) 5 /
          d.amplitude q 0) - c 5 =
      Real.log (restartFourCurrentPhysicalExternalMultiplier d hd q
        (restartFourLogExternalToPhysical d q c) 0)
    change restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
        (restartFourLogExternalToPhysical d q c) 5 =
      (restartFourLogExternalToPhysical d q c) 5 *
        restartFourCurrentPhysicalExternalMultiplier d hd q
          (restartFourLogExternalToPhysical d q c) 0 at hfactor
    change 0 < restartFourCurrentPhysicalExternalMultiplier d hd q
      (restartFourLogExternalToPhysical d q c) 0 at hmul
    rw [hfactor]
    change Real.log
        ((d.amplitude q 0 * Real.exp (c 5) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) 0) /
              d.amplitude q 0) - c 5 = _
    rw [show (d.amplitude q 0 * Real.exp (c 5) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) 0) /
              d.amplitude q 0 =
        Real.exp (c 5) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) 0 by
      field_simp [(hamp 0).ne']]
    rw [Real.log_mul (Real.exp_ne_zero _) hmul.ne', Real.log_exp]
    ring
  · change Real.log
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourLogExternalToPhysical d q c) 6 /
          d.amplitude q 1) - c 6 =
      Real.log (restartFourCurrentPhysicalExternalMultiplier d hd q
        (restartFourLogExternalToPhysical d q c) 1)
    change restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
        (restartFourLogExternalToPhysical d q c) 6 =
      (restartFourLogExternalToPhysical d q c) 6 *
        restartFourCurrentPhysicalExternalMultiplier d hd q
          (restartFourLogExternalToPhysical d q c) 1 at hfactor
    change 0 < restartFourCurrentPhysicalExternalMultiplier d hd q
      (restartFourLogExternalToPhysical d q c) 1 at hmul
    rw [hfactor]
    change Real.log
        ((d.amplitude q 1 * Real.exp (c 6) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) 1) /
              d.amplitude q 1) - c 6 = _
    rw [show (d.amplitude q 1 * Real.exp (c 6) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) 1) /
              d.amplitude q 1 =
        Real.exp (c 6) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) 1 by
      field_simp [(hamp 1).ne']]
    rw [Real.log_mul (Real.exp_ne_zero _) hmul.ne', Real.log_exp]
    ring

/-- Exact identification of the named `rL` with its analytic
physical extension at every positive logarithmic representative. -/
theorem restartFourCurrentLogTaylorRemainderLAt_eq_physical
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) (h : Fin 2)
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hfactor :
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourLogExternalToPhysical d q c)
          (restartFourScalarExternalIndex h) =
        (restartFourLogExternalToPhysical d q c)
            (restartFourScalarExternalIndex h) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) h)
    (hmul : 0 < restartFourCurrentPhysicalExternalMultiplier d hd q
      (restartFourLogExternalToPhysical d q c) h) :
    restartFourCurrentLogTaylorRemainderLAt d hd q c h =
      restartFourCurrentPhysicalLogMultiplierRemainder d hd (q, c 0) h
        (restartFourCurrentLogPhysicalDisplacement d q c) := by
  have hincrement :=
    restartFourCurrentExactLogChartReturnAt_external_increment
      hd q c h hamp hfactor hmul
  have hstate :=
    restartFourCurrentParametricPhysicalState_logPhysicalDisplacement d q c
  fin_cases h
  · rw [restartFourCurrentLogTaylorRemainderLAt]
    simp only [Matrix.cons_val_zero]
    unfold restartFourCurrentPhysicalLogMultiplierRemainder
    rw [hstate]
    change restartFourCurrentExactLogChartReturnAt d hd q c 5 - c 5 -
        restartFourCurrentLogDefectAt d hd q (restartFourStateB c) 0 -
          restartFourEll d q (c 0) 0 * c 1 =
      Real.log (restartFourCurrentPhysicalExternalMultiplier d hd q
          (restartFourLogExternalToPhysical d q c) 0) -
        Real.log (restartFourCurrentScalarExternalMultiplierAt d hd q 0
          (restartFourCurrentParametricFixedDefectState d q
            (restartFourCurrentLogPhysicalDisplacement d q c).1)) -
        restartFourEll d q (c 0) 0 *
          (restartFourCurrentLogPhysicalDisplacement d q c).1 0
    change restartFourCurrentExactLogChartReturnAt d hd q c 5 - c 5 =
      Real.log (restartFourCurrentPhysicalExternalMultiplier d hd q
        (restartFourLogExternalToPhysical d q c) 0) at hincrement
    rw [hincrement]
    simp [restartFourCurrentLogDefectAt,
      restartFourCurrentParametricFixedDefectState,
      restartFourCurrentLogPhysicalDisplacement, restartFourStateB]
  · rw [restartFourCurrentLogTaylorRemainderLAt]
    simp only [Matrix.cons_val_one]
    unfold restartFourCurrentPhysicalLogMultiplierRemainder
    rw [hstate]
    change restartFourCurrentExactLogChartReturnAt d hd q c 6 - c 6 -
        restartFourCurrentLogDefectAt d hd q (restartFourStateB c) 1 -
          restartFourEll d q (c 0) 1 * c 1 =
      Real.log (restartFourCurrentPhysicalExternalMultiplier d hd q
          (restartFourLogExternalToPhysical d q c) 1) -
        Real.log (restartFourCurrentScalarExternalMultiplierAt d hd q 1
          (restartFourCurrentParametricFixedDefectState d q
            (restartFourCurrentLogPhysicalDisplacement d q c).1)) -
        restartFourEll d q (c 0) 1 *
          (restartFourCurrentLogPhysicalDisplacement d q c).1 0
    change restartFourCurrentExactLogChartReturnAt d hd q c 6 - c 6 =
      Real.log (restartFourCurrentPhysicalExternalMultiplier d hd q
        (restartFourLogExternalToPhysical d q c) 1) at hincrement
    rw [hincrement]
    simp [restartFourCurrentLogDefectAt,
      restartFourCurrentParametricFixedDefectState,
      restartFourCurrentLogPhysicalDisplacement, restartFourStateB]

set_option maxHeartbeats 800000 in
/-- Two-restart expansion for the named logarithmic multiplier defect, uniformly
throughout a nearby parameter/recovery collar and on the positive scaling
germ. -/
theorem restartFourCurrentNamedLogMultiplierRemainder_weightedOrder_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      (∀ g : Fin 2, 0 < d.amplitude qa.1 g) →
      ∀ x : RestartFourCoreDisplacement,
      ∀ e : RestartFourExternalDisplacement, (∀ g, 0 < e g) →
      ∀ h : Fin 2,
        (fun t : ℝ ↦ restartFourCurrentLogTaylorRemainderLAt d hd qa.1
          (restartFourCurrentPositiveWeightedLogState d qa x e t) h)
            =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ ↦ t ^ 2) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → ℝ × RestartFourState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have efactor :=
    restartFourCurrentCertifiedIntrinsicScalarReturn_external_factor_eventually hd
  rcases mem_nhds_iff.mp efactor with ⟨U, hUsub, hUopen, hpU⟩
  have ebaseU : ∀ᶠ qa in nhds p, base qa ∈ U :=
    hbase.eventually (hUopen.mem_nhds hpU)
  have eorder :=
    restartFourCurrentPhysicalLogMultiplierRemainder_weightedOrder_eventually
      hd halphaInterior
  have eanalytic : ∀ᶠ qa in nhds p, ∀ h : Fin 2,
      AnalyticAt ℝ
        (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
    rw [Filter.eventually_all]
    intro h
    exact restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_analyticAt
      hd h
  have eone :=
    restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_one hd
  filter_upwards [ebaseU, eorder, eanalytic, eone] with
      qa hbaseU horder hanalytic hone
  intro hamp x e he h
  let state : ℝ → RestartFourState := fun t ↦
    restartFourCurrentParametricPhysicalState d qa (t • x, t ^ 2 • e)
  let qstate : ℝ → ℝ × RestartFourState := fun t ↦ (qa.1, state t)
  have hstateZero : state 0 =
      restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2 := by
    funext i
    fin_cases i <;>
      simp [state, restartFourCurrentParametricPhysicalState,
        restartFourAffineFixedSheetState]
  have hstateContinuous : ContinuousAt state 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;>
      simp [state, restartFourCurrentParametricPhysicalState,
        smul_eq_mul] <;> fun_prop
  have hstateTendsto : Tendsto state (nhds (0 : ℝ))
      (nhds (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2)) := by
    simpa only [hstateZero] using hstateContinuous.tendsto
  have hqstateTendsto : Tendsto qstate (nhds (0 : ℝ))
      (nhds (base qa)) := by
    have hq : Tendsto (fun _ : ℝ ↦ qa.1) (nhds 0) (nhds qa.1) :=
      tendsto_const_nhds
    have ht := hq.prodMk_nhds hstateTendsto
    change Tendsto qstate (nhds (0 : ℝ))
      (nhds (qa.1, restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2)) at ht
    simpa only [base, restartFourCurrentQuadraticCoefficientBase] using ht
  have efactorCurve : ∀ᶠ t in nhds (0 : ℝ), ∀ g : Fin 2,
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1 (state t)
          (restartFourScalarExternalIndex g) =
        state t (restartFourScalarExternalIndex g) *
          restartFourCurrentPhysicalExternalMultiplier d hd qa.1 (state t) g := by
    apply Filter.mem_of_superset
      (hqstateTendsto.eventually (hUopen.mem_nhds hbaseU))
    intro t ht
    have hh := hUsub ht
    change ∀ g : Fin 2,
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1 (state t)
          (restartFourScalarExternalIndex g) =
        state t (restartFourScalarExternalIndex g) *
          restartFourCurrentPhysicalExternalMultiplier d hd qa.1 (state t) g at hh
    exact hh
  have hmulTendsto : Tendsto
      (fun t ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1
        (state t) h) (nhds (0 : ℝ)) (nhds 1) := by
    have hc := (hanalytic h).continuousAt.tendsto.comp hstateTendsto
    change Tendsto
      ((fun z ↦ restartFourCurrentPhysicalExternalMultiplier
        d hd qa.1 z h) ∘ state) (nhds (0 : ℝ)) (nhds 1)
    simpa only [hone h] using hc
  have emulPos : ∀ᶠ t in nhds (0 : ℝ),
      0 < restartFourCurrentPhysicalExternalMultiplier d hd qa.1
        (state t) h :=
    hmulTendsto.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have heq : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      restartFourCurrentLogTaylorRemainderLAt d hd qa.1
          (restartFourCurrentPositiveWeightedLogState d qa x e t) h =
        restartFourCurrentPhysicalLogMultiplierRemainder d hd qa h
          (t • x, t ^ 2 • e) := by
    filter_upwards [efactorCurve.filter_mono inf_le_left,
      emulPos.filter_mono inf_le_left, self_mem_nhdsWithin] with
      t hfactor hmul ht
    have hdisplacement :=
      restartFourCurrentLogPhysicalDisplacement_positiveWeightedLogState
        d qa x e hamp he ht
    have hphysical : restartFourLogExternalToPhysical d qa.1
        (restartFourCurrentPositiveWeightedLogState d qa x e t) = state t := by
      have hs := restartFourCurrentParametricPhysicalState_logPhysicalDisplacement
        d qa.1 (restartFourCurrentPositiveWeightedLogState d qa x e t)
      rw [restartFourCurrentPositiveWeightedLogState_apply_zero,
        hdisplacement] at hs
      exact hs.symm
    have hfactor' :
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1
            (restartFourLogExternalToPhysical d qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t))
            (restartFourScalarExternalIndex h) =
          (restartFourLogExternalToPhysical d qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t))
              (restartFourScalarExternalIndex h) *
            restartFourCurrentPhysicalExternalMultiplier d hd qa.1
              (restartFourLogExternalToPhysical d qa.1
                (restartFourCurrentPositiveWeightedLogState d qa x e t)) h := by
      simpa only [hphysical] using hfactor h
    have hmul' : 0 < restartFourCurrentPhysicalExternalMultiplier d hd qa.1
        (restartFourLogExternalToPhysical d qa.1
          (restartFourCurrentPositiveWeightedLogState d qa x e t)) h := by
      simpa only [hphysical] using hmul
    have hliteral := restartFourCurrentLogTaylorRemainderLAt_eq_physical
      (d := d) hd qa.1
        (restartFourCurrentPositiveWeightedLogState d qa x e t) h
        hamp hfactor' hmul'
    rw [restartFourCurrentPositiveWeightedLogState_apply_zero,
      hdisplacement] at hliteral
    exact hliteral
  exact ((horder h x e).mono inf_le_left).congr'
    (heq.mono fun _ ht ↦ ht.symm)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

end

end ProofProject
