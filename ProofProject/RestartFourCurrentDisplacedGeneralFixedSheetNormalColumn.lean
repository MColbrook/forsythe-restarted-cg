module

public import ProofProject.RestartFourCurrentGeneralFixedSheetNormalColumn

@[expose] public section


/-!
# The current normal column on a displaced fixed sheet

This file splits the parameter-uniform arbitrary-fixed-sheet calculation into
small curve lemmas. Besides keeping elaboration predictable, these curves are
reused by the parameterized mixed-Hessian argument.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

def restartFourGeneralNormalCoefficientLine
    (c v : RestartFourPhaseCoefficientState) (s : ℝ) :
    RestartFourPhaseCoefficientState :=
  c + s • v

def restartFourGeneralNormalScalarInput
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c v : RestartFourPhaseCoefficientState) (s : ℝ) : RestartFourState :=
  restartFourCurrentIntrinsicRawToScalarState d q
    (restartFourIntrinsicStateOfPhaseExternal
      (restartFourPhaseCoordinateMap d q
        (restartFourGeneralNormalCoefficientLine c v s)) ![0, 0])

def restartFourGeneralNormalParameterInput
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c v : RestartFourPhaseCoefficientState) (s : ℝ) :
    RestartFourParameterState :=
  (q, restartFourGeneralNormalScalarInput d q c v s)

def restartFourGeneralNormalScalarOutput
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c v : RestartFourPhaseCoefficientState) (s : ℝ) : RestartFourState :=
  restartFourCurrentIntrinsicRawToScalarState d q
    (restartFourIntrinsicStateOfPhaseExternal
      (restartFourPhaseCoordinateMap d q
        (restartFourPhaseSuccessorState d q
          (restartFourPhaseSuccessorState d q
            (restartFourGeneralNormalCoefficientLine c v s)))) ![0, 0])

@[simp] theorem restartFourGeneralNormalCoefficientLine_zero
    (c v : RestartFourPhaseCoefficientState) :
    restartFourGeneralNormalCoefficientLine c v 0 = c := by
  simp [restartFourGeneralNormalCoefficientLine]

@[simp] theorem restartFourGeneralNormalParameterInput_zero
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c v : RestartFourPhaseCoefficientState) :
    restartFourGeneralNormalParameterInput d q c v 0 =
      (q, restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal
          (restartFourPhaseCoordinateMap d q c) ![0, 0])) := by
  simp [restartFourGeneralNormalParameterInput,
    restartFourGeneralNormalScalarInput]

/-- The chosen coefficient direction becomes the intrinsic normal
direction in the current scalar chart. -/
theorem hasDerivAt_restartFourGeneralNormalParameterInput
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c v : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hstep : RestartFourPhaseStepRegular d q c)
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c) v =
      (0, ![(1 : ℝ), 0, 0, 0])) :
    HasDerivAt (restartFourGeneralNormalParameterInput d q c v)
      (0, ![0, 1, 0, 0, 0, 0, 0]) 0 := by
  have hline : HasDerivAt
      (restartFourGeneralNormalCoefficientLine c v) v 0 := by
    change HasDerivAt (fun s : ℝ ↦ c + s • v) v 0
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c
  have hphi : AnalyticAt ℝ (restartFourPhaseCoordinateMap d q) c :=
    restartFourPhaseCoordinateMap_analyticAt_of_stepRegular
      hroot hstep.core_injective hstep
  have hphase : HasDerivAt
      (fun s ↦ restartFourPhaseCoordinateMap d q
        (restartFourGeneralNormalCoefficientLine c v s))
      (0, ![(1 : ℝ), 0, 0, 0]) 0 := by
    have ht := hphi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (restartFourGeneralNormalCoefficientLine_zero c v).symm
    exact ht.congr_deriv hv
  have hraw : HasDerivAt
      (fun s ↦ restartFourIntrinsicStateOfPhaseExternal
        (restartFourPhaseCoordinateMap d q
          (restartFourGeneralNormalCoefficientLine c v s)) ![0, 0])
      ![0, 1, 0, 0, 0, 0, 0] 0 := by
    have ht := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
      hphase rfl
    apply ht.congr_deriv
    funext i
    fin_cases i <;> simp
  have hscalar : HasDerivAt
      (restartFourGeneralNormalScalarInput d q c v)
      ![0, 1, 0, 0, 0, 0, 0] 0 := by
    exact hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      (d := d) (q := q) hraw rfl
  exact (hasDerivAt_const (x := (0 : ℝ)) q).prodMk hscalar

/-- The two exact phase successors return the normal column. -/
theorem hasDerivAt_restartFourGeneralNormalScalarOutput
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {c v : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ c.1)
    (hopen : ∀ᶠ qc in nhds (q, c), RestartFourPhaseOpenTripleData d qc)
    (hzero : (restartFourPhaseCoordinateMap d q c).2 0 = 0)
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c) v =
      (0, ![(1 : ℝ), 0, 0, 0])) :
    let C₀ := restartFourGeneralFactorC d q c
    let k := 2 * (restartFourDelta d q).eval c.1 / C₀
    HasDerivAt (restartFourGeneralNormalScalarOutput d q c v)
      ![k, 1, 0, 0, 0, 0, 0] 0 := by
  dsimp only
  let C₀ := restartFourGeneralFactorC d q c
  let k := 2 * (restartFourDelta d q).eval c.1 / C₀
  have hphase : HasDerivAt
      (fun s ↦ restartFourPhaseCoordinateMap d q
        (restartFourPhaseSuccessorState d q
          (restartFourPhaseSuccessorState d q
            (restartFourGeneralNormalCoefficientLine c v s))))
      (k, ![(1 : ℝ), 0, 0, 0]) 0 := by
    change HasDerivAt
      ((restartFourPhaseCoordinateMap d q) ∘ fun s : ℝ ↦
        restartFourPhaseSuccessorState d q
          (restartFourPhaseSuccessorState d q (c + s • v)))
      (k, ![(1 : ℝ), 0, 0, 0]) 0
    simpa only [k, C₀, mul_one] using
      hasDerivAt_restartFourGeneralPureNormal_twoSuccessorPhase
        hd hroot hroot_ne hopen hzero hv
  have hraw : HasDerivAt
      (fun s ↦ restartFourIntrinsicStateOfPhaseExternal
        (restartFourPhaseCoordinateMap d q
          (restartFourPhaseSuccessorState d q
            (restartFourPhaseSuccessorState d q
              (restartFourGeneralNormalCoefficientLine c v s)))) ![0, 0])
      ![k, 1, 0, 0, 0, 0, 0] 0 := by
    have ht := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
      hphase rfl
    apply ht.congr_deriv
    funext i
    fin_cases i <;> simp
  exact hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
    (d := d) (q := q) hraw rfl

/-- Along the coefficient line, the current return is eventually the
explicit two-successor output curve. -/
theorem restartFourGeneralNormal_return_eventuallyEq_output
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {c v : RestartFourPhaseCoefficientState}
    (hsource : (q, c) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hinput : Tendsto (restartFourGeneralNormalParameterInput d q c v)
      (nhds 0)
      (nhds (restartFourGeneralNormalParameterInput d q c v 0)))
    (hactual : restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[
      nhds (restartFourGeneralNormalParameterInput d q c v 0)]
      restartFourCurrentZeroExternalTwoStepRestriction hd) :
    (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
      (restartFourGeneralNormalParameterInput d q c v s)) =ᶠ[nhds 0]
      restartFourGeneralNormalScalarOutput d q c v := by
  have hactualLine := hinput.eventually hactual
  have htwoStep :=
    restartFourCurrentZeroExternalTwoStepRestriction_line_eventuallyEq_general
      hd hsource v
  filter_upwards [hactualLine, htwoStep] with s hs ht
  rw [hs]
  simpa only [restartFourGeneralNormalParameterInput,
    restartFourGeneralNormalScalarInput,
    restartFourGeneralNormalScalarOutput,
    restartFourGeneralNormalCoefficientLine] using ht

set_option maxHeartbeats 4000000 in
/-- Parameter-uniform arbitrary-fixed-sheet normal column for the exact
current return. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_normal_of_generalCoefficient_at
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {c v : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ c.1)
    (hopen : ∀ᶠ qc in nhds (q, c), RestartFourPhaseOpenTripleData d qc)
    (hsource : (q, c) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hzero : (restartFourPhaseCoordinateMap d q c).2 0 = 0)
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c) v =
      (0, ![(1 : ℝ), 0, 0, 0]))
    (hreturnDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (restartFourGeneralNormalParameterInput d q c v 0))
    (hactual : restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[
      nhds (restartFourGeneralNormalParameterInput d q c v 0)]
      restartFourCurrentZeroExternalTwoStepRestriction hd) :
    let C₀ := restartFourGeneralFactorC d q c
    let k := 2 * (restartFourDelta d q).eval c.1 / C₀
    (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (restartFourGeneralNormalParameterInput d q c v 0))
        (0, ![0, 1, 0, 0, 0, 0, 0]) =
      ![k, 1, 0, 0, 0, 0, 0] := by
  dsimp only
  let C₀ := restartFourGeneralFactorC d q c
  let k := 2 * (restartFourDelta d q).eval c.1 / C₀
  have htriple := hopen.self_of_nhds
  have hstep : RestartFourPhaseStepRegular d q c :=
    (restartFourPhaseFixedSheetRegularData_of_openNonzero hd
      htriple.parameter_mem htriple.first htriple.second htriple.returned
      hzero).regular.first
  have hinput := hasDerivAt_restartFourGeneralNormalParameterInput
    hroot hstep hv
  have houtput := hasDerivAt_restartFourGeneralNormalScalarOutput
    hd hroot hroot_ne hopen hzero hv
  have heq := restartFourGeneralNormal_return_eventuallyEq_output
    hd hsource hinput.continuousAt.tendsto hactual
  have hchain := hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hinput rfl
  have hreturned := houtput.congr_of_eventuallyEq heq
  have hu := hchain.unique hreturned
  simpa only [k, C₀] using hu

end

end ProofProject
