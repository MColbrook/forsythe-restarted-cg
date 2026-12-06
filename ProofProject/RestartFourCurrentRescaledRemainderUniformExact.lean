module

public import ProofProject.RestartFourCurrentRescaledRemainderExact

@[expose] public section


/-!
# Neighbourhood-uniform exactness of the current remainder

The analytic extension is now identified with the discrete
remainder on one joint neighbourhood of the critical `(q,z,t)` point. In
particular, the positivity and external-factor hypotheses used by the
logarithmic chart are chosen uniformly before the displaced Hopf parameter
is selected.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)
local notation "RestartFourScaleParameter" =>
  ((ℝ × ℝ) × RestartFourWeightedDisplacement)
local notation "RestartFourRescaledParameter" =>
  ((ℝ × RestartFourState) × ℝ)

set_option maxHeartbeats 5000000

/-- The physical `(q,state)` represented by a rescaled logarithmic tube
point. -/
def restartFourCurrentRescaledPhysicalPoint
    (d : RestartFourAlgebraicData) (pt : RestartFourRescaledParameter) :
    ℝ × RestartFourState :=
  let qaw := restartFourCurrentPhysicalWeightedScaleInput d
    (restartFourCurrentRescaledWeightedInput d pt)
  (qaw.1.1,
    restartFourCurrentParametricPhysicalState d qaw.1 qaw.2)

@[simp] theorem restartFourCurrentRescaledPhysicalPoint_fst
    (d : RestartFourAlgebraicData) (pt : RestartFourRescaledParameter) :
    (restartFourCurrentRescaledPhysicalPoint d pt).1 = pt.1.1 := by
  simp [restartFourCurrentRescaledPhysicalPoint,
    restartFourCurrentPhysicalWeightedScaleInput,
    restartFourCurrentQAFromOffset,
    restartFourCurrentRescaledWeightedInput,
    restartFourCurrentRescaledPassive]

/-- The physical realization map is analytic at the critical tube centre. -/
theorem restartFourCurrentRescaledPhysicalPoint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentRescaledPhysicalPoint d)
      ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) := by
  let base : RestartFourRescaledParameter :=
    ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0)
  let x₀ := restartFourCurrentRescaledBaseCoreDirection d
  let e₀ := restartFourCurrentRescaledBaseExternalDirection d
  let weightedInput := restartFourCurrentRescaledWeightedInput d
  let physicalInput : RestartFourRescaledParameter →
      (ℝ × ℝ) × RestartFourWeightedDisplacement :=
    restartFourCurrentPhysicalWeightedScaleInput d ∘ weightedInput
  have hweighted : AnalyticAt ℝ weightedInput base :=
    restartFourCurrentRescaledWeightedInput_analyticAt hd
  have hweightedBase : weightedInput base =
      (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) := by
    dsimp [weightedInput, base, x₀, e₀,
      restartFourCurrentRescaledWeightedInput]
    rw [restartFourCurrentRescaledPassive_base]
  have hphysicalInput : AnalyticAt ℝ physicalInput base := by
    exact (restartFourCurrentPhysicalWeightedScaleInput_analyticAt_point d
      (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0)).comp_of_eq
        hweighted hweightedBase
  have hphysicalInputBase : physicalInput base =
      ((d.qStar, d.alpha d.qStar), 0) := by
    rw [show physicalInput base =
      restartFourCurrentPhysicalWeightedScaleInput d
        (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) by
          simp only [physicalInput, Function.comp_apply, hweightedBase]]
    simp [restartFourCurrentPhysicalWeightedScaleInput,
      restartFourCurrentQAFromOffset,
      restartFourCurrentWeightedDirectionCenter]
  have hq : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦
        (physicalInput pt).1.1) base :=
    (analyticAt_fst.comp analyticAt_fst).comp hphysicalInput
  have hstate : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦
        restartFourCurrentParametricPhysicalState d
          (physicalInput pt).1 (physicalInput pt).2) base := by
    change AnalyticAt ℝ
      ((fun qaw : ((ℝ × ℝ) × RestartFourWeightedDisplacement) ↦
        restartFourCurrentParametricPhysicalState d qaw.1 qaw.2) ∘
        physicalInput) base
    exact (restartFourCurrentParametricPhysicalState_joint_analyticAt hd
      ).comp_of_eq hphysicalInput hphysicalInputBase
  change AnalyticAt ℝ (restartFourCurrentRescaledPhysicalPoint d) base
  convert hq.prod hstate using 1
  rfl

@[simp] theorem restartFourCurrentRescaledPhysicalPoint_base
    (d : RestartFourAlgebraicData) :
    restartFourCurrentRescaledPhysicalPoint d
        ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  apply Prod.ext
  · simp
  · funext i
    fin_cases i <;>
      simp [restartFourCurrentRescaledPhysicalPoint,
        restartFourCurrentPhysicalWeightedScaleInput,
        restartFourCurrentQAFromOffset,
        restartFourCurrentRescaledWeightedInput,
        restartFourCurrentRescaledPassive,
        restartFourCurrentRescaledCoreDirection,
        restartFourCurrentRescaledExternalDirection,
        restartFourCurrentParametricPhysicalState,
        restartFourLeadingEquilibrium,
        restartFourAffineFixedSheetState]

/-- On the discrete scale `t=1/n`, the preceding physical point is exactly
the logarithmic chart realization. -/
theorem restartFourCurrentRescaledPhysicalPoint_discrete
    (d : RestartFourAlgebraicData) (q : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (z : RestartFourState) :
    restartFourCurrentRescaledPhysicalPoint d ((q, z), (n : ℝ)⁻¹) =
      (q, restartFourLogExternalToPhysical d q
        (restartFourLogChartScale d q n z)) := by
  unfold restartFourCurrentRescaledPhysicalPoint
  rw [restartFourCurrentPhysicalWeightedScaleInput_rescaled d q hn z]
  exact Prod.ext rfl
    (restartFourCurrentParametricPhysicalState_logPhysicalDisplacement d q
      (restartFourLogChartScale d q n z))

/-- Positivity of the amplitudes and multipliers, together with exact
external factorization, hold on one common joint neighbourhood. -/
theorem restartFourCurrentRescaledPhysicalPoint_eventually_regular
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ pt in nhds
        ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0),
      (∀ g : Fin 2, 0 < d.amplitude pt.1.1 g) ∧
      (∀ h : Fin 2,
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd
            (restartFourCurrentRescaledPhysicalPoint d pt).1
            (restartFourCurrentRescaledPhysicalPoint d pt).2
            (restartFourScalarExternalIndex h) =
          (restartFourCurrentRescaledPhysicalPoint d pt).2
              (restartFourScalarExternalIndex h) *
            restartFourCurrentPhysicalExternalMultiplier d hd
              (restartFourCurrentRescaledPhysicalPoint d pt).1
              (restartFourCurrentRescaledPhysicalPoint d pt).2 h) ∧
      (∀ h : Fin 2, 0 <
        restartFourCurrentPhysicalExternalMultiplier d hd
          (restartFourCurrentRescaledPhysicalPoint d pt).1
          (restartFourCurrentRescaledPhysicalPoint d pt).2 h) := by
  let base : RestartFourRescaledParameter :=
    ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0)
  let physicalPoint := restartFourCurrentRescaledPhysicalPoint d
  have hphysical : AnalyticAt ℝ physicalPoint base :=
    restartFourCurrentRescaledPhysicalPoint_analyticAt hd
  have hphysicalTendsto : Tendsto physicalPoint (nhds base)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    rw [← restartFourCurrentRescaledPhysicalPoint_base d]
    exact hphysical.continuousAt
  have hfactor : ∀ᶠ pt in nhds base, ∀ h : Fin 2,
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd
          (physicalPoint pt).1 (physicalPoint pt).2
          (restartFourScalarExternalIndex h) =
        (physicalPoint pt).2 (restartFourScalarExternalIndex h) *
          restartFourCurrentPhysicalExternalMultiplier d hd
            (physicalPoint pt).1 (physicalPoint pt).2 h :=
    hphysicalTendsto.eventually
      (restartFourCurrentCertifiedIntrinsicScalarReturn_external_factor_eventually
        hd)
  have hampBase : ∀ g : Fin 2, 0 < d.amplitude d.qStar g := by
    have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
    have hdata := hd.2.2.2.2.2.1 d.qStar hq
    obtain ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _htangent, _hweights, _hsumP, _hsumQ,
      hampZero, hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hdata
    intro g
    fin_cases g
    · exact (by positivity : 0 < (1 / (2 : ℝ) ^ 15)).trans
        hampZero
    · exact (by norm_num : 0 < (1 / 4 : ℝ)).trans
        hampOne
  have hamp : ∀ᶠ pt in nhds base, ∀ g : Fin 2,
      0 < d.amplitude pt.1.1 g := by
    rw [Filter.eventually_all]
    intro g
    have hqa : AnalyticAt ℝ
        (fun pt : RestartFourRescaledParameter ↦
          (pt.1.1, d.alpha d.qStar)) base :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_const
    have ha : AnalyticAt ℝ
        (fun pt : RestartFourRescaledParameter ↦
          d.amplitude pt.1.1 g) base := by
      simpa only [Function.comp_def] using
        ((restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd
          ).amplitude g).comp_of_eq hqa rfl
    exact ha.continuousAt.eventually
      (Ioi_mem_nhds (by simpa only [base] using hampBase g))
  have hmul : ∀ᶠ pt in nhds base, ∀ h : Fin 2, 0 <
      restartFourCurrentPhysicalExternalMultiplier d hd
        (physicalPoint pt).1 (physicalPoint pt).2 h := by
    rw [Filter.eventually_all]
    intro h
    have hm : AnalyticAt ℝ
        (fun pt : RestartFourRescaledParameter ↦
          restartFourCurrentPhysicalExternalMultiplier d hd
            (physicalPoint pt).1 (physicalPoint pt).2 h) base := by
      change AnalyticAt ℝ
        ((fun qz : ℝ × RestartFourState ↦
          restartFourCurrentPhysicalExternalMultiplier d hd qz.1 qz.2 h) ∘
          physicalPoint) base
      exact (restartFourCurrentPhysicalExternalMultiplier_joint_analyticAt hd h
        ).comp_of_eq hphysical
          (restartFourCurrentRescaledPhysicalPoint_base d)
    have hmBase : restartFourCurrentPhysicalExternalMultiplier d hd d.qStar
        (restartFourLeadingEquilibrium d d.qStar) h = 1 := by
      have ht :=
        (restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_one
          hd).self_of_nhds h
      simpa [restartFourLeadingEquilibrium,
        restartFourAffineFixedSheetState] using ht
    exact hm.continuousAt.eventually
      (Ioi_mem_nhds (by simpa only [base, physicalPoint,
        restartFourCurrentRescaledPhysicalPoint_base, hmBase] using
          (show (0 : ℝ) < 1 by norm_num)))
  simpa only [base, physicalPoint] using hamp.and (hfactor.and hmul)

/-- Exact agreement, at one rescaled tube point, between an extension and
every discrete remainder represented by that point's scale. -/
def RestartFourCurrentRescaledRemainderExactAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (extension : RestartFourRescaledParameter → RestartFourState)
    (pt : RestartFourRescaledParameter) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → pt.2 = (n : ℝ)⁻¹ →
    restartFourRescaledLogTaylorRemainder d
        (fun a ↦ restartFourCurrentActualBeta d hd (pt.1.1, a))
        (fun a ↦ restartFourCurrentActualQTwo d hd (pt.1.1, a))
        pt.1.1 (restartFourCurrentLogDefectAt d hd pt.1.1)
        (restartFourCurrentLogTaylorRemainderAAt d hd pt.1.1)
        (restartFourCurrentLogTaylorRemainderUAt d hd pt.1.1)
        (restartFourCurrentLogTaylorRemainderBAt d hd pt.1.1)
        (restartFourCurrentLogTaylorRemainderLAt d hd pt.1.1)
        n pt.1.2 = extension pt

/-- One analytic extension agrees with the `n`-indexed remainder at every sufficiently near tube point whose scale is `1/n`. -/
theorem exists_restartFourCurrentRescaledRemainder_analyticExtension_eventually_exact
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∃ extension : RestartFourRescaledParameter → RestartFourState,
      AnalyticAt ℝ extension
          ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) ∧
        ∀ᶠ pt in nhds
            ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0),
          RestartFourCurrentRescaledRemainderExactAt d hd extension pt := by
  obtain ⟨extension, hextension, hrelations⟩ :=
    exists_restartFourCurrentRescaledRemainder_analyticExtension
      hd halphaInterior
  refine ⟨extension, hextension, ?_⟩
  filter_upwards [hrelations,
    restartFourCurrentRescaledPhysicalPoint_eventually_regular hd] with
      pt hrelations hregular
  unfold RestartFourCurrentRescaledRemainderExactAt
  intro n hn ht
  have hpt : pt = ((pt.1.1, pt.1.2), (n : ℝ)⁻¹) := by
    apply Prod.ext
    · rfl
    · exact ht
  rw [hpt] at hrelations hregular ⊢
  apply restartFourCurrentRescaledRemainder_eq_extension_of_relations
    hd extension pt.1.1 hn pt.1.2
  · exact hrelations.1
  · exact hrelations.2.1
  · exact hrelations.2.2
  · simpa only using hregular.1
  · intro h
    have hh := hregular.2.1 h
    simpa only [
      restartFourCurrentRescaledPhysicalPoint_discrete d pt.1.1 hn pt.1.2]
      using hh
  · intro h
    have hh := hregular.2.2 h
    simpa only [
      restartFourCurrentRescaledPhysicalPoint_discrete d pt.1.1 hn pt.1.2]
      using hh

end

end ProofProject
