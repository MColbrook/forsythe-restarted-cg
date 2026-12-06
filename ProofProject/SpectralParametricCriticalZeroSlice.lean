module

public import ProofProject.SpectralParametricCriticalSpectral

@[expose] public section


/-!
# The canonical zero-elevation critical curve

The source equilibrium curve supplies a zero slice for the
dimension-independent normalized critical map. This module gives that
fact as a germ parameter; it is the uniqueness bridge needed
to compare the implicit elevated critical branch with the retained source
Hopf characteristic germ.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

/-- The recovery root and the two positive critical amplitudes, packed in
the coordinate order of `SpectralCriticalVariable`. -/
def spectralCriticalVariableCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : SpectralCriticalVariable :=
  ![source.germ.recovery q,
    source.germ.amplitude q 0,
    source.germ.amplitude q 1]

@[simp] theorem spectralCriticalVariableCurve_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralCriticalVariableCurve source source.parameter =
      spectralCriticalVariableValue source := by
  rfl

theorem spectralCriticalVariableCurve_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralCriticalVariableCurve source)
      source.parameter := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [spectralCriticalVariableCurve] using
      source.recovery_analyticAt
  · simpa [spectralCriticalVariableCurve] using
      source.amplitude_analyticAt (0 : Fin 2)
  · simpa [spectralCriticalVariableCurve] using
      source.amplitude_analyticAt (1 : Fin 2)

/-- The source equilibrium identity contains the critical normal-balance
equation throughout a parameter neighbourhood, not only at the selected
Hopf point. -/
theorem SpectralElevatableHopfConfiguration.critical_normalBalance_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ q in nhds source.parameter,
      ∑ g : Fin 2, source.germ.amplitude q g *
        scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
          q (source.germ.recovery q) g = 0 := by
  have hfield := source.hopfFamily.equilibrium_zero
  rw [source.hopf_parameter] at hfield
  filter_upwards [hfield] with q hq
  rw [source.hopf_field_eq, source.hopf_equilibrium_eq] at hq
  have hu := congrArg scalarHopfStateU hq
  change _ = 0 at hu
  simpa [scalarHopfLeadingField, ScalarHopfLeadingGerm.equilibrium,
    Fin.sum_univ_two] using hu

/-- The two logarithmic equilibrium rows contain the two critical tangent
rate balances throughout the same parameter neighbourhood. -/
theorem SpectralElevatableHopfConfiguration.critical_rateBalance_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ q in nhds source.parameter, ∀ h : Fin 2,
      ∑ g : Fin 2, source.germ.amplitude q g *
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 q h
          (source.germ.tangent q (source.germ.recovery q) g) = 2 := by
  have hfield := source.hopfFamily.equilibrium_zero
  rw [source.hopf_parameter] at hfield
  filter_upwards [hfield] with q hq
  rw [source.hopf_field_eq, source.hopf_equilibrium_eq] at hq
  intro h
  have hphi := congrArg (fun z ↦ scalarHopfStatePhi z h) hq
  change _ = 0 at hphi
  have hraw : 2 +
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q h
          (source.germ.criticalB q) = 0 := by
    simpa [scalarHopfLeadingField,
      ScalarHopfLeadingGerm.equilibrium] using hphi
  rw [scalarHopfDApply_criticalB] at hraw
  linarith

/-- The retained source critical curve is exactly the zero-elevation slice
of the normalized critical system as a parameter germ. -/
theorem spectralNormalizedCriticalMap_canonical_zeroSlice_eventually_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    ∀ᶠ q in nhds source.parameter,
      spectralNormalizedCriticalMap carrier
        ((q, 0), spectralCriticalVariableCurve source q) = 0 := by
  have hcurve : Tendsto
      (fun q ↦ (q, source.germ.recovery q))
      (nhds source.parameter)
      (nhds (source.parameter, source.germ.recovery source.parameter)) :=
    continuousAt_id.tendsto.prodMk_nhds source.recovery_analyticAt.continuousAt
  have hrate := hcurve.eventually carrier.rate_zeroSlice_eventually
  have hroot :=
    spectralParametricExternalRoot_zeroSlice_eventuallyEq source
  filter_upwards [source.critical_normalBalance_eventually,
      source.critical_rateBalance_eventually, hrate, hroot] with
      q hnormal hrates hrate hroot
  funext i
  fin_cases i
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      spectralCriticalVariableCurve,
      spectralParametricNormalizedNormalCoeff_zero_of_externalRoot_eq,
      hroot] using hnormal
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      spectralCriticalVariableCurve, hrate] using
        sub_eq_zero.mpr (hrates 0)
  · simpa [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      spectralCriticalVariableCurve, hrate] using
        sub_eq_zero.mpr (hrates 1)

/-- Local uniqueness identifies every analytic critical branch produced by
the normalized implicit-function theorem with the retained source critical
curve on the full zero-elevation parameter germ. -/
theorem spectralParametricCriticalBranch_zeroSlice_eventuallyEq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    {critical : ℝ × ℝ → SpectralCriticalVariable}
    (hcriticalBase : critical (source.parameter, 0) =
      spectralCriticalVariableValue source)
    (hcriticalAnalytic : AnalyticAt ℝ critical (source.parameter, 0))
    (hcriticalZero : ∀ᶠ p in nhds (source.parameter, 0),
      spectralNormalizedCriticalMap carrier
        (p, critical p) = 0) :
    (fun q ↦ critical (q, 0)) =ᶠ[nhds source.parameter]
      spectralCriticalVariableCurve source := by
  let base : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), spectralCriticalVariableValue source)
  let F := spectralNormalizedCriticalMap carrier
  let L := fderiv ℝ F base
  have hF : AnalyticAt ℝ F base := by
    simpa [F, base] using
      spectralNormalizedCriticalMap_analyticAt carrier
  have hFzero : F base = 0 := by
    simpa [F, base] using
      spectralNormalizedCriticalMap_base_zero carrier
  have hinvertible :
      (L ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ)
        SpectralCriticalVariable).IsInvertible := by
    simpa [L, F, base] using
      spectralNormalizedCriticalMap_partial_isInvertible carrier
  let implicit : ℝ × ℝ → SpectralCriticalVariable :=
    hF.hasStrictFDerivAt.implicitFunctionOfProdDomain hinvertible
  have hiff : ∀ᶠ z in nhds base,
      F z = F base ↔ implicit z.1 = z.2 := by
    simpa [implicit, L] using
      hF.hasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
        hinvertible
  have hparameterCurve : Tendsto (fun q : ℝ ↦ (q, (0 : ℝ)))
      (nhds source.parameter) (nhds (source.parameter, 0)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  have hcriticalSlice : Tendsto (fun q ↦ critical (q, 0))
      (nhds source.parameter)
      (nhds (spectralCriticalVariableValue source)) := by
    have h := hcriticalAnalytic.continuousAt.tendsto.comp hparameterCurve
    rw [hcriticalBase] at h
    change Tendsto (critical ∘ fun q : ℝ ↦ (q, (0 : ℝ)))
      (nhds source.parameter)
      (nhds (spectralCriticalVariableValue source))
    exact h
  have hsourceSlice : Tendsto (spectralCriticalVariableCurve source)
      (nhds source.parameter)
      (nhds (spectralCriticalVariableValue source)) := by
    have h :=
      (spectralCriticalVariableCurve_analyticAt source).continuousAt.tendsto
    rw [spectralCriticalVariableCurve_base] at h
    exact h
  have hcriticalGraph : Tendsto
      (fun q ↦ ((q, (0 : ℝ)), critical (q, 0)))
      (nhds source.parameter) (nhds base) := by
    simpa [base] using hparameterCurve.prodMk_nhds hcriticalSlice
  have hsourceGraph : Tendsto
      (fun q ↦ ((q, (0 : ℝ)),
        spectralCriticalVariableCurve source q))
      (nhds source.parameter) (nhds base) := by
    simpa [base] using hparameterCurve.prodMk_nhds hsourceSlice
  have hcriticalSolve := hparameterCurve.eventually hcriticalZero
  have hsourceSolve :=
    spectralNormalizedCriticalMap_canonical_zeroSlice_eventually_zero
      carrier
  have hcriticalIff := hcriticalGraph.eventually hiff
  have hsourceIff := hsourceGraph.eventually hiff
  filter_upwards [hcriticalSolve, hsourceSolve, hcriticalIff, hsourceIff]
      with q hcriticalSolve hsourceSolve hcriticalIff hsourceIff
  have hcriticalImplicit : implicit (q, 0) = critical (q, 0) :=
    hcriticalIff.mp (hcriticalSolve.trans hFzero.symm)
  have hsourceImplicit : implicit (q, 0) =
      spectralCriticalVariableCurve source q :=
    hsourceIff.mp (hsourceSolve.trans hFzero.symm)
  exact hcriticalImplicit.symm.trans hsourceImplicit

end

end ProofProject
