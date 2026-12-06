module

public import ProofProject.SpectralLeadingCharacteristicIdentification
public import ProofProject.SpectralParametricActualTangentCompatibility

@[expose] public section


/-!
# One common positive scale for Hopf elevation

The normalized construction is analytic through inverse distance
`epsilon = 0`. The Hopf implicit-function argument selects a positive
`epsilon` and a displaced parameter. This module gives that the selection
can be made in the same collar as the strict phase-weight, amplitude, chart,
and kernel-regularity conditions. Thus no later construction may combine a
Hopf point from one elevation scale with positivity or tangent data from a
different scale.

-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 4000000

/-- The source-specialized scaled displacement of the new equality-sheet
root adjacent to the newly inserted node `R`. The right-hand companion is
already part of the normalized geometry because it enters the core
factor. -/
def spectralParametricLeftNewRootDisplacement {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) : ℝ × ℝ → ℝ :=
  oneStepParametricLeftNewRootDisplacement source.restart_ge_two
    (spectralParametricHomogenizedEvalP source)
    (spectralParametricHomogenizedEvalQ source)
    source.C0 1 source.parameter
    (spectralParametricHomogenizedEvalP_analyticAt source 0)
    (spectralParametricHomogenizedEvalQ_analyticAt source 0)
    (spectralParametricHomogenizedEvalP_base source 0)
    (spectralParametricHomogenizedEvalQ_base source 0)

theorem spectralParametricLeftNewRootDisplacement_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralParametricLeftNewRootDisplacement source)
      (source.parameter, 0) := by
  exact oneStepParametricLeftNewRootDisplacement_analyticAt
    source.restart_ge_two _ _ source.C0 1 source.parameter _ _ _ _

@[simp] theorem spectralParametricLeftNewRootDisplacement_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralParametricLeftNewRootDisplacement source
        (source.parameter, 0) = -source.C0 := by
  change oneStepParametricLeftNewRootDisplacement
      source.restart_ge_two
      (spectralParametricHomogenizedEvalP source)
      (spectralParametricHomogenizedEvalQ source)
      source.C0 1 source.parameter
      (spectralParametricHomogenizedEvalP_analyticAt source 0)
      (spectralParametricHomogenizedEvalQ_analyticAt source 0)
      (spectralParametricHomogenizedEvalP_base source 0)
      (spectralParametricHomogenizedEvalQ_base source 0)
      (source.parameter, 0) = -source.C0
  simpa using oneStepParametricLeftNewRootDisplacement_base
    source.restart_ge_two
    (spectralParametricHomogenizedEvalP source)
    (spectralParametricHomogenizedEvalQ source)
    source.C0 1 source.parameter
    (spectralParametricHomogenizedEvalP_analyticAt source 0)
    (spectralParametricHomogenizedEvalQ_analyticAt source 0)
    (spectralParametricHomogenizedEvalP_base source 0)
    (spectralParametricHomogenizedEvalQ_base source 0)

/-- The new equality root next to `R`, on the punctured inverse
distance collar. -/
def spectralParametricLeftNewRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qe : ℝ × ℝ) : ℝ :=
  qe.2⁻¹ + qe.2 ^ (2 * r - 2) *
    spectralParametricLeftNewRootDisplacement source qe

/-- The exact same-scale output of the normalized persistence
argument. The old-core weights and the regularized new-core weights are the
analytic quantities whose positivity is equivalent to positivity of the
elevated phase weights at positive inverse distance. -/
structure SpectralPositiveHopfElevationPoint {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  critical : ℝ × ℝ → SpectralCriticalVariable
  critical_base : critical (source.parameter, 0) =
    spectralCriticalVariableValue source
  critical_analyticAt : AnalyticAt ℝ critical (source.parameter, 0)
  epsilon : ℝ
  parameter : ℝ
  epsilon_pos : 0 < epsilon
  parameter_mem : parameter ∈ source.parameterDomain
  parameter_interior : parameter ∈ interior source.parameterDomain
  recovery_interior : critical (parameter, epsilon) 0 ∈
    interior source.recoveryDomain
  normalized_P_recovery_ne :
    spectralParametricNormalizedPValue source
      ((parameter, critical (parameter, epsilon) 0), epsilon)
      (critical (parameter, epsilon) 0) ≠ 0
  normalized_Q_recovery_ne :
    spectralParametricNormalizedQValue source
      ((parameter, critical (parameter, epsilon) 0), epsilon)
      (critical (parameter, epsilon) 0) ≠ 0
  P_coeff_analyticAt : ∀ k : Fin (r + 1),
    AnalyticAt ℝ (fun q ↦ (source.P q).coeff (k : ℕ)) parameter
  Q_coeff_analyticAt : ∀ k : Fin (r + 1),
    AnalyticAt ℝ (fun q ↦ (source.Q q).coeff (k : ℕ)) parameter
  homogenized_P_at_newQ_ne :
    spectralParametricHomogenizedEvalP source
      ((parameter, epsilon), 1) ≠ 0
  homogenized_Q_at_newP_ne :
    spectralParametricHomogenizedEvalQ source
      ((parameter, epsilon), 0) ≠ 0
  critical_analyticAt_at_point :
    AnalyticAt ℝ critical (parameter, epsilon)
  normalized_criticalMap_analyticAt_at_point :
    AnalyticAt ℝ
      (spectralNormalizedCriticalMap
        (spectralParametricNormalizedTangentJetCarrier source))
      ((parameter, epsilon), critical (parameter, epsilon))
  critical_zero :
    spectralNormalizedCriticalMap
        (spectralParametricNormalizedTangentJetCarrier source)
        ((parameter, epsilon), critical (parameter, epsilon)) = 0
  critical_zero_eventually : ∀ᶠ p in nhds (parameter, epsilon),
    spectralNormalizedCriticalMap
        (spectralParametricNormalizedTangentJetCarrier source)
        (p, critical p) = 0
  hopf_zero :
    spectralParametricCriticalHopfFunctional
        (spectralParametricNormalizedTangentJetCarrier source)
        ((parameter, epsilon), critical (parameter, epsilon)) = 0
  hopf_parameter_deriv_ne_zero :
    deriv (fun q ↦
      spectralParametricCriticalHopfFunctional
        (spectralParametricNormalizedTangentJetCarrier source)
        ((q, epsilon), critical (q, epsilon))) parameter ≠ 0
  theta_discriminant_neg :
    spectralParametricCriticalThetaDiscriminant
        (spectralParametricNormalizedTangentJetCarrier source)
        ((parameter, epsilon), critical (parameter, epsilon)) < 0
  amplitude_pos : ∀ g : Fin 2,
    0 < spectralCriticalAmplitudes (critical (parameter, epsilon)) g
  bounded_phaseP_pos : ∀ i : Fin (r + 2),
    0 < spectralParametricBoundedPhaseWeightP source i
      ((parameter, critical (parameter, epsilon) 0), epsilon)
  bounded_phaseQ_pos : ∀ i : Fin (r + 2),
    0 < spectralParametricBoundedPhaseWeightQ source i
      ((parameter, critical (parameter, epsilon) 0), epsilon)
  scaled_far_phaseP_pos :
    0 < spectralParametricScaledFarPhaseWeightP source
      ((parameter, critical (parameter, epsilon) 0), epsilon)
  scaled_far_phaseQ_pos :
    0 < spectralParametricScaledFarPhaseWeightQ source
      ((parameter, critical (parameter, epsilon) 0), epsilon)
  normalized_phase_positive_eventually :
    ∀ᶠ qae in nhds
        ((parameter, critical (parameter, epsilon) 0), epsilon),
      (∀ i : Fin (r + 2),
        0 < spectralParametricBoundedPhaseWeightP source i qae) ∧
      (∀ i : Fin (r + 2),
        0 < spectralParametricBoundedPhaseWeightQ source i qae) ∧
      0 < spectralParametricScaledFarPhaseWeightP source qae ∧
      0 < spectralParametricScaledFarPhaseWeightQ source qae
  equality_root_injective : Function.Injective
    (spectralParametricEqualityRoot source (parameter, epsilon))
  equality_root_analyticAt_at_point :
    AnalyticAt ℝ (spectralParametricEqualityRoot source)
      (parameter, epsilon)
  equality_sheet : ∀ i,
    oneStepParametricElevationSheetResidual
        (parameterizedPolynomialEval source.P)
        (parameterizedPolynomialEval source.Q) source.C0 1
        ((parameter, epsilon),
          spectralParametricEqualityRoot source
            (parameter, epsilon) i) = 0
  equality_sheet_eventually : ∀ᶠ qe in nhds (parameter, epsilon), ∀ i,
    oneStepParametricElevationSheetResidual
        (parameterizedPolynomialEval source.P)
        (parameterizedPolynomialEval source.Q) source.C0 1
        (qe, spectralParametricEqualityRoot source qe i) = 0
  left_new_root_displacement_analyticAt_at_point :
    AnalyticAt ℝ (spectralParametricLeftNewRootDisplacement source)
      (parameter, epsilon)
  left_new_root_residual :
    oneStepParametricLeftNewRootResidual r
        (spectralParametricHomogenizedEvalP source)
        (spectralParametricHomogenizedEvalQ source) source.C0 1
        ((parameter, epsilon),
          spectralParametricLeftNewRootDisplacement source
            (parameter, epsilon)) = 0
  left_new_root_residual_eventually : ∀ᶠ qe in nhds (parameter, epsilon),
    oneStepParametricLeftNewRootResidual r
        (spectralParametricHomogenizedEvalP source)
        (spectralParametricHomogenizedEvalQ source) source.C0 1
        (qe, spectralParametricLeftNewRootDisplacement source qe) = 0
  right_new_root_displacement_analyticAt_at_point :
    AnalyticAt ℝ (spectralParametricRightNewRootDisplacement source)
      (parameter, epsilon)
  right_new_root_residual :
    oneStepParametricRightNewRootResidual r
        (spectralParametricHomogenizedEvalP source)
        (spectralParametricHomogenizedEvalQ source) source.C0 1
        ((parameter, epsilon),
          spectralParametricRightNewRootDisplacement source
            (parameter, epsilon)) = 0
  right_new_root_residual_eventually : ∀ᶠ qe in nhds (parameter, epsilon),
    oneStepParametricRightNewRootResidual r
        (spectralParametricHomogenizedEvalP source)
        (spectralParametricHomogenizedEvalQ source) source.C0 1
        (qe, spectralParametricRightNewRootDisplacement source qe) = 0
  right_new_root_displacement_pos :
    0 < spectralParametricRightNewRootDisplacement source
      (parameter, epsilon)
  old_root_lt_left_new_root : ∀ i,
    spectralParametricEqualityRoot source (parameter, epsilon) i <
      spectralParametricLeftNewRoot source (parameter, epsilon)
  left_new_root_lt_right_new_root :
    spectralParametricLeftNewRoot source (parameter, epsilon) <
      spectralParametricRightNewRoot source (parameter, epsilon)
  external_root_injective : Function.Injective
    (spectralParametricExternalRoot source (parameter, epsilon))
  external_root_analyticAt_at_point :
    AnalyticAt ℝ (spectralParametricExternalRoot source)
      (parameter, epsilon)
  external_sheet : ∀ g,
    oneStepParametricElevationSheetResidual
        (parameterizedPolynomialEval source.P)
        (parameterizedPolynomialEval source.Q) source.C0 (-1)
        ((parameter, epsilon),
          spectralParametricExternalRoot source
            (parameter, epsilon) g) = 0
  external_sheet_eventually : ∀ᶠ qe in nhds (parameter, epsilon), ∀ g,
    oneStepParametricElevationSheetResidual
        (parameterizedPolynomialEval source.P)
        (parameterizedPolynomialEval source.Q) source.C0 (-1)
        (qe, spectralParametricExternalRoot source qe g) = 0
  external_normalized_simple : ∀ g,
    deriv (fun t ↦ oneStepParametricElevationSheetResidual
        (parameterizedPolynomialEval source.P)
        (parameterizedPolynomialEval source.Q) source.C0 (-1)
        ((parameter, epsilon), t))
      (spectralParametricExternalRoot source
        (parameter, epsilon) g) ≠ 0
  external_recovery_ne : ∀ g,
    spectralParametricExternalRoot source (parameter, epsilon) g ≠
      critical (parameter, epsilon) 0
  gramP_ne :
    (spectralParametricBoundedKernelGramP source
      ((parameter, critical (parameter, epsilon) 0), epsilon)).det ≠ 0
  schurP_ne :
    spectralParametricScaledKernelSchurDenominatorP source
      ((parameter, critical (parameter, epsilon) 0), epsilon) ≠ 0
  gramQ_ne :
    (spectralParametricBoundedKernelGramQ source
      ((parameter, critical (parameter, epsilon) 0), epsilon)).det ≠ 0
  schurQ_ne :
    spectralParametricScaledKernelSchurDenominatorQ source
      ((parameter, critical (parameter, epsilon) 0), epsilon) ≠ 0
  kernel_regular_eventually :
    ∀ᶠ qae in nhds
        ((parameter, critical (parameter, epsilon) 0), epsilon),
      (spectralParametricBoundedKernelGramP source qae).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorP source qae ≠ 0 ∧
      (spectralParametricBoundedKernelGramQ source qae).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorQ source qae ≠ 0

private theorem spectralCriticalThetaDiscriminant_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    spectralParametricCriticalThetaDiscriminant carrier
        ((source.parameter, 0), spectralCriticalVariableValue source) =
      scalarHopfThetaDiscriminant
        (source.hopfCharacteristic.thetaTrace 0)
        (source.hopfCharacteristic.thetaConstant 0) := by
  have hcoeff :=
    spectralParametricCriticalThetaReducedCoefficients_zeroSlice_eventuallyEq_retained
      carrier |>.self_of_nhds
  have htrace := congrArg Prod.fst hcoeff
  have hconstant := congrArg Prod.snd hcoeff
  simpa [spectralParametricCriticalThetaDiscriminant,
    scalarHopfThetaDiscriminant] using congrArg
      (fun z : ℝ × ℝ ↦ z.1 ^ 2 - 4 * z.2) hcoeff

private theorem spectralAnalyticAt_matrixDet_positiveHopf
    {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro sigma _hsigma
  exact analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _hi ↦ hA (sigma i) i)

private theorem spectralAnalyticAt_deriv_last_positiveHopf
    {f : ((ℝ × ℝ) × ℝ) → ℝ} {p : ((ℝ × ℝ) × ℝ)}
    (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ
      (fun qet ↦ deriv (fun t ↦ f (qet.1, t)) qet.2) p := by
  let ev : ((((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ ℝ ((0, 1) : (ℝ × ℝ) × ℝ)
  have hraw : AnalyticAt ℝ
      (fun qet ↦ fderiv ℝ f qet (0, 1)) p := by
    change AnalyticAt ℝ (ev ∘ fderiv ℝ f) p
    exact (ev.analyticAt (fderiv ℝ f p)).comp hf.fderiv
  have heq :
      (fun qet ↦ fderiv ℝ f qet (0, 1)) =ᶠ[nhds p]
        (fun qet ↦ deriv (fun t ↦ f (qet.1, t)) qet.2) := by
    filter_upwards [hf.eventually_analyticAt] with qet hqet
    simpa [Function.comp_def] using
      (AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hqet)
  exact hraw.congr heq

/-- Every retained Hopf configuration admits a positive
finite elevation scale at which the displaced critical point, the Hopf equation and derivative, all phase weights, and both Schur-complement
kernel denominators hold simultaneously. The displaced family parameter
can moreover be selected inside any prescribed neighbourhood 
parameter. -/
theorem SpectralElevatableHopfConfiguration.exists_positiveHopfElevationPoint_in
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {U : Set ℝ} (hU : U ∈ nhds source.parameter) :
    ∃ point : SpectralPositiveHopfElevationPoint source,
      point.parameter ∈ U := by
  let carrier := spectralParametricNormalizedTangentJetCarrier source
  rcases source.exists_parametricCriticalBranch with
    ⟨critical, hcriticalBase, hcriticalAnalytic, hcriticalZero⟩
  let criticalHopf : SpectralNormalizedCriticalHopfGerm source :=
    { criticalMap := spectralNormalizedCriticalMap carrier
      critical := critical
      critical_analyticAt := hcriticalAnalytic
      critical_zero := hcriticalZero
      hopfFunctional := spectralParametricCriticalHopfFunctional carrier
      hopf_along_analyticAt :=
        spectralParametricCriticalHopfFunctional_along_analyticAt
          carrier hcriticalAnalytic hcriticalBase
      hopf_zeroSlice :=
        spectralParametricCriticalHopfFunctional_branch_zeroSlice_eventuallyEq_retained
          carrier hcriticalBase hcriticalAnalytic hcriticalZero }
  rcases criticalHopf.exists_hopfZeroBranch with
    ⟨qBranch, hqBase, hqAnalytic, hhopf⟩
  let pCurve : ℝ → ℝ × ℝ := fun epsilon ↦
    (qBranch epsilon, epsilon)
  have hpCurve : Tendsto pCurve (nhds 0) (nhds (source.parameter, 0)) := by
    have hqTendsto : Tendsto qBranch (nhds 0) (nhds source.parameter) := by
      rw [← hqBase]
      exact hqAnalytic.continuousAt
    exact hqTendsto.prodMk_nhds continuousAt_id.tendsto
  have hqTendsto : Tendsto qBranch (nhds 0) (nhds source.parameter) := by
    rw [← hqBase]
    exact hqAnalytic.continuousAt
  have hparameterInU : ∀ᶠ epsilon in nhds 0, qBranch epsilon ∈ U :=
    hqTendsto.eventually hU
  let aCurve : ℝ → ℝ := fun epsilon ↦ critical (pCurve epsilon) 0
  have hcriticalCurve : Tendsto (fun epsilon ↦ critical (pCurve epsilon))
      (nhds 0) (nhds (spectralCriticalVariableValue source)) := by
    have h := hcriticalAnalytic.continuousAt.tendsto.comp hpCurve
    rw [hcriticalBase] at h
    simpa [Function.comp_def] using h
  have hcriticalPointCurve : Tendsto
      (fun epsilon ↦ (pCurve epsilon, critical (pCurve epsilon)))
      (nhds 0)
      (nhds ((source.parameter, 0),
        spectralCriticalVariableValue source)) :=
    hpCurve.prodMk_nhds hcriticalCurve
  have hcriticalMapAnalyticAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ (spectralNormalizedCriticalMap carrier)
        (pCurve epsilon, critical (pCurve epsilon)) :=
    hcriticalPointCurve.eventually
      (spectralNormalizedCriticalMap_analyticAt carrier
        ).eventually_analyticAt
  have haCurve : Tendsto aCurve (nhds 0)
      (nhds (source.germ.recovery source.parameter)) := by
    have h := tendsto_pi_nhds.mp hcriticalCurve (0 : Fin 3)
    simpa [aCurve, spectralCriticalVariableValue] using h
  have hparameterInterior : ∀ᶠ epsilon in nhds 0,
      qBranch epsilon ∈ interior source.parameterDomain := by
    have hbase : source.parameter ∈ interior source.parameterDomain :=
      mem_interior_iff_mem_nhds.mpr source.parameterDomain_mem_nhds
    exact hqTendsto.eventually (isOpen_interior.mem_nhds hbase)
  have hrecoveryInterior : ∀ᶠ epsilon in nhds 0,
      aCurve epsilon ∈ interior source.recoveryDomain := by
    have hbase : source.germ.recovery source.parameter ∈
        interior source.recoveryDomain :=
      mem_interior_iff_mem_nhds.mpr source.recoveryDomain_mem_nhds
    exact haCurve.eventually (isOpen_interior.mem_nhds hbase)
  have hPcoeff : ∀ᶠ epsilon in nhds 0, ∀ k : Fin (r + 1),
      AnalyticAt ℝ (fun q ↦ (source.P q).coeff (k : ℕ))
        (qBranch epsilon) := by
    rw [Filter.eventually_all]
    intro k
    exact hqTendsto.eventually
      (source.P_coeff_analyticAt (k : ℕ)).eventually_analyticAt
  have hQcoeff : ∀ᶠ epsilon in nhds 0, ∀ k : Fin (r + 1),
      AnalyticAt ℝ (fun q ↦ (source.Q q).coeff (k : ℕ))
        (qBranch epsilon) := by
    rw [Filter.eventually_all]
    intro k
    exact hqTendsto.eventually
      (source.Q_coeff_analyticAt (k : ℕ)).eventually_analyticAt
  have hcriticalAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ critical (pCurve epsilon) :=
    hpCurve.eventually hcriticalAnalytic.eventually_analyticAt
  let qaeCurve : ℝ → (ℝ × ℝ) × ℝ := fun epsilon ↦
    ((qBranch epsilon, aCurve epsilon), epsilon)
  have hqaeCurve : Tendsto qaeCurve (nhds 0)
      (nhds ((source.parameter, source.germ.recovery source.parameter), 0)) := by
    have hqTendsto : Tendsto qBranch (nhds 0) (nhds source.parameter) := by
      rw [← hqBase]
      exact hqAnalytic.continuousAt
    exact (hqTendsto.prodMk_nhds haCurve).prodMk_nhds
      continuousAt_id.tendsto
  have hnormalizedPRecovery : ∀ᶠ epsilon in nhds 0,
      spectralParametricNormalizedPValue source (qaeCurve epsilon)
          (aCurve epsilon) ≠ 0 := by
    have ht : AnalyticAt ℝ
        (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2)
        ((source.parameter, source.germ.recovery source.parameter), 0) :=
      analyticAt_snd.comp analyticAt_fst
    have hanalytic := spectralParametricNormalizedPValue_analyticAt_comp
      source (source.germ.recovery source.parameter) ht
    have hbase : spectralParametricNormalizedPValue source
        ((source.parameter, source.germ.recovery source.parameter), 0)
        (source.germ.recovery source.parameter) ≠ 0 := by
      simpa using source.P_recovery_ne
    simpa [qaeCurve] using hqaeCurve.eventually
      (hanalytic.continuousAt.eventually_ne hbase)
  have hnormalizedQRecovery : ∀ᶠ epsilon in nhds 0,
      spectralParametricNormalizedQValue source (qaeCurve epsilon)
          (aCurve epsilon) ≠ 0 := by
    have ht : AnalyticAt ℝ
        (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2)
        ((source.parameter, source.germ.recovery source.parameter), 0) :=
      analyticAt_snd.comp analyticAt_fst
    have hanalytic := spectralParametricNormalizedQValue_analyticAt_comp
      source (source.germ.recovery source.parameter) ht
    have hbase : spectralParametricNormalizedQValue source
        ((source.parameter, source.germ.recovery source.parameter), 0)
        (source.germ.recovery source.parameter) ≠ 0 := by
      simpa using source.Q_recovery_ne
    simpa [qaeCurve] using hqaeCurve.eventually
      (hanalytic.continuousAt.eventually_ne hbase)
  have hparameter :=
    (show Tendsto qBranch (nhds 0) (nhds source.parameter) by
      rw [← hqBase]
      exact hqAnalytic.continuousAt).eventually source.parameterDomain_mem_nhds
  have hdiscAnalytic : AnalyticAt ℝ
      (fun p ↦ spectralParametricCriticalThetaDiscriminant carrier
        (p, critical p)) (source.parameter, 0) := by
    have hdisc :=
      (spectralParametricCriticalSpectralInvariants_analyticAt carrier).2.2.1
    exact hdisc.comp_of_eq (analyticAt_id.prod hcriticalAnalytic)
      (by simp [hcriticalBase])
  have hdiscBase :
      spectralParametricCriticalThetaDiscriminant carrier
          ((source.parameter, 0), critical (source.parameter, 0)) < 0 := by
    rw [hcriticalBase, spectralCriticalThetaDiscriminant_base]
    exact source.hopfCharacteristic.discriminant_neg
  have hdisc := hpCurve.eventually
    (hdiscAnalytic.continuousAt.eventually_lt_const hdiscBase)
  have hamplitude : ∀ᶠ epsilon in nhds 0, ∀ g : Fin 2,
      0 < spectralCriticalAmplitudes (critical (pCurve epsilon)) g := by
    rw [Filter.eventually_all]
    intro g
    fin_cases g
    · have hg := tendsto_pi_nhds.mp hcriticalCurve (1 : Fin 3)
      simpa [spectralCriticalAmplitudes,
        spectralCriticalVariableValue] using
          hg.eventually_const_lt (source.amplitude_pos (0 : Fin 2))
    · have hg := tendsto_pi_nhds.mp hcriticalCurve (2 : Fin 3)
      simpa [spectralCriticalAmplitudes,
        spectralCriticalVariableValue] using
          hg.eventually_const_lt (source.amplitude_pos (1 : Fin 2))
  have hboundedP : ∀ᶠ epsilon in nhds 0, ∀ i : Fin (r + 2),
      0 < spectralParametricBoundedPhaseWeightP source i
        (qaeCurve epsilon) := by
    rw [Filter.eventually_all]
    intro i
    have h := (spectralParametricBoundedPhaseWeightP_analyticAt source
      (source.germ.recovery source.parameter) i).continuousAt.tendsto.comp
        hqaeCurve
    have hbase : 0 < spectralParametricBoundedPhaseWeightP source i
        ((source.parameter, source.germ.recovery source.parameter), 0) := by
      simpa using source.phaseP_pos i
    exact h.eventually_const_lt hbase
  have hboundedQ : ∀ᶠ epsilon in nhds 0, ∀ i : Fin (r + 2),
      0 < spectralParametricBoundedPhaseWeightQ source i
        (qaeCurve epsilon) := by
    rw [Filter.eventually_all]
    intro i
    have h := (spectralParametricBoundedPhaseWeightQ_analyticAt source
      (source.germ.recovery source.parameter) i).continuousAt.tendsto.comp
        hqaeCurve
    have hbase : 0 < spectralParametricBoundedPhaseWeightQ source i
        ((source.parameter, source.germ.recovery source.parameter), 0) := by
      simpa using source.phaseQ_pos i
    exact h.eventually_const_lt hbase
  have hfarP : ∀ᶠ epsilon in nhds 0,
      0 < spectralParametricScaledFarPhaseWeightP source
        (qaeCurve epsilon) := by
    have h := (spectralParametricScaledFarPhaseWeightP_analyticAt source
      (source.germ.recovery source.parameter)).continuousAt.tendsto.comp
        hqaeCurve
    exact h.eventually_const_lt (by simpa using source.C0_pos)
  have hfarQ : ∀ᶠ epsilon in nhds 0,
      0 < spectralParametricScaledFarPhaseWeightQ source
        (qaeCurve epsilon) := by
    have h := (spectralParametricScaledFarPhaseWeightQ_analyticAt source
      (source.germ.recovery source.parameter)).continuousAt.tendsto.comp
        hqaeCurve
    exact h.eventually_const_lt (by norm_num)
  have hequalityRoot : ∀ᶠ qe in nhds (source.parameter, 0),
      Function.Injective (spectralParametricEqualityRoot source qe) := by
    unfold spectralParametricEqualityRoot
    exact oneStepParametricElevationOldRootFamily_eventually_injective
      (fun i ↦ source.evalP_analyticAt (source.equalityRoot i))
      (fun i ↦ source.evalQ_analyticAt (source.equalityRoot i))
      (fun i ↦ by
        simpa [parameterizedPolynomialEval,
          SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
          using source.scalarFactorAtParameter.root_simple i)
      source.equalityRoot_injective
  have hequalitySheet : ∀ᶠ qe in nhds (source.parameter, 0), ∀ i,
      oneStepParametricElevationSheetResidual
          (parameterizedPolynomialEval source.P)
          (parameterizedPolynomialEval source.Q) source.C0 1
          (qe, spectralParametricEqualityRoot source qe i) = 0 := by
    unfold spectralParametricEqualityRoot
    apply oneStepParametricElevationOldRootFamily_eventually_eq_zero
      (fun i ↦ source.evalP_analyticAt (source.equalityRoot i))
      (fun i ↦ source.evalQ_analyticAt (source.equalityRoot i))
    · intro i
      simpa [parameterizedPolynomialEval,
        SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
        using source.scalarFactorAtParameter.root_eq i
  have hleftNewRoot : ∀ᶠ qe in nhds (source.parameter, 0),
      oneStepParametricLeftNewRootResidual r
          (spectralParametricHomogenizedEvalP source)
          (spectralParametricHomogenizedEvalQ source) source.C0 1
          (qe, spectralParametricLeftNewRootDisplacement source qe) = 0 := by
    unfold spectralParametricLeftNewRootDisplacement
    exact oneStepParametricLeftNewRootDisplacement_eventually_eq_zero
      source.restart_ge_two _ _ source.C0 1 source.parameter _ _ _ _
  have hrightNewRoot : ∀ᶠ qe in nhds (source.parameter, 0),
      oneStepParametricRightNewRootResidual r
          (spectralParametricHomogenizedEvalP source)
          (spectralParametricHomogenizedEvalQ source) source.C0 1
          (qe, spectralParametricRightNewRootDisplacement source qe) = 0 := by
    unfold spectralParametricRightNewRootDisplacement
    exact oneStepParametricRightNewRootDisplacement_eventually_eq_zero
      source.restart_ge_two _ _ source.C0 1 source.parameter _ _ _ _
  have hleftNegative : ∀ᶠ qe in nhds (source.parameter, 0),
      spectralParametricLeftNewRootDisplacement source qe < 0 :=
    (spectralParametricLeftNewRootDisplacement_analyticAt source
      ).continuousAt.eventually_lt_const (by
        simpa using neg_lt_zero.mpr source.C0_pos)
  have hrightPositive : ∀ᶠ qe in nhds (source.parameter, 0),
      0 < spectralParametricRightNewRootDisplacement source qe :=
    (spectralParametricRightNewRootDisplacement_analyticAt source
      ).continuousAt.eventually_const_lt (by simpa using source.C0_pos)
  have holdScaled : ∀ᶠ qe in nhds (source.parameter, 0), ∀ i,
      qe.2 * spectralParametricEqualityRoot source qe i <
        1 + qe.2 ^ (2 * r - 1) *
          spectralParametricLeftNewRootDisplacement source qe := by
    rw [Filter.eventually_all]
    intro i
    have hroot := tendsto_pi_nhds.mp
      (spectralParametricEqualityRoot_analyticAt source
        ).continuousAt.tendsto i
    have hleft :=
      (spectralParametricLeftNewRootDisplacement_analyticAt source
        ).continuousAt.tendsto
    have hzero : 2 * r - 1 ≠ 0 := by
      have hr := source.restart_ge_four
      omega
    have hlhs : Tendsto
        (fun qe : ℝ × ℝ ↦
          qe.2 * spectralParametricEqualityRoot source qe i)
        (nhds (source.parameter, 0)) (nhds 0) := by
      have hepsilonTendsto : Tendsto (fun qe : ℝ × ℝ ↦ qe.2)
          (nhds (source.parameter, 0)) (nhds 0) := continuousAt_snd
      simpa using hepsilonTendsto.mul hroot
    have hrhs : Tendsto
        (fun qe : ℝ × ℝ ↦
          1 + qe.2 ^ (2 * r - 1) *
            spectralParametricLeftNewRootDisplacement source qe)
        (nhds (source.parameter, 0)) (nhds 1) := by
      have hpowZero : Tendsto (fun qe : ℝ × ℝ ↦ qe.2 ^ (2 * r - 1))
          (nhds (source.parameter, 0)) (nhds 0) := by
        have hepsilonTendsto : Tendsto (fun qe : ℝ × ℝ ↦ qe.2)
            (nhds (source.parameter, 0)) (nhds 0) := continuousAt_snd
        simpa [hzero] using hepsilonTendsto.pow (2 * r - 1)
      simpa using tendsto_const_nhds.add (hpowZero.mul hleft)
    exact hlhs.eventually_lt hrhs (by norm_num)
  have hexternalRoot : ∀ᶠ qe in nhds (source.parameter, 0),
      Function.Injective (spectralParametricExternalRoot source qe) := by
    unfold spectralParametricExternalRoot
    exact oneStepParametricElevationOldRootFamily_eventually_injective
      (fun g ↦ source.evalP_analyticAt
        (source.germ.externalRoot source.parameter g))
      (fun g ↦ source.evalQ_analyticAt
        (source.germ.externalRoot source.parameter g))
      (fun g ↦ by
        simpa [parameterizedPolynomialEval] using
          source.externalRoot_simple_on source.parameter source.parameter_mem g)
      (source.externalRoot_injective_on source.parameter source.parameter_mem)
  have hexternalSheet : ∀ᶠ qe in nhds (source.parameter, 0), ∀ g,
      oneStepParametricElevationSheetResidual
          (parameterizedPolynomialEval source.P)
          (parameterizedPolynomialEval source.Q) source.C0 (-1)
          (qe, spectralParametricExternalRoot source qe g) = 0 := by
    unfold spectralParametricExternalRoot
    apply oneStepParametricElevationOldRootFamily_eventually_eq_zero
      (fun g ↦ source.evalP_analyticAt
        (source.germ.externalRoot source.parameter g))
      (fun g ↦ source.evalQ_analyticAt
        (source.germ.externalRoot source.parameter g))
    · intro g
      simpa [parameterizedPolynomialEval] using
        source.external_sheet_on source.parameter source.parameter_mem g
  have hexternalSimple : ∀ᶠ qe in nhds (source.parameter, 0), ∀ g,
      deriv (fun t ↦ oneStepParametricElevationSheetResidual
          (parameterizedPolynomialEval source.P)
          (parameterizedPolynomialEval source.Q) source.C0 (-1)
          (qe, t))
        (spectralParametricExternalRoot source qe g) ≠ 0 := by
    rw [Filter.eventually_all]
    intro g
    let residual := oneStepParametricElevationSheetResidual
      (parameterizedPolynomialEval source.P)
      (parameterizedPolynomialEval source.Q) source.C0 (-1)
    let x := source.germ.externalRoot source.parameter g
    have hresidual : AnalyticAt ℝ residual ((source.parameter, 0), x) :=
      oneStepParametricElevationSheetResidual_analyticAt
        (source.evalP_analyticAt x) (source.evalQ_analyticAt x)
    have hroot : AnalyticAt ℝ
        (fun qe ↦ spectralParametricExternalRoot source qe g)
        (source.parameter, 0) := by
      let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) g
      change AnalyticAt ℝ
        (proj ∘ spectralParametricExternalRoot source)
          (source.parameter, 0)
      exact (proj.analyticAt _).comp
        (spectralParametricExternalRoot_analyticAt source)
    have harg : AnalyticAt ℝ
        (fun qe ↦ (qe,
          spectralParametricExternalRoot source qe g))
        (source.parameter, 0) := analyticAt_id.prod hroot
    have hderiv : AnalyticAt ℝ
        (fun qe ↦ deriv (fun t ↦ residual (qe, t))
          (spectralParametricExternalRoot source qe g))
        (source.parameter, 0) :=
      (spectralAnalyticAt_deriv_last_positiveHopf hresidual).comp_of_eq
        harg (by simp [x])
    have hbase : deriv (fun t ↦ residual ((source.parameter, 0), t)) x ≠
        0 := by
      have hslice : (fun t ↦ residual ((source.parameter, 0), t)) =
          fun t ↦ (source.P source.parameter).eval t *
            (source.Q source.parameter).eval t + source.C0 := by
        funext t
        simp [residual, oneStepParametricElevationSheetResidual,
          parameterizedPolynomialEval]
      rw [hslice]
      simpa using source.externalRoot_simple_on source.parameter
        source.parameter_mem g
    have hbase' : deriv (fun t ↦ residual ((source.parameter, 0), t))
        (spectralParametricExternalRoot source
          (source.parameter, 0) g) ≠ 0 := by
      simpa [x] using hbase
    simpa [residual] using hderiv.continuousAt.eventually_ne hbase'
  have hexternalRecovery : ∀ᶠ qe in nhds (source.parameter, 0), ∀ g,
      spectralParametricExternalRoot source qe g ≠ critical qe 0 := by
    rw [Filter.eventually_all]
    intro g
    have hroot : AnalyticAt ℝ
        (fun qe ↦ spectralParametricExternalRoot source qe g)
        (source.parameter, 0) := by
      let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) g
      change AnalyticAt ℝ
        (proj ∘ spectralParametricExternalRoot source)
          (source.parameter, 0)
      exact (proj.analyticAt _).comp
        (spectralParametricExternalRoot_analyticAt source)
    let proj : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
    have hcriticalCoord : AnalyticAt ℝ (fun qe ↦ critical qe 0)
        (source.parameter, 0) := by
      change AnalyticAt ℝ (proj ∘ critical) (source.parameter, 0)
      exact (proj.analyticAt _).comp hcriticalAnalytic
    have hdiff := hroot.sub hcriticalCoord
    have hbase : spectralParametricExternalRoot source
          (source.parameter, 0) g - critical (source.parameter, 0) 0 ≠ 0 := by
      rw [hcriticalBase, spectralParametricExternalRoot_base]
      exact sub_ne_zero.mpr (by
        simpa [spectralCriticalVariableValue] using
          source.recovery_external_ne g)
    simpa only [Pi.sub_apply, sub_ne_zero] using
      hdiff.continuousAt.eventually_ne hbase
  have hdetPAnalytic : AnalyticAt ℝ (fun qae ↦
      (spectralParametricBoundedKernelGramP source qae).det)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
    apply spectralAnalyticAt_matrixDet_positiveHopf
    intro i j
    exact spectralParametricBoundedKernelGramP_analyticAt source
      (source.germ.recovery source.parameter) i j
  have hdetQAnalytic : AnalyticAt ℝ (fun qae ↦
      (spectralParametricBoundedKernelGramQ source qae).det)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
    apply spectralAnalyticAt_matrixDet_positiveHopf
    intro i j
    exact spectralParametricBoundedKernelGramQ_analyticAt source
      (source.germ.recovery source.parameter) i j
  have hregular : ∀ᶠ epsilon in nhds 0,
      (spectralParametricBoundedKernelGramP source
          (qaeCurve epsilon)).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorP source
          (qaeCurve epsilon) ≠ 0 ∧
      (spectralParametricBoundedKernelGramQ source
          (qaeCurve epsilon)).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorQ source
          (qaeCurve epsilon) ≠ 0 := by
    have hdetPBase : (spectralParametricBoundedKernelGramP source
        ((source.parameter, source.germ.recovery source.parameter), 0)).det ≠ 0 := by
      rw [spectralParametricBoundedKernelGramP_base]
      exact spectralCoreMomentGramP_det_ne_zero source
    have hdetQBase : (spectralParametricBoundedKernelGramQ source
        ((source.parameter, source.germ.recovery source.parameter), 0)).det ≠ 0 := by
      rw [spectralParametricBoundedKernelGramQ_base]
      exact spectralCoreMomentGramQ_det_ne_zero source
    have hdenPBase : spectralParametricScaledKernelSchurDenominatorP source
        ((source.parameter, source.germ.recovery source.parameter), 0) ≠ 0 := by
      rw [spectralParametricScaledKernelSchurDenominatorP_base]
      exact source.C0_pos.ne'
    have hdenQBase : spectralParametricScaledKernelSchurDenominatorQ source
        ((source.parameter, source.germ.recovery source.parameter), 0) ≠ 0 := by
      rw [spectralParametricScaledKernelSchurDenominatorQ_base]
      norm_num
    filter_upwards [hqaeCurve.eventually
        (hdetPAnalytic.continuousAt.eventually_ne hdetPBase),
      hqaeCurve.eventually
        ((spectralParametricScaledKernelSchurDenominatorP_analyticAt source
          ).continuousAt.eventually_ne hdenPBase),
      hqaeCurve.eventually
        (hdetQAnalytic.continuousAt.eventually_ne hdetQBase),
      hqaeCurve.eventually
        ((spectralParametricScaledKernelSchurDenominatorQ_analyticAt source
          ).continuousAt.eventually_ne hdenQBase)] with epsilon hGP hDP hGQ hDQ
    exact ⟨hGP, hDP, hGQ, hDQ⟩
  have hboundedPAnalyticAt : ∀ᶠ epsilon in nhds 0,
      ∀ i : Fin (r + 2), AnalyticAt ℝ
        (spectralParametricBoundedPhaseWeightP source i)
          (qaeCurve epsilon) := by
    rw [Filter.eventually_all]
    intro i
    exact hqaeCurve.eventually
      (spectralParametricBoundedPhaseWeightP_analyticAt source
        (source.germ.recovery source.parameter) i).eventually_analyticAt
  have hboundedQAnalyticAt : ∀ᶠ epsilon in nhds 0,
      ∀ i : Fin (r + 2), AnalyticAt ℝ
        (spectralParametricBoundedPhaseWeightQ source i)
          (qaeCurve epsilon) := by
    rw [Filter.eventually_all]
    intro i
    exact hqaeCurve.eventually
      (spectralParametricBoundedPhaseWeightQ_analyticAt source
        (source.germ.recovery source.parameter) i).eventually_analyticAt
  have hfarPAnalyticAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ (spectralParametricScaledFarPhaseWeightP source)
        (qaeCurve epsilon) :=
    hqaeCurve.eventually
      (spectralParametricScaledFarPhaseWeightP_analyticAt source
        (source.germ.recovery source.parameter)).eventually_analyticAt
  have hfarQAnalyticAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ (spectralParametricScaledFarPhaseWeightQ source)
        (qaeCurve epsilon) :=
    hqaeCurve.eventually
      (spectralParametricScaledFarPhaseWeightQ_analyticAt source
        (source.germ.recovery source.parameter)).eventually_analyticAt
  have hphaseLocal : ∀ᶠ epsilon in nhds 0,
      ∀ᶠ qae in nhds (qaeCurve epsilon),
        (∀ i : Fin (r + 2),
          0 < spectralParametricBoundedPhaseWeightP source i qae) ∧
        (∀ i : Fin (r + 2),
          0 < spectralParametricBoundedPhaseWeightQ source i qae) ∧
        0 < spectralParametricScaledFarPhaseWeightP source qae ∧
        0 < spectralParametricScaledFarPhaseWeightQ source qae := by
    filter_upwards [hboundedP, hboundedQ, hfarP, hfarQ,
      hboundedPAnalyticAt, hboundedQAnalyticAt,
      hfarPAnalyticAt, hfarQAnalyticAt] with epsilon hP hQ hfarP hfarQ
        hPAnalytic hQAnalytic hfarPAnalytic hfarQAnalytic
    have hPLocal : ∀ᶠ qae in nhds (qaeCurve epsilon),
        ∀ i : Fin (r + 2),
          0 < spectralParametricBoundedPhaseWeightP source i qae := by
      rw [Filter.eventually_all]
      intro i
      exact (hPAnalytic i).continuousAt.eventually_const_lt (hP i)
    have hQLocal : ∀ᶠ qae in nhds (qaeCurve epsilon),
        ∀ i : Fin (r + 2),
          0 < spectralParametricBoundedPhaseWeightQ source i qae := by
      rw [Filter.eventually_all]
      intro i
      exact (hQAnalytic i).continuousAt.eventually_const_lt (hQ i)
    filter_upwards [hPLocal, hQLocal,
      hfarPAnalytic.continuousAt.eventually_const_lt hfarP,
      hfarQAnalytic.continuousAt.eventually_const_lt hfarQ] with
        qae hPAt hQAt hfarPAt hfarQAt
    exact ⟨hPAt, hQAt, hfarPAt, hfarQAt⟩
  have hdetPAnalyticAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ (fun qae ↦
        (spectralParametricBoundedKernelGramP source qae).det)
        (qaeCurve epsilon) :=
    hqaeCurve.eventually hdetPAnalytic.eventually_analyticAt
  have hdetQAnalyticAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ (fun qae ↦
        (spectralParametricBoundedKernelGramQ source qae).det)
        (qaeCurve epsilon) :=
    hqaeCurve.eventually hdetQAnalytic.eventually_analyticAt
  have hdenPAnalyticAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ
        (spectralParametricScaledKernelSchurDenominatorP source)
          (qaeCurve epsilon) :=
    hqaeCurve.eventually
      (spectralParametricScaledKernelSchurDenominatorP_analyticAt source
        ).eventually_analyticAt
  have hdenQAnalyticAt : ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ
        (spectralParametricScaledKernelSchurDenominatorQ source)
          (qaeCurve epsilon) :=
    hqaeCurve.eventually
      (spectralParametricScaledKernelSchurDenominatorQ_analyticAt source
        ).eventually_analyticAt
  have hregularLocal : ∀ᶠ epsilon in nhds 0,
      ∀ᶠ qae in nhds (qaeCurve epsilon),
        (spectralParametricBoundedKernelGramP source qae).det ≠ 0 ∧
        spectralParametricScaledKernelSchurDenominatorP source qae ≠ 0 ∧
        (spectralParametricBoundedKernelGramQ source qae).det ≠ 0 ∧
        spectralParametricScaledKernelSchurDenominatorQ source qae ≠ 0 := by
    filter_upwards [hregular, hdetPAnalyticAt, hdenPAnalyticAt,
      hdetQAnalyticAt, hdenQAnalyticAt] with epsilon hregularAt
        hGPAnalytic hDPAnalytic hGQAnalytic hDQAnalytic
    filter_upwards [hGPAnalytic.continuousAt.eventually_ne hregularAt.1,
      hDPAnalytic.continuousAt.eventually_ne hregularAt.2.1,
      hGQAnalytic.continuousAt.eventually_ne hregularAt.2.2.1,
      hDQAnalytic.continuousAt.eventually_ne hregularAt.2.2.2] with
        qae hGP hDP hGQ hDQ
    exact ⟨hGP, hDP, hGQ, hDQ⟩
  have hwithin : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 := inf_le_left
  have hall : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < epsilon ∧
      criticalHopf.criticalMap
          ((qBranch epsilon, epsilon),
            criticalHopf.critical (qBranch epsilon, epsilon)) = 0 ∧
      criticalHopf.hopfFunctional
          ((qBranch epsilon, epsilon),
            criticalHopf.critical (qBranch epsilon, epsilon)) = 0 ∧
      deriv (fun q ↦ criticalHopf.hopfFunctional
          ((q, epsilon), criticalHopf.critical (q, epsilon)))
        (qBranch epsilon) ≠ 0 ∧
      qBranch epsilon ∈ source.parameterDomain ∧
      qBranch epsilon ∈ interior source.parameterDomain ∧
      aCurve epsilon ∈ interior source.recoveryDomain ∧
      spectralParametricNormalizedPValue source (qaeCurve epsilon)
          (aCurve epsilon) ≠ 0 ∧
      spectralParametricNormalizedQValue source (qaeCurve epsilon)
          (aCurve epsilon) ≠ 0 ∧
      (∀ k : Fin (r + 1), AnalyticAt ℝ
        (fun q ↦ (source.P q).coeff (k : ℕ)) (qBranch epsilon)) ∧
      (∀ k : Fin (r + 1), AnalyticAt ℝ
        (fun q ↦ (source.Q q).coeff (k : ℕ)) (qBranch epsilon)) ∧
      AnalyticAt ℝ critical (pCurve epsilon) ∧
      spectralParametricCriticalThetaDiscriminant carrier
          ((qBranch epsilon, epsilon), critical (pCurve epsilon)) < 0 ∧
      (∀ g : Fin 2,
        0 < spectralCriticalAmplitudes (critical (pCurve epsilon)) g) ∧
      (∀ i : Fin (r + 2),
        0 < spectralParametricBoundedPhaseWeightP source i
          (qaeCurve epsilon)) ∧
      (∀ i : Fin (r + 2),
        0 < spectralParametricBoundedPhaseWeightQ source i
          (qaeCurve epsilon)) ∧
      0 < spectralParametricScaledFarPhaseWeightP source
          (qaeCurve epsilon) ∧
      0 < spectralParametricScaledFarPhaseWeightQ source
          (qaeCurve epsilon) ∧
      Function.Injective
          (spectralParametricEqualityRoot source (pCurve epsilon)) ∧
      (∀ i, oneStepParametricElevationSheetResidual
          (parameterizedPolynomialEval source.P)
          (parameterizedPolynomialEval source.Q) source.C0 1
          (pCurve epsilon,
            spectralParametricEqualityRoot source
              (pCurve epsilon) i) = 0) ∧
      oneStepParametricLeftNewRootResidual r
          (spectralParametricHomogenizedEvalP source)
          (spectralParametricHomogenizedEvalQ source) source.C0 1
          (pCurve epsilon,
            spectralParametricLeftNewRootDisplacement source
              (pCurve epsilon)) = 0 ∧
      oneStepParametricRightNewRootResidual r
          (spectralParametricHomogenizedEvalP source)
          (spectralParametricHomogenizedEvalQ source) source.C0 1
          (pCurve epsilon,
            spectralParametricRightNewRootDisplacement source
              (pCurve epsilon)) = 0 ∧
      0 < spectralParametricRightNewRootDisplacement source
          (pCurve epsilon) ∧
      (∀ i, spectralParametricEqualityRoot source
          (pCurve epsilon) i <
        spectralParametricLeftNewRoot source (pCurve epsilon)) ∧
      spectralParametricLeftNewRoot source (pCurve epsilon) <
        spectralParametricRightNewRoot source (pCurve epsilon) ∧
      Function.Injective
          (spectralParametricExternalRoot source (pCurve epsilon)) ∧
      (∀ g, oneStepParametricElevationSheetResidual
          (parameterizedPolynomialEval source.P)
          (parameterizedPolynomialEval source.Q) source.C0 (-1)
          (pCurve epsilon,
            spectralParametricExternalRoot source
              (pCurve epsilon) g) = 0) ∧
      (∀ g, deriv (fun t ↦ oneStepParametricElevationSheetResidual
          (parameterizedPolynomialEval source.P)
          (parameterizedPolynomialEval source.Q) source.C0 (-1)
          (pCurve epsilon, t))
        (spectralParametricExternalRoot source
          (pCurve epsilon) g) ≠ 0) ∧
      (∀ g, spectralParametricExternalRoot source
          (pCurve epsilon) g ≠ critical (pCurve epsilon) 0) ∧
      ((spectralParametricBoundedKernelGramP source
          (qaeCurve epsilon)).det ≠ 0 ∧
        spectralParametricScaledKernelSchurDenominatorP source
          (qaeCurve epsilon) ≠ 0 ∧
        (spectralParametricBoundedKernelGramQ source
          (qaeCurve epsilon)).det ≠ 0 ∧
        spectralParametricScaledKernelSchurDenominatorQ source
          (qaeCurve epsilon) ≠ 0) := by
    filter_upwards [self_mem_nhdsWithin,
      hhopf.filter_mono hwithin, hparameter.filter_mono hwithin,
      hparameterInterior.filter_mono hwithin,
      hrecoveryInterior.filter_mono hwithin,
      hnormalizedPRecovery.filter_mono hwithin,
      hnormalizedQRecovery.filter_mono hwithin,
      hPcoeff.filter_mono hwithin, hQcoeff.filter_mono hwithin,
      hcriticalAt.filter_mono hwithin,
      hdisc.filter_mono hwithin, hamplitude.filter_mono hwithin,
      hboundedP.filter_mono hwithin, hboundedQ.filter_mono hwithin,
      hfarP.filter_mono hwithin, hfarQ.filter_mono hwithin,
      (hpCurve.eventually hequalityRoot).filter_mono hwithin,
      (hpCurve.eventually hequalitySheet).filter_mono hwithin,
      (hpCurve.eventually hleftNewRoot).filter_mono hwithin,
      (hpCurve.eventually hrightNewRoot).filter_mono hwithin,
      (hpCurve.eventually hleftNegative).filter_mono hwithin,
      (hpCurve.eventually hrightPositive).filter_mono hwithin,
      (hpCurve.eventually holdScaled).filter_mono hwithin,
      (hpCurve.eventually hexternalRoot).filter_mono hwithin,
      (hpCurve.eventually hexternalSheet).filter_mono hwithin,
      (hpCurve.eventually hexternalSimple).filter_mono hwithin,
      (hpCurve.eventually hexternalRecovery).filter_mono hwithin,
      hregular.filter_mono hwithin] with epsilon hepsilon hhopfAt hparam
        hparamInterior hrecoveryInteriorAt hnormalizedPAt hnormalizedQAt
        hPcoeffAt hQcoeffAt hcriticalAtPoint
        hdiscAt hampAt hPAt hQAt hfarPAt hfarQAt heqInjective heqSheet
        hleftRoot hrightRoot hleftNeg hrightPos holdScale
        hextInjective hextSheet hextSimple hextRecovery hregularAt
    have hepsilon_pos : 0 < epsilon := by
      simpa only [Set.mem_Ioi] using hepsilon
    have hepsilon0 : epsilon ≠ 0 := hepsilon_pos.ne'
    have hpow : 0 < epsilon ^ (2 * r - 2) := pow_pos hepsilon_pos _
    have hpower : epsilon * epsilon ^ (2 * r - 2) =
        epsilon ^ (2 * r - 1) := by
      rw [← pow_succ']
      congr 1
      have hr := source.restart_ge_four
      omega
    have holdAt : ∀ i,
        spectralParametricEqualityRoot source (pCurve epsilon) i <
          spectralParametricLeftNewRoot source (pCurve epsilon) := by
      intro i
      have hmul : epsilon *
            spectralParametricEqualityRoot source (pCurve epsilon) i <
          epsilon * spectralParametricLeftNewRoot source
            (pCurve epsilon) := by
        calc
        epsilon * spectralParametricEqualityRoot source
              (pCurve epsilon) i <
            1 + epsilon ^ (2 * r - 1) *
              spectralParametricLeftNewRootDisplacement source
                (pCurve epsilon) := holdScale i
        _ = epsilon * spectralParametricLeftNewRoot source
              (pCurve epsilon) := by
            unfold spectralParametricLeftNewRoot
            dsimp only [pCurve, Prod.snd]
            rw [mul_add, mul_inv_cancel₀ hepsilon0, ← mul_assoc, hpower]
      exact lt_of_mul_lt_mul_left hmul hepsilon_pos.le
    have hlrAt :
        spectralParametricLeftNewRoot source (pCurve epsilon) <
          spectralParametricRightNewRoot source (pCurve epsilon) := by
      have hleftOffset : epsilon ^ (2 * r - 2) *
          spectralParametricLeftNewRootDisplacement source
            (pCurve epsilon) < 0 := mul_neg_of_pos_of_neg hpow hleftNeg
      have hrightOffset : 0 < epsilon ^ (2 * r - 2) *
          spectralParametricRightNewRootDisplacement source
            (pCurve epsilon) := mul_pos hpow hrightPos
      unfold spectralParametricLeftNewRoot
        spectralParametricRightNewRoot
      dsimp only [pCurve, Prod.snd]
      linarith
    exact ⟨hepsilon, hhopfAt.1, hhopfAt.2.1, hhopfAt.2.2,
      hparam, hparamInterior, hrecoveryInteriorAt, hnormalizedPAt,
      hnormalizedQAt, hPcoeffAt, hQcoeffAt,
      hcriticalAtPoint, hdiscAt, hampAt, hPAt, hQAt, hfarPAt, hfarQAt,
      heqInjective, heqSheet, hleftRoot, hrightRoot, hrightPos, holdAt, hlrAt,
      hextInjective, hextSheet, hextSimple, hextRecovery, hregularAt⟩
  have hcriticalLocal : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ᶠ p in nhds (pCurve epsilon),
        spectralNormalizedCriticalMap carrier (p, critical p) = 0 :=
    (hpCurve.eventually hcriticalZero.eventually_nhds).filter_mono hwithin
  have hbranchLocal : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      AnalyticAt ℝ (spectralParametricEqualityRoot source)
          (pCurve epsilon) ∧
      (∀ᶠ qe in nhds (pCurve epsilon), ∀ i,
        oneStepParametricElevationSheetResidual
            (parameterizedPolynomialEval source.P)
            (parameterizedPolynomialEval source.Q) source.C0 1
            (qe, spectralParametricEqualityRoot source qe i) = 0) ∧
      AnalyticAt ℝ (spectralParametricLeftNewRootDisplacement source)
          (pCurve epsilon) ∧
      (∀ᶠ qe in nhds (pCurve epsilon),
        oneStepParametricLeftNewRootResidual r
            (spectralParametricHomogenizedEvalP source)
            (spectralParametricHomogenizedEvalQ source) source.C0 1
            (qe, spectralParametricLeftNewRootDisplacement source qe) = 0) ∧
      AnalyticAt ℝ (spectralParametricRightNewRootDisplacement source)
          (pCurve epsilon) ∧
      (∀ᶠ qe in nhds (pCurve epsilon),
        oneStepParametricRightNewRootResidual r
            (spectralParametricHomogenizedEvalP source)
            (spectralParametricHomogenizedEvalQ source) source.C0 1
            (qe, spectralParametricRightNewRootDisplacement source qe) = 0) ∧
      AnalyticAt ℝ (spectralParametricExternalRoot source)
          (pCurve epsilon) ∧
      (∀ᶠ qe in nhds (pCurve epsilon), ∀ g,
        oneStepParametricElevationSheetResidual
            (parameterizedPolynomialEval source.P)
            (parameterizedPolynomialEval source.Q) source.C0 (-1)
            (qe, spectralParametricExternalRoot source qe g) = 0) ∧
      (∀ᶠ qae in nhds (qaeCurve epsilon),
        (∀ i : Fin (r + 2),
          0 < spectralParametricBoundedPhaseWeightP source i qae) ∧
        (∀ i : Fin (r + 2),
          0 < spectralParametricBoundedPhaseWeightQ source i qae) ∧
        0 < spectralParametricScaledFarPhaseWeightP source qae ∧
        0 < spectralParametricScaledFarPhaseWeightQ source qae) ∧
      (∀ᶠ qae in nhds (qaeCurve epsilon),
        (spectralParametricBoundedKernelGramP source qae).det ≠ 0 ∧
        spectralParametricScaledKernelSchurDenominatorP source qae ≠ 0 ∧
        (spectralParametricBoundedKernelGramQ source qae).det ≠ 0 ∧
        spectralParametricScaledKernelSchurDenominatorQ source qae ≠ 0) := by
    filter_upwards [
      (hpCurve.eventually
        (spectralParametricEqualityRoot_analyticAt source
          ).eventually_analyticAt).filter_mono hwithin,
      (hpCurve.eventually hequalitySheet.eventually_nhds).filter_mono hwithin,
      (hpCurve.eventually
        (spectralParametricLeftNewRootDisplacement_analyticAt source
          ).eventually_analyticAt).filter_mono hwithin,
      (hpCurve.eventually hleftNewRoot.eventually_nhds).filter_mono hwithin,
      (hpCurve.eventually
        (spectralParametricRightNewRootDisplacement_analyticAt source
          ).eventually_analyticAt).filter_mono hwithin,
      (hpCurve.eventually hrightNewRoot.eventually_nhds).filter_mono hwithin,
      (hpCurve.eventually
        (spectralParametricExternalRoot_analyticAt source
          ).eventually_analyticAt).filter_mono hwithin,
      (hpCurve.eventually hexternalSheet.eventually_nhds).filter_mono hwithin,
      hphaseLocal.filter_mono hwithin,
      hregularLocal.filter_mono hwithin]
      with epsilon heqAnalytic heqLocal hleftAnalytic hleftLocal
        hrightAnalytic hrightLocal hextAnalytic hextLocal hphaseAt hregularAt
    exact ⟨heqAnalytic, heqLocal, hleftAnalytic, hleftLocal,
      hrightAnalytic, hrightLocal, hextAnalytic, hextLocal,
      hphaseAt, hregularAt⟩
  have hqezOne : Tendsto (fun epsilon : ℝ ↦ (pCurve epsilon, (1 : ℝ)))
      (nhds 0) (nhds ((source.parameter, 0), (1 : ℝ))) :=
    hpCurve.prodMk_nhds continuousAt_const.tendsto
  have hqezZero : Tendsto (fun epsilon : ℝ ↦ (pCurve epsilon, (0 : ℝ)))
      (nhds 0) (nhds ((source.parameter, 0), (0 : ℝ))) :=
    hpCurve.prodMk_nhds continuousAt_const.tendsto
  have hnewCross : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      spectralParametricHomogenizedEvalP source
          (pCurve epsilon, 1) ≠ 0 ∧
        spectralParametricHomogenizedEvalQ source
          (pCurve epsilon, 0) ≠ 0 := by
    have hP : ∀ᶠ epsilon in nhds 0,
        spectralParametricHomogenizedEvalP source
            (pCurve epsilon, 1) ≠ 0 :=
      hqezOne.eventually
        ((spectralParametricHomogenizedEvalP_analyticAt source 1
          ).continuousAt.eventually_ne (by simp))
    have hQ : ∀ᶠ epsilon in nhds 0,
        spectralParametricHomogenizedEvalQ source
            (pCurve epsilon, 0) ≠ 0 :=
      hqezZero.eventually
        ((spectralParametricHomogenizedEvalQ_analyticAt source 0
          ).continuousAt.eventually_ne (by simp))
    exact (hP.and hQ).filter_mono hwithin
  rcases (((((hall.and (hcriticalMapAnalyticAt.filter_mono hwithin)).and
      hcriticalLocal).and hbranchLocal).and hnewCross).and
      (hparameterInU.filter_mono hwithin)).exists with
    ⟨epsilon, ⟨⟨⟨⟨⟨hallAt, hcriticalMapAnalyticAtPoint⟩,
      hcriticalLocalAt⟩,
      heqAnalyticAt, heqLocalAt, hleftAnalyticAt, hleftLocalAt,
      hrightAnalyticAt, hrightLocalAt, hextAnalyticAt, hextLocalAt,
      hphaseLocalAt, hregularLocalAt⟩,
      hPNewQ, hQNewP⟩, hparameterInUAt⟩⟩
  rcases hallAt with
    ⟨hepsilon, hcritical, hhopfZero, hhopfDeriv,
      hparameter, hparameterInterior, hrecoveryInteriorAt,
      hnormalizedPAt, hnormalizedQAt, hPcoeffAt, hQcoeffAt,
      hcriticalAtPoint,
      hdiscAt, hampAt, hPAt, hQAt, hfarPAt, hfarQAt,
      heqInjective, heqSheet, hleftRoot, hrightRoot, hrightPos, holdAt, hlrAt,
      hextInjective, hextSheet, hextSimple, hextRecovery,
      hGP, hDP, hGQ, hDQ⟩
  refine ⟨{
    critical := critical
    critical_base := hcriticalBase
    critical_analyticAt := hcriticalAnalytic
    epsilon := epsilon
    parameter := qBranch epsilon
    epsilon_pos := hepsilon
    parameter_mem := hparameter
    parameter_interior := hparameterInterior
    recovery_interior := hrecoveryInteriorAt
    normalized_P_recovery_ne := hnormalizedPAt
    normalized_Q_recovery_ne := hnormalizedQAt
    P_coeff_analyticAt := hPcoeffAt
    Q_coeff_analyticAt := hQcoeffAt
    homogenized_P_at_newQ_ne := hPNewQ
    homogenized_Q_at_newP_ne := hQNewP
    critical_analyticAt_at_point := hcriticalAtPoint
    normalized_criticalMap_analyticAt_at_point := by
      simpa only [carrier] using hcriticalMapAnalyticAtPoint
    critical_zero := ?_
    critical_zero_eventually := ?_
    hopf_zero := ?_
    hopf_parameter_deriv_ne_zero := ?_
    theta_discriminant_neg := hdiscAt
    amplitude_pos := hampAt
    bounded_phaseP_pos := hPAt
    bounded_phaseQ_pos := hQAt
    scaled_far_phaseP_pos := hfarPAt
    scaled_far_phaseQ_pos := hfarQAt
    normalized_phase_positive_eventually := hphaseLocalAt
    equality_root_injective := heqInjective
    equality_root_analyticAt_at_point := heqAnalyticAt
    equality_sheet := heqSheet
    equality_sheet_eventually := heqLocalAt
    left_new_root_displacement_analyticAt_at_point := hleftAnalyticAt
    left_new_root_residual := hleftRoot
    left_new_root_residual_eventually := hleftLocalAt
    right_new_root_displacement_analyticAt_at_point := hrightAnalyticAt
    right_new_root_residual := hrightRoot
    right_new_root_residual_eventually := hrightLocalAt
    right_new_root_displacement_pos := hrightPos
    old_root_lt_left_new_root := holdAt
    left_new_root_lt_right_new_root := hlrAt
    external_root_injective := hextInjective
    external_root_analyticAt_at_point := hextAnalyticAt
    external_sheet := hextSheet
    external_sheet_eventually := hextLocalAt
    external_normalized_simple := hextSimple
    external_recovery_ne := hextRecovery
    gramP_ne := hGP
    schurP_ne := hDP
    gramQ_ne := hGQ
    schurQ_ne := hDQ
    kernel_regular_eventually := hregularLocalAt }, ?_⟩
  · simpa [criticalHopf, carrier] using hcritical
  · simpa [pCurve, carrier] using hcriticalLocalAt
  · simpa [criticalHopf, carrier] using hhopfZero
  · simpa [criticalHopf, carrier] using hhopfDeriv
  · exact hparameterInUAt

/-- Unlocalized compatibility wrapper for callers that do not need to
retain an additional parameter collar. -/
theorem SpectralElevatableHopfConfiguration.exists_positiveHopfElevationPoint
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralPositiveHopfElevationPoint source) := by
  rcases source.exists_positiveHopfElevationPoint_in
      (U := Set.univ) (by simp) with ⟨point, _⟩
  exact ⟨point⟩

/-- The normalized `Q` value at positive inverse distance is the elevated value times its nonzero projective scale. -/
theorem spectralParametricNormalizedQValue_eq_neg_epsilon_div_mul_elevated
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t : ℝ) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    spectralParametricNormalizedQValue source ((q, a), epsilon) t =
      -(epsilon / (1 + epsilon)) *
        (oneStepElevatedQ epsilon⁻¹ (source.Q q)).eval t := by
  unfold spectralParametricNormalizedQValue oneStepElevatedQ
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  field_simp [hepsilon, hone]
  ring

/-- The elevated `P` does not vanish at the recovery coordinate
selected by the displaced Hopf construction. -/
theorem SpectralPositiveHopfElevationPoint.elevated_P_recovery_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    (oneStepElevatedP point.epsilon⁻¹ (source.P point.parameter)).eval
        (point.critical (point.parameter, point.epsilon) 0) ≠ 0 := by
  intro hzero
  have h := point.normalized_P_recovery_ne
  rw [spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
    source point.parameter
      (point.critical (point.parameter, point.epsilon) 0) point.epsilon
      (point.critical (point.parameter, point.epsilon) 0)
      point.epsilon_pos.ne'] at h
  simp [hzero] at h

/-- The elevated `Q` does not vanish at the same displaced recovery
coordinate. -/
theorem SpectralPositiveHopfElevationPoint.elevated_Q_recovery_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    (oneStepElevatedQ point.epsilon⁻¹ (source.Q point.parameter)).eval
        (point.critical (point.parameter, point.epsilon) 0) ≠ 0 := by
  intro hzero
  have h := point.normalized_Q_recovery_ne
  have hone : 1 + point.epsilon ≠ 0 := by
    linarith [point.epsilon_pos]
  rw [spectralParametricNormalizedQValue_eq_neg_epsilon_div_mul_elevated
    source point.parameter
      (point.critical (point.parameter, point.epsilon) 0) point.epsilon
      (point.critical (point.parameter, point.epsilon) 0)
      point.epsilon_pos.ne' hone] at h
  simp [hzero] at h

/-- The appended successor core root is positive at the selected punctured
scale. This is the `R+1+o(1)` root, with both the inverse-distance
term and its retained displacement term positive. -/
theorem SpectralPositiveHopfElevationPoint.right_new_root_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    0 < spectralParametricRightNewRoot source
      (point.parameter, point.epsilon) := by
  unfold spectralParametricRightNewRoot
  exact add_pos (add_pos (inv_pos.mpr point.epsilon_pos) zero_lt_one)
    (mul_pos (pow_pos point.epsilon_pos _)
      point.right_new_root_displacement_pos)

/-- On the selected punctured scale, a normalized sheet equation is exactly
the elevated-polynomial sheet equation. -/
theorem SpectralPositiveHopfElevationPoint.literal_sheet_of_normalized
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (sheet x : ℝ)
    (hnormalized : oneStepParametricElevationSheetResidual
      (parameterizedPolynomialEval source.P)
      (parameterizedPolynomialEval source.Q) source.C0 sheet
      ((point.parameter, point.epsilon), x) = 0) :
    (oneStepElevatedP point.epsilon⁻¹
          (source.P point.parameter)).eval x *
        (oneStepElevatedQ point.epsilon⁻¹
          (source.Q point.parameter)).eval x =
      sheet * oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  have hepsilon : point.epsilon ≠ 0 := point.epsilon_pos.ne'
  have hone : 1 + point.epsilon ≠ 0 := by
    linarith [point.epsilon_pos]
  unfold oneStepParametricElevationSheetResidual
    parameterizedPolynomialEval at hnormalized
  unfold oneStepElevatedP oneStepElevatedQ oneStepElevatedC
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  field_simp [hepsilon, hone] at hnormalized ⊢
  nlinarith

theorem SpectralPositiveHopfElevationPoint.literal_equality_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (i) :
    (oneStepElevatedP point.epsilon⁻¹
          (source.P point.parameter)).eval
          (spectralParametricEqualityRoot source
            (point.parameter, point.epsilon) i) *
        (oneStepElevatedQ point.epsilon⁻¹
          (source.Q point.parameter)).eval
          (spectralParametricEqualityRoot source
            (point.parameter, point.epsilon) i) =
      oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  simpa using point.literal_sheet_of_normalized 1 _ (point.equality_sheet i)

theorem SpectralPositiveHopfElevationPoint.literal_external_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (g) :
    (oneStepElevatedP point.epsilon⁻¹
          (source.P point.parameter)).eval
          (spectralParametricExternalRoot source
            (point.parameter, point.epsilon) g) *
        (oneStepElevatedQ point.epsilon⁻¹
          (source.Q point.parameter)).eval
          (spectralParametricExternalRoot source
            (point.parameter, point.epsilon) g) =
      -oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  simpa using point.literal_sheet_of_normalized (-1) _ (point.external_sheet g)

/-- Equality- and opposite-sheet labels cannot collide at the selected
positive elevation, since the elevated scalar constant is positive. -/
theorem SpectralPositiveHopfElevationPoint.equality_external_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (i) (g) :
    spectralParametricEqualityRoot source
        (point.parameter, point.epsilon) i ≠
      spectralParametricExternalRoot source
        (point.parameter, point.epsilon) g := by
  intro hcollision
  have heq := point.literal_equality_sheet i
  have hext := point.literal_external_sheet g
  rw [hcollision] at heq
  have hC : 0 < oneStepElevatedC point.epsilon⁻¹ source.C0 := by
    unfold oneStepElevatedC
    have hR : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    exact mul_pos (mul_pos hR (by linarith)) source.C0_pos
  linarith

end

end ProofProject
