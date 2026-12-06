module

public import ProofProject.TwoRestartLogExternalCoordinates

@[expose] public section


/-!
# Pure-normal quadratic coefficients of an analytic return

This module is independent of the eventual concrete chart. It proves once
and for all that the second pure-normal derivative of any analytic
joint return supplies analytic `beta` and `qTwo` coefficient functions.
-/

namespace ProofProject

noncomputable section

abbrev TwoRestartParameterState (r : ℕ) :=
  ℝ × (Fin (r + 3) → ℝ)

/-- Pure intrinsic-normal direction in parameter-state space. -/
def twoRestartIntrinsicNormalDirection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    TwoRestartParameterState r :=
  (0, scalarHopfStateJoin source.restart_ge_two 0 1 0 0)

/-- Moving fixed-sheet scalar state with freely varying recovery root. -/
def twoRestartQuadraticCoefficientBase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) : TwoRestartParameterState r :=
  (qa.1, scalarHopfStateJoin source.restart_ge_two qa.2 0
    (source.germ.criticalB qa.1) 0)

@[simp] theorem twoRestartQuadraticCoefficientBase_at_source
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartQuadraticCoefficientBase source
        (source.parameter, source.germ.recovery source.parameter) =
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
  rfl

/-- The freely-recovered moving fixed sheet is analytic at the retained
source point. -/
theorem twoRestartQuadraticCoefficientBase_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (twoRestartQuadraticCoefficientBase source)
      (source.parameter, source.germ.recovery source.parameter) := by
  let p : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  have hq : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1) p := analyticAt_fst
  have ha : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.2) p := analyticAt_snd
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have hcriticalB : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ source.germ.criticalB qa.1) p := by
    have heqComp : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦
          source.germ.equilibrium source.restart_ge_two qa.1) p := by
      change AnalyticAt ℝ
        ((source.germ.equilibrium source.restart_ge_two) ∘
          fun qa : ℝ × ℝ ↦ qa.1) p
      exact hequilibrium.comp (f := fun qa : ℝ × ℝ ↦ qa.1) hq
    apply AnalyticAt.pi
    intro j
    have hcoord : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦
          scalarHopfStateB
            (source.germ.equilibrium source.restart_ge_two qa.1) j) p := by
      let proj : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) ⟨(j : ℕ) + 2, by omega⟩
      change AnalyticAt ℝ
        (proj ∘ fun qa : ℝ × ℝ ↦
          source.germ.equilibrium source.restart_ge_two qa.1) p
      exact (proj.analyticAt _).comp heqComp
    simpa [ScalarHopfLeadingGerm.equilibrium] using hcoord
  have hblocks : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (((qa.2, (0 : ℝ)),
          (source.germ.criticalB qa.1, (0 : Fin 2 → ℝ))))) p :=
    (ha.prod analyticAt_const).prod (hcriticalB.prod analyticAt_const)
  have hstate : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ scalarHopfStateJoin source.restart_ge_two
        qa.2 0 (source.germ.criticalB qa.1) 0) p := by
    change AnalyticAt ℝ
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
        fun qa : ℝ × ℝ ↦
          (((qa.2, (0 : ℝ)), (source.germ.criticalB qa.1,
            (0 : Fin 2 → ℝ))))) p
    exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
      hblocks
  exact hq.prod hstate

/-- Second pure-normal derivative of a joint intrinsic return. -/
def twoRestartJointReturnSecondNormalDerivative
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ))
    (qz : TwoRestartParameterState r) : Fin (r + 3) → ℝ :=
  (fderiv ℝ (fderiv ℝ jointReturn) qz)
    (twoRestartIntrinsicNormalDirection source)
    (twoRestartIntrinsicNormalDirection source)

/-- Pure-normal quadratic coefficient in the `u` component. -/
def twoRestartActualBetaOfJointReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)) (qa : ℝ × ℝ) : ℝ :=
  (2 : ℝ)⁻¹ *
    twoRestartJointReturnSecondNormalDerivative source jointReturn
      (twoRestartQuadraticCoefficientBase source qa) 1

/-- Pure-normal quadratic coefficients in the `B` components. -/
def twoRestartActualQTwoOfJointReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)) (qa : ℝ × ℝ) : Fin (r - 1) → ℝ :=
  fun j ↦ (2 : ℝ)⁻¹ *
    twoRestartJointReturnSecondNormalDerivative source jointReturn
      (twoRestartQuadraticCoefficientBase source qa)
      ⟨(j : ℕ) + 2, by omega⟩

/-- The second pure-normal derivative restricted to the moving fixed sheet
is analytic whenever the concrete joint return is analytic at the source. -/
theorem twoRestartJointReturnSecondNormalDerivative_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)}
    (hreturn : AnalyticAt ℝ jointReturn
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        twoRestartJointReturnSecondNormalDerivative source jointReturn
          (twoRestartQuadraticCoefficientBase source qa))
      (source.parameter, source.germ.recovery source.parameter) := by
  let p : TwoRestartParameterState r :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  let direction := twoRestartIntrinsicNormalDirection source
  have hsecond := hreturn.fderiv.fderiv
  let evalOuter :
      (TwoRestartParameterState r →L[ℝ]
        (TwoRestartParameterState r →L[ℝ]
          (Fin (r + 3) → ℝ))) →L[ℝ]
        (TwoRestartParameterState r →L[ℝ] (Fin (r + 3) → ℝ)) :=
    ContinuousLinearMap.apply ℝ
      (TwoRestartParameterState r →L[ℝ] (Fin (r + 3) → ℝ)) direction
  let evalInner :
      (TwoRestartParameterState r →L[ℝ]
        (Fin (r + 3) → ℝ)) →L[ℝ] (Fin (r + 3) → ℝ) :=
    ContinuousLinearMap.apply ℝ (Fin (r + 3) → ℝ) direction
  have hevalOuter : AnalyticAt ℝ
      (fun x ↦ evalOuter (fderiv ℝ (fderiv ℝ jointReturn) x)) p := by
    change AnalyticAt ℝ
      (evalOuter ∘ fderiv ℝ (fderiv ℝ jointReturn)) p
    exact (evalOuter.analyticAt _).comp hsecond
  have heval : AnalyticAt ℝ
      (twoRestartJointReturnSecondNormalDerivative source jointReturn)
      p := by
    change AnalyticAt ℝ
      (evalInner ∘ fun x ↦
        evalOuter (fderiv ℝ (fderiv ℝ jointReturn) x)) p
    exact (evalInner.analyticAt _).comp hevalOuter
  exact heval.comp_of_eq
    (twoRestartQuadraticCoefficientBase_analyticAt source)
    (twoRestartQuadraticCoefficientBase_at_source source)

/-- The actual `beta` extracted from an analytic joint return is analytic. -/
theorem twoRestartActualBetaOfJointReturn_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)}
    (hreturn : AnalyticAt ℝ jointReturn
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) :
    AnalyticAt ℝ
      (twoRestartActualBetaOfJointReturn source jointReturn)
      (source.parameter, source.germ.recovery source.parameter) := by
  have hall := twoRestartJointReturnSecondNormalDerivative_analyticAt
    source hreturn
  let proj : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (1 : Fin (r + 3))
  have hcoord : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        twoRestartJointReturnSecondNormalDerivative source jointReturn
          (twoRestartQuadraticCoefficientBase source qa) 1)
      (source.parameter, source.germ.recovery source.parameter) := by
    change AnalyticAt ℝ
      (proj ∘ fun qa : ℝ × ℝ ↦
        twoRestartJointReturnSecondNormalDerivative source jointReturn
          (twoRestartQuadraticCoefficientBase source qa)) _
    exact (proj.analyticAt _).comp hall
  exact analyticAt_const.mul hcoord

/-- The actual `qTwo` vector extracted from an analytic joint return is
analytic coordinatewise. -/
theorem twoRestartActualQTwoOfJointReturn_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)}
    (hreturn : AnalyticAt ℝ jointReturn
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter))
    (j : Fin (r - 1)) :
    AnalyticAt ℝ
      (fun qa ↦ twoRestartActualQTwoOfJointReturn
        source jointReturn qa j)
      (source.parameter, source.germ.recovery source.parameter) := by
  have hall := twoRestartJointReturnSecondNormalDerivative_analyticAt
    source hreturn
  let i : Fin (r + 3) := ⟨(j : ℕ) + 2, by omega⟩
  let proj : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) i
  have hcoord : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        twoRestartJointReturnSecondNormalDerivative source jointReturn
          (twoRestartQuadraticCoefficientBase source qa) i)
      (source.parameter, source.germ.recovery source.parameter) := by
    change AnalyticAt ℝ
      (proj ∘ fun qa : ℝ × ℝ ↦
        twoRestartJointReturnSecondNormalDerivative source jointReturn
          (twoRestartQuadraticCoefficientBase source qa)) _
    exact (proj.analyticAt _).comp hall
  exact analyticAt_const.mul hcoord

/-- Vector-valued form of the actual `qTwo` analyticity statement. -/
theorem twoRestartActualQTwoOfJointReturn_analyticAt_vector
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)}
    (hreturn : AnalyticAt ℝ jointReturn
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) :
    AnalyticAt ℝ
      (twoRestartActualQTwoOfJointReturn source jointReturn)
      (source.parameter, source.germ.recovery source.parameter) := by
  apply AnalyticAt.pi
  intro j
  exact twoRestartActualQTwoOfJointReturn_analyticAt
    source hreturn j

end

end ProofProject
