module

public import ProofProject.TwoRestartQuadraticJetRealization

@[expose] public section


/-!
# Transport of the quadratic jet across equal return germs

The concrete restart-four chart and the degree-elevated chart are compared
to their spectral formulas as germs. This module gives once that
such a germ equality survives two Fréchet derivatives and hence identifies
the pure-normal `beta` and `qTwo` coefficients.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Equal joint-return germs have equal pure-normal second-derivative germs
after restriction to the moving fixed sheet. -/
theorem twoRestartJointReturnSecondNormalDerivative_eventuallyEq_of_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {F G : TwoRestartParameterState r → (Fin (r + 3) → ℝ)}
    (hFG : F =ᶠ[nhds
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)] G) :
    (fun qa : ℝ × ℝ ↦
      twoRestartJointReturnSecondNormalDerivative source F
        (twoRestartQuadraticCoefficientBase source qa)) =ᶠ[nhds
          (source.parameter, source.germ.recovery source.parameter)]
      (fun qa : ℝ × ℝ ↦
        twoRestartJointReturnSecondNormalDerivative source G
          (twoRestartQuadraticCoefficientBase source qa)) := by
  have hsecond : fderiv ℝ (fderiv ℝ F) =ᶠ[nhds
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)]
      fderiv ℝ (fderiv ℝ G) :=
    Filter.EventuallyEq.fderiv (Filter.EventuallyEq.fderiv hFG)
  have hbase : Tendsto
      (twoRestartQuadraticCoefficientBase source)
      (nhds (source.parameter, source.germ.recovery source.parameter))
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) := by
    simpa only [ContinuousAt,
      twoRestartQuadraticCoefficientBase_at_source] using
      (twoRestartQuadraticCoefficientBase_analyticAt source).continuousAt
  filter_upwards [hbase.eventually hsecond] with qa hqa
  unfold twoRestartJointReturnSecondNormalDerivative
  rw [hqa]

/-- Equal joint-return germs yield equal `beta` germs. -/
theorem twoRestartActualBetaOfJointReturn_eventuallyEq_of_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {F G : TwoRestartParameterState r → (Fin (r + 3) → ℝ)}
    (hFG : F =ᶠ[nhds
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)] G) :
    twoRestartActualBetaOfJointReturn source F =ᶠ[nhds
        (source.parameter, source.germ.recovery source.parameter)]
      twoRestartActualBetaOfJointReturn source G := by
  have hsecond :=
    twoRestartJointReturnSecondNormalDerivative_eventuallyEq_of_eventuallyEq
      source hFG
  filter_upwards [hsecond] with qa hqa
  unfold twoRestartActualBetaOfJointReturn
  rw [hqa]

/-- Equal joint-return germs yield equal `qTwo` germs. -/
theorem twoRestartActualQTwoOfJointReturn_eventuallyEq_of_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {F G : TwoRestartParameterState r → (Fin (r + 3) → ℝ)}
    (hFG : F =ᶠ[nhds
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)] G) :
    twoRestartActualQTwoOfJointReturn source F =ᶠ[nhds
        (source.parameter, source.germ.recovery source.parameter)]
      twoRestartActualQTwoOfJointReturn source G := by
  have hsecond :=
    twoRestartJointReturnSecondNormalDerivative_eventuallyEq_of_eventuallyEq
      source hFG
  filter_upwards [hsecond] with qa hqa
  funext j
  unfold twoRestartActualQTwoOfJointReturn
  rw [hqa]

/-- Bundled coefficient transport for callers constructing a realized
configuration from a spectral exact-return formula. -/
theorem twoRestartActualQuadraticCoefficients_eventuallyEq_of_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {F G : TwoRestartParameterState r → (Fin (r + 3) → ℝ)}
    (hFG : F =ᶠ[nhds
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)] G) :
    twoRestartActualBetaOfJointReturn source F =ᶠ[nhds
          (source.parameter, source.germ.recovery source.parameter)]
        twoRestartActualBetaOfJointReturn source G ∧
      twoRestartActualQTwoOfJointReturn source F =ᶠ[nhds
          (source.parameter, source.germ.recovery source.parameter)]
        twoRestartActualQTwoOfJointReturn source G :=
  ⟨twoRestartActualBetaOfJointReturn_eventuallyEq_of_eventuallyEq
      source hFG,
    twoRestartActualQTwoOfJointReturn_eventuallyEq_of_eventuallyEq
      source hFG⟩

/-- A realized quadratic jet can be transported to any analytic concrete
return representing the same germ. -/
theorem TwoRestartQuadraticJetRealization.congr_of_eventuallyEq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {F G : TwoRestartParameterState r → (Fin (r + 3) → ℝ)}
    (realization : TwoRestartQuadraticJetRealization source G)
    (hF : AnalyticAt ℝ F
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter))
    (hFG : F =ᶠ[nhds
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)] G) :
    TwoRestartQuadraticJetRealization source F := by
  obtain ⟨hbeta, hqTwo⟩ :=
    twoRestartActualQuadraticCoefficients_eventuallyEq_of_eventuallyEq
      source hFG
  exact
    { jointReturn_analyticAt := hF
      beta_eventuallyEq := realization.beta_eventuallyEq.trans hbeta.symm
      qTwo_eventuallyEq := realization.qTwo_eventuallyEq.trans hqTwo.symm }

end

end ProofProject
