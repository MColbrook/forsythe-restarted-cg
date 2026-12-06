module

public import ProofProject.TwoRestartQuadraticCoefficientExtraction

@[expose] public section


/-!
# Quadratic-jet realization interface for two-restart expansion

The scalar Hopf carrier stores analytic `beta` and `qTwo` functions, but the
bare carrier does not identify them with the exact two-block return. This
small structure records precisely that missing realization law.
It is intentionally local in `(q,a)`, which is the strength needed by the
weighted Taylor tube and by degree elevation.
-/

namespace ProofProject

noncomputable section

open Filter

/-- A specified concrete analytic joint return whose pure-normal quadratic
jet agrees locally with the coefficients stored in the source's leading
germ.  Keeping `jointReturn` as an explicit parameter prevents an unrelated
analytic map from being silently substituted for the exact chart return. -/
structure TwoRestartQuadraticJetRealization
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)) where
  jointReturn_analyticAt : AnalyticAt ℝ jointReturn
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  beta_eventuallyEq :
    source.germ.beta =ᶠ[nhds
        (source.parameter, source.germ.recovery source.parameter)]
      twoRestartActualBetaOfJointReturn source jointReturn
  qTwo_eventuallyEq :
    source.germ.qTwo =ᶠ[nhds
        (source.parameter, source.germ.recovery source.parameter)]
      twoRestartActualQTwoOfJointReturn source jointReturn

/-- Both locally realized coefficient functions are analytic at the source
sheet, directly from the concrete joint return. -/
theorem TwoRestartQuadraticJetRealization.actual_coefficients_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)}
    (realization : TwoRestartQuadraticJetRealization
      source jointReturn) :
    AnalyticAt ℝ
        (twoRestartActualBetaOfJointReturn source jointReturn)
        (source.parameter, source.germ.recovery source.parameter) ∧
      AnalyticAt ℝ
        (twoRestartActualQTwoOfJointReturn source jointReturn)
        (source.parameter, source.germ.recovery source.parameter) :=
  ⟨twoRestartActualBetaOfJointReturn_analyticAt source
      realization.jointReturn_analyticAt,
    twoRestartActualQTwoOfJointReturn_analyticAt_vector source
      realization.jointReturn_analyticAt⟩

/-- Caller-friendly pointwise form of the two local jet identities. -/
theorem TwoRestartQuadraticJetRealization.eventually_coefficients_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {jointReturn : TwoRestartParameterState r →
      (Fin (r + 3) → ℝ)}
    (realization : TwoRestartQuadraticJetRealization
      source jointReturn) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      source.germ.beta qa =
          twoRestartActualBetaOfJointReturn source
            jointReturn qa ∧
        source.germ.qTwo qa =
          twoRestartActualQTwoOfJointReturn source
            jointReturn qa := by
  filter_upwards [realization.beta_eventuallyEq,
    realization.qTwo_eventuallyEq] with qa hbeta hqTwo
  exact ⟨hbeta, hqTwo⟩

end

end ProofProject
