module

public import RestartedCG.QuarticExampleLogReturnExtensionStatement
public import ProofProject.RestartFourActualCenteredStateFamily

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The derivative of the actual scalar leading field is the real Jacobian matrix along the
critical parameter branch. -/
theorem prescribedScalarLeadingJacobianGerm
    {d : RestartFourAlgebraicData} (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ q in 𝓝 d.qStar,
      fderiv ℝ (fun w ↦ prescribedScalarLeadingField hd (q,w)) (restartFourLeadingEquilibrium d q) =
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap := by
  let x := fun q : ℝ ↦ (q,d.alpha q)
  have hq₀ : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have ha₀ : ContinuousAt d.alpha d.qStar := (hd.2.2.1 _ hq₀).continuousAt
  have hx : ContinuousAt x d.qStar := continuousAt_id.prodMk ha₀
  have hb := restartFourCurrentActualBeta_analyticAt hd
  have hh (j : Fin 3) := restartFourCurrentActualQTwo_analyticAt hd j
  have hQ : ∀ᶠ q in 𝓝 d.qStar, ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ restartFourCurrentActualQTwo d hd qa j) (x q) := by
    rw [Filter.eventually_all]
    intro j
    exact hx.eventually (hh j).eventually_analyticAt
  filter_upwards [restartFour_eventually_parameter_mem hd,hx.eventually hb.eventually_analyticAt,hQ] with q hq hB hQ
  have hline : AnalyticAt ℝ (fun a : ℝ ↦ (q,a)) (d.alpha q) := analyticAt_const.prod analyticAt_id
  have hbA : DifferentiableAt ℝ (fun a ↦ restartFourCurrentActualBeta d hd (q,a)) (d.alpha q) :=
    (hB.comp (f := fun a : ℝ ↦ (q,a)) hline).differentiableAt
  have hqA (j : Fin 3) : DifferentiableAt ℝ (fun a ↦ restartFourCurrentActualQTwo d hd (q,a) j) (d.alpha q) :=
    ((hQ j).comp (f := fun a : ℝ ↦ (q,a)) hline).differentiableAt
  have hReg := restartFourLeadingCoefficientRegularity_at_of_certificate hd hq hbA hqA
  have hData := hd.2.2.2.2.2.1 q hq
  obtain ⟨_,_,_,_,hcritical,_⟩ := hData
  have hJ := restartFourLeadingField_hasFDerivAt_equilibrium hcritical hReg
  exact hJ.fderiv

end ForsytheCG
