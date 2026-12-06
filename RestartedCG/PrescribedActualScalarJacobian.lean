module

public import RestartedCG.PrescribedActualScalarJacobianStatement
public import RestartedCG.PrescribedNewtonParameterInterval
public import ProofProject.RestartFourCurrentQuadraticCoefficients
public import ProofProject.RestartFourActualCenteredStateFamily

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

theorem prescribedActualScalarJacobian : PrescribedActualScalarJacobian := by
  intro d hd
  let p := fun q ↦ (q,d.alpha q)
  have hA : AnalyticAt ℝ (fun q ↦ d.alpha q) d.qStar := hd.2.2.1 d.qStar hd.2.2.2.2.2.2.1
  have hp : ContinuousAt p d.qStar := continuousAt_id.prodMk hA.continuousAt
  have hB := hp.eventually (restartFourCurrentActualBeta_analyticAt hd).eventually_analyticAt
  have hQ (j : Fin 3) := hp.eventually (restartFourCurrentActualQTwo_analyticAt hd j).eventually_analyticAt
  have hqc : d.qStar ∈ interior restartFourQInterval := prescribedNewtonParameterInterval d hd
    ⟨sub_le_self _ (zpow_pos (by norm_num) _).le,le_add_of_nonneg_right (zpow_pos (by norm_num) _).le⟩
  have hq := isOpen_interior.mem_nhds hqc
  filter_upwards [hq,hB,Filter.eventually_all.mpr hQ] with q hq hB hQ
  have hLine : AnalyticAt ℝ (fun a : ℝ ↦ (q,a)) (d.alpha q) := analyticAt_const.prod analyticAt_id
  have hβ : DifferentiableAt ℝ (fun a ↦ restartFourCurrentActualBeta d hd (q,a)) (d.alpha q) :=
    (AnalyticAt.comp (f := fun a : ℝ ↦ (q,a)) (x := d.alpha q) hB hLine).differentiableAt
  have hQT (j : Fin 3) :
      DifferentiableAt ℝ (fun a ↦ restartFourCurrentActualQTwo d hd (q,a) j) (d.alpha q) :=
    (AnalyticAt.comp (f := fun a : ℝ ↦ (q,a)) (x := d.alpha q) (hQ j) hLine).differentiableAt
  have hData := hd.2.2.2.2.2.1 q (interior_subset hq)
  have hReg := restartFourLeadingCoefficientRegularity_at_of_certificate hd (interior_subset hq) hβ hQT
  exact restartFourLeadingField_hasFDerivAt_equilibrium hData.2.2.2.2.1 hReg

end ForsytheCG
