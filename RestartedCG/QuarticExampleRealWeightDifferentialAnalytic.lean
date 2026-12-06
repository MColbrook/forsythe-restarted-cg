module

public import RestartedCG.QuarticExampleActualChartAtZeroStatement
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The concrete real weight differential along the critical branch is
analytic at the selected critical parameter. The proof differentiates
the same analytic zero-scale chart used in the return comparison. -/
theorem prescribedRealWeightDifferentialAnalyticFromChart
    (hChart : PrescribedActualChartAtZero)
    (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ)
    (hd : IsRestartFourAlgebraicHopfCertificate (restartFourDataOf α c v qStar omega))
    (ha : α qStar ∈ Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    AnalyticAt ℝ (prescribedRealWeightDifferential (restartFourDataOf α c v qStar omega)) qStar := by
  let d := restartFourDataOf α c v qStar omega
  let E := Fin 7 → ℝ
  let b : ℝ × E := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
  obtain ⟨C,hC,_,hC₀⟩ := hChart α c v qStar omega hd ha
  let F : ℝ × E → E := fun x ↦ C (x,0)
  let center : ℝ → ℝ × E := fun q ↦ (q,restartFourLeadingEquilibrium d q)
  let I := ContinuousLinearMap.inr ℝ ℝ E
  let P := (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip I
  let L : ℝ → E →L[ℝ] E := fun q ↦ P (fderiv ℝ F (center q))
  have hInput : AnalyticAt ℝ (fun x : ℝ × E ↦ (x,(0 : ℝ))) b :=
    analyticAt_id.prod analyticAt_const
  have hF : AnalyticAt ℝ F b := hC.comp (f := fun x : ℝ × E ↦ (x,(0 : ℝ))) hInput
  have hc : AnalyticAt ℝ center d.qStar := analyticAt_id.prod (restartFourLeadingEquilibrium_analyticAt hd)
  have hL : AnalyticAt ℝ L d.qStar :=
    (P.analyticAt _).comp (hF.fderiv.comp (f := center) hc)
  have hCN : ∀ᶠ x in 𝓝 b, ∀ᶠ y in 𝓝 x, F y = prescribedScalarToWeightChartAtZero d y.1 y.2 :=
    eventually_mem_nhds_iff.2 hC₀
  refine hL.congr ?_
  filter_upwards [hc.continuousAt.eventually hF.eventually_analyticAt,
    hc.continuousAt.eventually hCN] with q hf he
  let z := restartFourLeadingEquilibrium d q
  have hEmb : HasFDerivAt (fun w : E ↦ (q,w)) I z := by
    have hh := (I.hasFDerivAt (x := z)).const_add (q,(0 : E))
    simpa only [I,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using hh
  have hF' := hf.differentiableAt.hasFDerivAt.comp z hEmb
  have hh : (fun w : E ↦ F (q,w)) =ᶠ[𝓝 z] prescribedScalarToWeightChartAtZero d q :=
    hEmb.continuousAt.eventually he
  exact (hF'.congr_of_eventuallyEq hh.symm).fderiv.symm

end ForsytheCG
