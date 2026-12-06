module

public import RestartedCG.PrescribedAnalyticCenterJacobianStatement
public import RestartedCG.PrescribedAnalyticWeightField
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section


open ProofProject Filter Set
open scoped Topology

namespace ForsytheCG

set_option maxHeartbeats 1400000 in
theorem prescribedAnalyticCenterJacobian : PrescribedAnalyticCenterJacobian := by
  intro α c v qStar omega d hd z hz hb q hq
  let E := Fin 7 → ℝ
  let U := ℝ × E
  let G := prescribedLeadingWeightField d
  let I := ContinuousLinearMap.inr ℝ ℝ E
  let C : (U →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E U E).flip I
  let p := fun t ↦ (t,z t)
  let J := fun t ↦ fderiv ℝ (fun w ↦ G (t,w)) (z t)
  have hp : AnalyticAt ℝ p q := analyticAt_id.prod (hz q hq)
  have hF : AnalyticAt ℝ G (p q) :=
    prescribedAnalyticWeightField α c v qStar omega hd q (interior_subset hq) (z q) (hb q hq)
  have hCp : AnalyticAt ℝ (fun t ↦ C (fderiv ℝ G (p t))) q := by
    have hInner : AnalyticAt ℝ (fderiv ℝ G ∘ p) q :=
      AnalyticAt.comp (f := p) (g := fderiv ℝ G) (x := q) hF.fderiv hp
    exact (C.analyticAt _).comp (f := fderiv ℝ G ∘ p) hInner
  have hJ : (fun t ↦ C (fderiv ℝ G (p t))) =ᶠ[𝓝 q] J :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hq) (fun t ht ↦ by
      have hDiff : HasFDerivAt G (fderiv ℝ G (p t)) (p t) :=
        (prescribedAnalyticWeightField α c v qStar omega hd t (interior_subset ht) (z t) (hb t ht)).differentiableAt.hasFDerivAt
      have hIn : HasFDerivAt (fun w : E ↦ (t,w)) I (z t) :=
        (hasFDerivAt_const (𝕜 := ℝ) t (z t)).prodMk (hasFDerivAt_id (z t))
      exact (hDiff.comp (z t) hIn).fderiv.symm)
  exact hCp.congr hJ

end ForsytheCG
