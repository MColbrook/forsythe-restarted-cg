module

public import RestartedCG.QuadraticInsertionPreservesJetStatement
public import RestartedCG.AnalyticInsertionJet

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

theorem quadraticInsertionPreservesJet : QuadraticInsertionPreservesJet := by
  intro M d hM hD
  obtain ⟨J,hJ,hEq,_⟩ := analyticInsertionJet ℝ M 0 hM
  have hCurve : AnalyticAt ℝ (fun t : ℝ ↦ (t,t^2)) 0 := analyticAt_id.prod (analyticAt_id.pow 2)
  have hCurveZero : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hJcurve : DifferentiableAt ℝ (fun t : ℝ ↦ J (t,t^2)) 0 :=
    (hJ.comp_of_eq hCurve (by simp)).differentiableAt
  have hP : HasDerivAt (fun t : ℝ ↦ t^2) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
    change HasDerivAt (fun t : ℝ ↦ t*t) _ 0 at h
    simpa [pow_two] using h
  have hProd := hP.mul hJcurve.hasDerivAt
  change HasDerivAt (fun t : ℝ ↦ t^2 * J (t,t^2)) _ 0 at hProd
  rw [hCurveZero,zero_mul,zero_mul,add_zero] at hProd
  have hEq' : (fun t : ℝ ↦ M (t,t^2)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ M (t,0)+t^2*J (t,t^2)) := by
    filter_upwards [hCurve.continuousAt.eventually (show ∀ᶠ x in 𝓝 ((0 : ℝ),(0 : ℝ)^2), _ from by
      simpa only [hCurveZero] using hEq)] with t ht
    exact ht
  have h := (hD.add hProd).congr_of_eventuallyEq hEq'
  simpa only [add_zero] using h

end RestartedCG
