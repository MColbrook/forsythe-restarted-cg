module
public import Krylov.BranchFieldIdentityCoefficients
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KrylovAnalysis.QuarticBranch

/-- Germs of real analytic functions that agree at one point agree along a
connected set wherever both functions admit analytic neighborhoods. -/
theorem continueGerm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f g : X → Y} {S : Set X} (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (hS : IsPreconnected S) {x₀ : X} (h₀ : x₀ ∈ S) (he : f =ᶠ[𝓝 x₀] g)
    {x : X} (hx : x ∈ S) : f =ᶠ[𝓝 x] g := by
  have ha := ((hf x hx).eventually_analyticAt).and ((hg x hx).eventually_analyticAt)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ha
  have hball := Metric.ball_mem_nhds x hr
  have hU : IsPreconnected (S ∪ Metric.ball x r) :=
    IsPreconnected.union x hx (Metric.mem_ball_self hr) hS Metric.isPreconnected_ball
  have hF : AnalyticOnNhd ℝ f (S ∪ Metric.ball x r) := fun y hy ↦ hy.elim (hf y) (fun h ↦ (hb h).1)
  have hG : AnalyticOnNhd ℝ g (S ∪ Metric.ball x r) := fun y hy ↦ hy.elim (hg y) (fun h ↦ (hb h).2)
  exact Filter.mem_of_superset hball (fun _ h ↦ hF.eqOn_of_preconnected_of_eventuallyEq hG hU
    (Or.inl h₀) he (Or.inr h))

end KrylovAnalysis.QuarticBranch
