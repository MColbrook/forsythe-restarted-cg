module

public import RestartedCG.QuarticExampleDataStatement
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The discrete equality at t=1/n determines the analytic germ at zero. -/
theorem prescribedChartGermFromDiscrete
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f g : ℝ → X}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ n : ℕ in atTop, f (n : ℝ)⁻¹ = g (n : ℝ)⁻¹) :
    f =ᶠ[𝓝 0] g := by
  have hf' : ∀ᶠ x in 𝓝 (0 : ℝ), AnalyticAt ℝ f x := hf.eventually_analyticAt
  have hg' : ∀ᶠ x in 𝓝 (0 : ℝ), AnalyticAt ℝ g x := hg.eventually_analyticAt
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (hf'.and hg')
  have hball : IsPreconnected (Metric.ball (0 : ℝ) r) := (convex_ball 0 r).isPreconnected
  have hzero : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hcl : (0 : ℝ) ∈ closure ({t : ℝ | f t = g t} \ {0}) := by
    apply mem_closure_of_tendsto tendsto_inv_atTop_nhds_zero_nat
    filter_upwards [he, eventually_ge_atTop (1 : ℕ)] with n hn hpos
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
    exact ⟨hn, inv_ne_zero hne⟩
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure
    (fun x hx ↦ (h hx).1) (fun x hx ↦ (h hx).2) hball hzero hcl
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  exact hEq ht

/-- An analytic germ identity at the critical parameter holds throughout
the exact Newton interval when the critical point has the certified
2^-41 gap from both ends of the analytic branch. -/
theorem prescribedContinueToNewtonInterval
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f g : ℝ → X} {lo hi qStar : ℝ}
    (hlo : supplementDyadic (-41) < qStar - lo)
    (hhi : supplementDyadic (-41) < hi - qStar)
    (hf : AnalyticOnNhd ℝ f (Ioo lo hi)) (hg : AnalyticOnNhd ℝ g (Ioo lo hi))
    (he : f =ᶠ[𝓝 qStar] g) :
    ∀ q : ℝ, |q - qStar| ≤ supplementDyadic (-350000000) → f q = g q := by
  have hb : supplementDyadic (-350000000) < supplementDyadic (-41) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide)
  have hp : 0 < supplementDyadic (-41) := zpow_pos (by norm_num) _
  intro q hq
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioo
    (show qStar ∈ Ioo lo hi from ⟨by linarith, by linarith⟩) he
  obtain ⟨hl, hu⟩ := abs_le.mp hq
  exact heq (show q ∈ Ioo lo hi from ⟨by linarith, by linarith⟩)

end ForsytheCG
