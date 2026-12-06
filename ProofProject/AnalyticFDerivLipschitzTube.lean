module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section


/-!
# A compact tube with a uniform Lipschitz first derivative

Finite-dimensional analyticity near one base point supplies a smaller
closed ball on which the function is analytic and its first derivative has
one Lipschitz constant. This is the uniform second-order estimate used for
the moving base points of the periodic orbit.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem AnalyticAt.exists_fderiv_lipschitz_closedBall
    {f : E → F} {base : E} (hf : AnalyticAt ℝ f base) :
    ∃ rho C : ℝ, 0 < rho ∧ 0 ≤ C ∧
      (∀ p ∈ Metric.closedBall base rho, AnalyticAt ℝ f p) ∧
      ∀ p ∈ Metric.closedBall base rho,
        ∀ q ∈ Metric.closedBall base rho,
          ‖fderiv ℝ f q - fderiv ℝ f p‖ ≤ C * ‖q - p‖ := by
  have hevent : ∀ᶠ p in nhds base, AnalyticAt ℝ f p :=
    hf.eventually_analyticAt
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let rho := eps / 2
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hrhoeps : rho < eps := by dsimp [rho]; linarith
  let K : Set E := Metric.closedBall base rho
  have hKcompact : IsCompact K := ProperSpace.isCompact_closedBall base rho
  have hKball : K ⊆ Metric.ball base eps :=
    Metric.closedBall_subset_ball hrhoeps
  have hanalytic (p : E) (hp : p ∈ K) : AnalyticAt ℝ f p :=
    hball (hKball hp)
  have hfirstDerivativeContDiffOn : ContDiffOn ℝ 1 (fderiv ℝ f) K := by
    intro p hp
    have hfd : ContDiffAt ℝ 2 (fderiv ℝ f) p :=
      ((hanalytic p hp).contDiffAt (n := 3)).fderiv_right (m := 2)
        (by norm_num)
    exact hfd.of_le (by norm_num) |>.contDiffWithinAt
  obtain ⟨L, hL⟩ :=
    hfirstDerivativeContDiffOn.exists_lipschitzOnWith
      (by norm_num) (convex_closedBall base rho) hKcompact
  refine ⟨rho, (L : ℝ), hrho, L.coe_nonneg, ?_, ?_⟩
  · exact hanalytic
  · intro p hp q hq
    exact hL.norm_sub_le hq hp

end

end ProofProject
