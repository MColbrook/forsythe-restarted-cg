module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section


/-!
# Closed-ball contractions for weighted sequence shadows

The Lyapunov--Perron construction is most conveniently performed on bounded
*weighted* error sequences. This module gives the two general facts needed
after the Green operator and the nonlinear estimates have been supplied:

* a contraction of a closed ball in a complete normed space has a fixed point
 in that ball;
* dividing a bounded sequence by any positive weight tending to infinity
 makes the unweighted sequence tend to zero.

The statements do not commit to a particular weight or Green
operator. The restart-four shadow will use a square-root weight, while the
same interface remains available for the elevated configurations.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BoundedContinuousFunction

/-- A contraction which preserves a closed ball has a fixed point in that
ball.  This is the closed-subspace form of Banach's theorem, repackaged so
later shadowing modules do not manipulate subtype restrictions. -/
theorem exists_fixedPoint_mem_closedBall_of_contracting
    {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {K : NNReal} {Phi : X → X} {R : ℝ}
    (hR : 0 ≤ R)
    (hmap : MapsTo Phi (Metric.closedBall 0 R) (Metric.closedBall 0 R))
    (hcontract : ContractingWith K
      (hmap.restrict Phi (Metric.closedBall 0 R) (Metric.closedBall 0 R))) :
    ∃ x ∈ Metric.closedBall (0 : X) R, Phi x = x := by
  have hcomplete : IsComplete (Metric.closedBall (0 : X) R) :=
    Metric.isClosed_closedBall.isComplete
  have hzero : (0 : X) ∈ Metric.closedBall 0 R := by
    simpa [Metric.mem_closedBall, dist_self] using hR
  obtain ⟨x, hx, hfix, _htendsto, _hbound⟩ :=
    hcontract.exists_fixedPoint' hcomplete hmap hzero (edist_ne_top 0 (Phi 0))
  exact ⟨x, hx, hfix.eq⟩

/-- A bounded sequence divided by a real weight tending to `+∞` tends to
zero.  In the shadowing application the bounded sequence stores the weighted
error, so this is the final conversion back to an ordinary vanishing error. -/
theorem boundedSequence_inv_smul_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ →ᵇ E) {weight : ℕ → ℝ}
    (hweight : Tendsto weight atTop atTop) :
    Tendsto (fun n ↦ (weight n)⁻¹ • x n) atTop (nhds 0) := by
  have hscalar : Tendsto (fun n ↦ (weight n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hweight
  have hbounded : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n ↦ x n) :=
    isBoundedUnder_of ⟨‖x‖, fun n ↦ x.norm_coe_le_norm n⟩
  exact hscalar.zero_smul_isBoundedUnder_le hbounded

/-- Fixed-point form tailored to weighted sequence spaces.  Once a self-map
of bounded sequences is shown to preserve and contract a closed ball, its
fixed point yields an unweighted error tending to zero for every diverging
weight. -/
theorem exists_boundedSequence_fixedPoint_with_unscaled_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {K : NNReal} {Phi : (ℕ →ᵇ E) → (ℕ →ᵇ E)} {R : ℝ}
    (hR : 0 ≤ R)
    (hmap : MapsTo Phi (Metric.closedBall 0 R) (Metric.closedBall 0 R))
    (hcontract : ContractingWith K
      (hmap.restrict Phi (Metric.closedBall 0 R) (Metric.closedBall 0 R)))
    {weight : ℕ → ℝ} (hweight : Tendsto weight atTop atTop) :
    ∃ x : ℕ →ᵇ E,
      x ∈ Metric.closedBall 0 R ∧ Phi x = x ∧
        Tendsto (fun n ↦ (weight n)⁻¹ • x n) atTop (nhds 0) := by
  obtain ⟨x, hx, hfix⟩ :=
    exists_fixedPoint_mem_closedBall_of_contracting hR hmap hcontract
  exact ⟨x, hx, hfix, boundedSequence_inv_smul_tendsto_zero x hweight⟩

end

end ProofProject
