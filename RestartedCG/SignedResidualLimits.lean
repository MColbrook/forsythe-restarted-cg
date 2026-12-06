module

public import RestartedCG.SignedResidualLimitsStatement
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section


open ProofProject Filter Set
open scoped Topology

namespace RestartedCG

theorem signedResidualLimits : SignedResidualLimits := by
  intro n u hUnit hNC
  let E := EuclideanSpace ℝ (Fin n)
  let w : ℕ → E := fun k ↦ WithLp.toLp 2 (u k)
  let C : Set E := Metric.closedBall 0 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have hMem (k : ℕ) : w k ∈ C := by
    rw [Metric.mem_closedBall,dist_zero_right,← euclideanNorm_eq_euclideanSpaceNorm]
    exact (hUnit k).le
  obtain ⟨y,hy,a,ha,hya⟩ := hC.isSeqCompact.subseq_of_frequently_in
    (Frequently.of_forall hMem)
  have hBad : ¬ Tendsto w atTop (𝓝 y) := by
    intro h
    apply hNC
    refine ⟨WithLp.ofLp y, (convergesInEuclideanNorm_iff_tendsto ..).mpr ?_⟩
    simpa only [WithLp.toLp_ofLp] using h
  rw [Metric.tendsto_atTop] at hBad
  push Not at hBad
  obtain ⟨ε,hε,hFar⟩ := hBad
  have hFreq : ∃ᶠ k in atTop, w k ∈ C \ Metric.ball y ε := by
    rw [frequently_atTop]
    intro K
    obtain ⟨k,hk,hDist⟩ := hFar K
    exact ⟨k,hk,hMem k,fun h ↦ (not_lt_of_ge hDist) (Metric.mem_ball.mp h)⟩
  obtain ⟨z,hz,b,hb,hzb⟩ :=
    (hC.diff Metric.isOpen_ball).isSeqCompact.subseq_of_frequently_in hFreq
  have hNe : WithLp.ofLp y ≠ WithLp.ofLp z := by
    intro h
    have he : y = z := congrArg (WithLp.toLp 2) h
    exact hz.2 (he ▸ Metric.mem_ball_self hε)
  refine ⟨WithLp.ofLp y,WithLp.ofLp z,hNe,a,b,ha,hb,
    (convergesInEuclideanNorm_iff_tendsto ..).mpr ?_,
    (convergesInEuclideanNorm_iff_tendsto ..).mpr ?_⟩
  · simpa only [WithLp.toLp_ofLp,Function.comp_def,w] using hya
  · simpa only [WithLp.toLp_ofLp,Function.comp_def,w] using hzb

end RestartedCG
