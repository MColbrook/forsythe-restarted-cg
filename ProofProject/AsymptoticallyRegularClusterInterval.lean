module

public import Mathlib

@[expose] public section


/-!
# Intermediate cluster points of an asymptotically regular real sequence

A bounded sequence with successive increments tending to zero has a
connected omega set.  The form below is the exact fact needed for the
five-node completion argument: between two distinct scalar cluster values,
every intermediate value is again a cluster value.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- If a real sequence has vanishing successive increments, then every
strictly intermediate value between two of its cluster points is a cluster
point. -/
theorem mapClusterPt_between_of_abs_step_tendsto_zero
    {u : ℕ → ℝ} {a b c : ℝ}
    (ha : MapClusterPt a atTop u) (hb : MapClusterPt b atTop u)
    (hac : a < c) (hcb : c < b)
    (hstep : Tendsto (fun n ↦ |u (n + 1) - u n|) atTop (nhds 0)) :
    MapClusterPt c atTop u := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hstepSmall : ∀ᶠ n in atTop, |u (n + 1) - u n| < eps :=
    hstep.eventually (eventually_lt_nhds heps)
  obtain ⟨Nstep, hNstep⟩ := eventually_atTop.mp hstepSmall
  have hbelow : ∃ᶠ n in atTop, u n < c :=
    ha.frequently (eventually_lt_nhds hac)
  have habove : ∃ᶠ n in atTop, c < u n :=
    hb.frequently (eventually_gt_nhds hcb)
  rw [frequently_atTop]
  intro N
  obtain ⟨p, hpN, hp⟩ := frequently_atTop.mp hbelow (max N Nstep)
  have hpN' : N ≤ p := (le_max_left N Nstep).trans hpN
  have hpStep : Nstep ≤ p := (le_max_right N Nstep).trans hpN
  obtain ⟨q, hqp, hq⟩ := frequently_atTop.mp habove p
  have hex : ∃ j : ℕ, c ≤ u (p + j) := by
    refine ⟨q - p, ?_⟩
    rw [Nat.add_sub_of_le hqp]
    exact hq.le
  let j := Nat.find hex
  have hj : c ≤ u (p + j) := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra hnot
    have hjzero : j = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hjzero, Nat.add_zero] at hj
    exact (not_le_of_gt hp) hj
  have hjprevLt : j - 1 < j := Nat.sub_lt hjpos (by omega)
  have hjprevNot : ¬c ≤ u (p + (j - 1)) :=
    Nat.find_min hex hjprevLt
  have hjprev : u (p + (j - 1)) < c := lt_of_not_ge hjprevNot
  have hindex : p + (j - 1) + 1 = p + j := by omega
  have hsmall := hNstep (p + (j - 1)) (hpStep.trans (Nat.le_add_right _ _))
  rw [hindex] at hsmall
  have huUpper : u (p + j) < c + eps := by
    have hdiff : u (p + j) - u (p + (j - 1)) ≤
        |u (p + j) - u (p + (j - 1))| := le_abs_self _
    linarith
  refine ⟨p + j, hpN'.trans (Nat.le_add_right _ _), hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj)]
  linarith

end

end ProofProject
