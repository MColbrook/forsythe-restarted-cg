module

public import ProofProject.RegularWeightCompact

@[expose] public section


/-!
# Geometric pseudo-orbits after face retraction

The proof is kept at the squared-weight level.  It needs only the exact
two-block recurrence, the elementary retraction estimate, and one compact
Lipschitz constant for the return map.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 800000

def weightOutsideMass (S : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i

theorem retracted_weight_pseudoorbit_geometric
    {lam : ι → ℝ} {S : Finset ι} {w : ℕ → ι → ℝ}
    {delta energy C theta : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hC : 0 ≤ C) (htheta0 : 0 ≤ theta)
    (hprob : ∀ n, w n ∈ stdSimplex ℝ ι)
    (hreturn : ∀ n, w (n + 1) = twoStepWeightReturn lam (w n))
    (hout : ∀ n, weightOutsideMass S (w n) ≤ C * theta ^ n)
    (hhalf : ∀ n, weightOutsideMass S (w n) ≤ 1 / 2)
    (hwcompact : ∀ n,
      w n ∈ twoStepTransitionCompact lam delta energy)
    (hvcompact : ∀ n,
      faceRetraction S (w n) ∈ twoStepTransitionCompact lam delta energy) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      dist (faceRetraction S (w (n + 1)))
          (twoStepWeightReturn lam (faceRetraction S (w n))) ≤
        D * theta ^ n := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_twoStepWeightReturn_transitionCompact
      lam hdelta henergy
  let D := 2 * C * (theta + L)
  refine ⟨D, mul_nonneg (mul_nonneg (by norm_num) hC)
      (add_nonneg htheta0 hL), ?_⟩
  intro n
  have hret (k : ℕ) :
      dist (faceRetraction S (w k)) (w k) ≤
        2 * weightOutsideMass S (w k) := by
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob k).1 (hprob k).2 (hhalf k)
  have hretBound (k : ℕ) :
      dist (faceRetraction S (w k)) (w k) ≤ 2 * C * theta ^ k := by
    calc
      dist (faceRetraction S (w k)) (w k) ≤
          2 * weightOutsideMass S (w k) := hret k
      _ ≤ 2 * (C * theta ^ k) :=
        mul_le_mul_of_nonneg_left (hout k) (by norm_num)
      _ = 2 * C * theta ^ k := by ring
  have hmap :
      dist (twoStepWeightReturn lam (w n))
          (twoStepWeightReturn lam (faceRetraction S (w n))) ≤
        L * (2 * C * theta ^ n) := by
    exact (hLip (w n) (hwcompact n) (faceRetraction S (w n)) (hvcompact n)).trans
      (mul_le_mul_of_nonneg_left (by
        simpa only [dist_comm] using hretBound n) hL)
  have hmapActual :
      dist (w (n + 1))
          (twoStepWeightReturn lam (faceRetraction S (w n))) ≤
        L * (2 * C * theta ^ n) := by
    rw [hreturn n]
    exact hmap
  calc
    dist (faceRetraction S (w (n + 1)))
        (twoStepWeightReturn lam (faceRetraction S (w n))) ≤
      dist (faceRetraction S (w (n + 1))) (w (n + 1)) +
        dist (w (n + 1))
          (twoStepWeightReturn lam (faceRetraction S (w n))) :=
      dist_triangle _ _ _
    _ ≤ 2 * C * theta ^ (n + 1) + L * (2 * C * theta ^ n) := by
      exact add_le_add (hretBound (n + 1)) hmapActual
    _ = D * theta ^ n := by
      rw [pow_succ]
      simp only [D]
      ring

end

end ProofProject
