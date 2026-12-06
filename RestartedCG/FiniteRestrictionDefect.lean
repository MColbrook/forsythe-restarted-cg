module

public import RestartedCG.FiniteRestrictionDefectStatement
public import RestartedCG.FiniteProbabilityRestriction

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

private theorem weightDistance_symm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    weightDistance u v = weightDistance v u :=
  Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (u i) (v i)

private theorem weightDistance_triangle {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    weightDistance u w ≤ weightDistance u v + weightDistance v w := by
  unfold weightDistance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := abs_add_le (u i - v i) (v i - w i)
  rwa [sub_add_sub_cancel] at h

theorem finiteRestrictionDefect : FiniteRestrictionDefect.{u} := by
  intro ι _ _ S F w C L θ hC hL hθ hw hsum hstep m v hmass hLip
  have hNorm (n : ℕ) := finiteProbabilityRestriction ι S (w n) (hw n) (hsum n) (hmass n).1
  have hDist (n : ℕ) : weightDistance (w n) (v n) ≤ 2 * (C * θ ^ n) := by
    unfold weightDistance
    rw [(hNorm n).2.2.2]
    exact mul_le_mul_of_nonneg_left (hmass n).2 zero_le_two
  refine ⟨fun n ↦ (hNorm n).1, fun n ↦ (hNorm n).2.1,
    fun n ↦ (hNorm n).2.2.1, ?_⟩
  intro n
  calc
    weightDistance (F (v n)) (v (n + 1)) ≤
        weightDistance (F (v n)) (w (n + 1)) + weightDistance (w (n + 1)) (v (n + 1)) :=
      weightDistance_triangle _ _ _
    _ ≤ L * (2 * (C * θ ^ n)) + 2 * (C * θ ^ (n + 1)) := by
      apply add_le_add _ (hDist (n + 1))
      rw [hstep n, weightDistance_symm]
      exact (hLip n).trans (mul_le_mul_of_nonneg_left (hDist n) hL)
    _ = 2 * C * (L + θ) * θ ^ n := by rw [pow_succ]; ring

end ForsytheCG
