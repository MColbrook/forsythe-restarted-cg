module

public import RestartedCG.ParityLogProductLowerBoundStatement

@[expose] public section


open scoped BigOperators Topology

namespace RestartedCG

theorem parityLogProductLowerBound.{u} : ParityLogProductLowerBound.{u} := by
  classical
  intro ι _ a w g B hw hg hMono p
  obtain ⟨N, hN⟩ := hMono
  have hAlong (n : ℕ) (hn : N ≤ n) : B (2 * N + p) ≤ B (2 * n + p) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
        have hn' : N ≤ 2 * n + p := by omega
        have hstep := hN _ hn'
        have he : 2 * (n + 1) + p = 2 * n + p + 2 := by omega
        rw [he]
        exact ih.trans hstep
  have hExp (n : ℕ) : Real.exp (B n) = g n * ∏ i, (w n i) ^ (a i) := by
    dsimp only [B]
    rw [Real.exp_add, Real.exp_log (hg n), Real.exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (hw n i), mul_comm]
  refine ⟨Real.exp (B (2 * N + p)), N, Real.exp_pos _, fun n hn ↦ ?_⟩
  rw [← hExp]
  exact Real.exp_le_exp.mpr (hAlong n hn)

end RestartedCG
