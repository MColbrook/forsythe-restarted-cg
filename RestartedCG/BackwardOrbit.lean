module

public import RestartedCG.BackwardOrbitStatement

@[expose] public section


open Set

namespace ForsytheCG

theorem backwardOrbitFromInverseBounds : BackwardOrbitFromInverseBounds := by
  intro E _ _ G x inv L C ρ hG hL hC hρ hsmall
  let A := L * C / (1 - L * ρ)
  change (∀ n y, dist y (x (n + 1)) ≤ A * ρ ^ (n + 1) →
      G (inv n y) = y ∧
        dist (inv n y) (x n) ≤ L * (dist y (x (n + 1)) + C * ρ ^ n)) →
    ∃ z : E, ∀ n, dist (G^[n] z) (x n) ≤ A * ρ ^ n
  intro hInv
  have hden : 0 < 1 - L * ρ := sub_pos.mpr hsmall
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hL hC) hden.le
  have hAeq : A * (1 - L * ρ) = L * C := div_mul_cancel₀ _ hden.ne'
  have hstepEq : L * (A * ρ + C) = A := by nlinarith only [hAeq]
  have hmaps (n : ℕ) (y : E) (hy : dist y (x (n + 1)) ≤ A * ρ ^ (n + 1)) :
      G (inv n y) = y ∧ dist (inv n y) (x n) ≤ A * ρ ^ n := by
    obtain ⟨hfirst, hbound⟩ := hInv n y hy
    refine ⟨hfirst, hbound.trans ?_⟩
    calc
      L * (dist y (x (n + 1)) + C * ρ ^ n)
          ≤ L * (A * ρ ^ (n + 1) + C * ρ ^ n) :=
        mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) hL
      _ = (L * (A * ρ + C)) * ρ ^ n := by rw [pow_succ]; ring
      _ = A * ρ ^ n := by rw [hstepEq]
  have hfinite (m : ℕ) : ∀ n, ∃ z : E,
      ∀ k ≤ m, dist (G^[k] z) (x (n + k)) ≤ A * ρ ^ (n + k) := by
    induction m with
    | zero =>
      intro n
      refine ⟨x n, ?_⟩
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      simpa only [Function.iterate_zero, id_eq, add_zero, dist_self] using
        mul_nonneg hA (pow_nonneg hρ.le n)
    | succ m ih =>
      intro n
      obtain ⟨y, hy⟩ := ih (n + 1)
      have hy0 : dist y (x (n + 1)) ≤ A * ρ ^ (n + 1) := by
        simpa only [Function.iterate_zero, id_eq, add_zero] using hy 0 (Nat.zero_le m)
      obtain ⟨hGinv, hinv⟩ := hmaps n y hy0
      refine ⟨inv n y, ?_⟩
      intro k hk
      cases k with
      | zero => simpa only [Function.iterate_zero, id_eq, add_zero] using hinv
      | succ k =>
        rw [Function.iterate_succ_apply, hGinv, show n + k.succ = n + 1 + k by omega]
        exact hy k (Nat.le_of_succ_le_succ hk)
  let S : ℕ → Set E := fun m ↦ {z | ∀ k ≤ m, dist (G^[k] z) (x k) ≤ A * ρ ^ k}
  have hS_nonempty (m : ℕ) : (S m).Nonempty := by
    obtain ⟨z, hz⟩ := hfinite m 0
    exact ⟨z, by simpa only [S, mem_ofPred_eq, zero_add] using hz⟩
  have hS_nested (m : ℕ) : S (m + 1) ⊆ S m := by
    intro z hz k hk
    exact hz k (hk.trans (Nat.le_succ m))
  have hS_closed (m : ℕ) : IsClosed (S m) := by
    have hm : S m = ⋂ k, ⋂ (_ : k ≤ m), (G^[k]) ⁻¹' Metric.closedBall (x k) (A * ρ ^ k) := by
      ext z
      simp [S, Metric.mem_closedBall]
    rw [hm]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      Metric.isClosed_closedBall.preimage (hG.iterate k)
  have hS0 : S 0 = Metric.closedBall (x 0) (A * ρ ^ 0) := by
    ext z
    simp [S, Metric.mem_closedBall]
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hS_nested hS_nonempty (hS0.symm ▸ isCompact_closedBall _ _) hS_closed
  exact ⟨z, fun n ↦ (Set.mem_iInter.mp hz n) n le_rfl⟩

end ForsytheCG
