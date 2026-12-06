module

public import RestartedCG.ShadowingGreenStatement

@[expose] public section


namespace RestartedCG

open scoped BigOperators

theorem shadowingGreen : shadowingGreenStatement := by
  intro E _ _ _ L P Q U f ρ θ M hρ _hρ₁ hθ hθ₁ hM hPQ hQQ hLU hQU hstable hunstable
  dsimp only
  let F := shadowingForward L P f
  let W := shadowingBackwardTerm U Q f
  have hmajor (j : ℕ) : HasSum (fun i : ℕ ↦ M * ρ ^ j * θ ^ i) (M * ρ ^ j * (1 - θ)⁻¹) :=
    (hasSum_geometric_of_lt_one hθ hθ₁).mul_left (M * ρ ^ j)
  have hW (j : ℕ) : Summable (W j) := (hmajor j).summable.of_norm_bounded (hunstable j)
  refine ⟨hW, ?_, ?_⟩
  · intro j
    have hstepF : F (j + 1) = L (F j) + P (f j) := by
      dsimp only [F, shadowingForward]
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, tsub_self, pow_zero, one_apply_eq_self, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hij := Finset.mem_range.mp hi
      rw [show j - i = (j - 1 - i) + 1 by omega, pow_succ']
      rfl
    have hQpow (i : ℕ) (x : E) : Q ((U ^ i) (Q x)) = (U ^ i) (Q x) := by
      cases i with
      | zero => simpa using hQQ x
      | succ i =>
          rw [pow_succ']
          exact hQU _
    have hLW (i k : ℕ) : L (W k i) = (U ^ i) (Q (f (k + i))) := by
      dsimp only [W, shadowingBackwardTerm]
      rw [pow_succ']
      exact (hLU _).trans (hQpow i _)
    have hstepW : L (∑' i, W j i) = Q (f j) + ∑' i, W (j + 1) i := by
      rw [L.map_tsum (hW j), (L.summable (hW j)).tsum_eq_zero_add]
      simp only [hLW, add_zero, pow_zero, one_apply_eq_self]
      congr 1
      apply tsum_congr
      intro i
      simp only [W, shadowingBackwardTerm]
      congr 3
      omega
    change F (j + 1) - (∑' i, W (j + 1) i) - L (F j - ∑' i, W j i) = f j
    rw [hstepF, map_sub, hstepW]
    calc
      _ = P (f j) + Q (f j) := by abel
      _ = f j := hPQ (f j)
  · intro j
    have hFnorm : ‖F j‖ ≤ M * ρ ^ j * (1 - θ)⁻¹ := by
      calc
        ‖F j‖ ≤ ∑ i ∈ Finset.range j, ‖(L ^ (j - 1 - i)) (P (f i))‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range j, M * ρ ^ j * θ ^ (j - 1 - i) :=
          Finset.sum_le_sum fun i hi ↦ hstable j i (Finset.mem_range.mp hi)
        _ = ∑ i ∈ Finset.range j, M * ρ ^ j * θ ^ i :=
          Finset.sum_range_reflect (fun i : ℕ ↦ M * ρ ^ j * θ ^ i) j
        _ ≤ M * ρ ^ j * (1 - θ)⁻¹ := by
          rw [← (hmajor j).tsum_eq]
          exact (hmajor j).summable.sum_le_tsum _ (fun i _ ↦ by positivity)
    have hWnorm := tsum_of_norm_bounded (hmajor j) (hunstable j)
    change ‖F j - ∑' i, W j i‖ ≤ 2 * M / (1 - θ) * ρ ^ j
    calc
      _ ≤ ‖F j‖ + ‖∑' i, W j i‖ := norm_sub_le _ _
      _ ≤ (M * ρ ^ j * (1 - θ)⁻¹) + (M * ρ ^ j * (1 - θ)⁻¹) := add_le_add hFnorm hWnorm
      _ = _ := by rw [div_eq_mul_inv]; ring

end RestartedCG

#print axioms RestartedCG.shadowingGreen
