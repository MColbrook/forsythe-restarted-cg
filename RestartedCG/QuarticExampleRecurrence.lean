module

public import RestartedCG.QuarticExampleRecurrenceStatement
public import RestartedCG.QuarticExampleContractions

@[expose] public section


namespace ForsytheCG

open scoped BigOperators ENNReal

theorem prescribedGreenOrbitRecurrence : PrescribedGreenOrbitRecurrence := by
  intro E _ _ _ B_Fl P Q st cu nonlinear remainder u
  dsimp only
  intro hu hPQ hst hst₀ hcu₀ hcu hstCu hsum hfix
  let N := prescribedStart
  let A := prescribedEulerOperator B_Fl
  let x := prescribedGreenCoordinate u
  let f (k : ℕ) := prescribedGreenForce nonlinear remainder (N + k) (x k)
  let S (k : ℕ) := ∑ i ∈ Finset.range k, st (N + k) (N + i + 1) (f i)
  let W := prescribedGreenBackwardTerm cu nonlinear remainder u
  let C (k : ℕ) := ∑' i, W k i
  have hN : 0 < N := prescribedCGScales.2.2.1
  have hsqrt (k : ℕ) : 0 < Real.sqrt ((N + k : ℕ) : ℝ) :=
    Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (hN.trans_le (Nat.le_add_right _ _)))
  have hx (k : ℕ) : x k = S k - C k := by
    change (Real.sqrt ((N + k : ℕ) : ℝ))⁻¹ • u k = _
    rw [hfix k]
    change (Real.sqrt ((N + k : ℕ) : ℝ))⁻¹ •
      (Real.sqrt ((N + k : ℕ) : ℝ) • (S k - C k)) = _
    rw [smul_smul, inv_mul_cancel₀ (hsqrt k).ne', one_smul]
  have hs (k : ℕ) : S (k + 1) = A (N + k) (S k) + P (f k) := by
    dsimp only [S]
    rw [Finset.sum_range_succ, hst₀ k, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hst k i (Finset.mem_range.mp hi), ContinuousLinearMap.comp_apply]
  have hc₀ (k : ℕ) : A (N + k) (W k 0) = Q (f k) := by
    change A (N + k) (cu (N + k) (N + (k + 0) + 1) (f (k + 0))) = Q (f k)
    rw [← ContinuousLinearMap.comp_apply, hcu₀ k, Nat.add_zero]
  have hcstep (k i : ℕ) : A (N + k) (W k (i + 1)) = W (k + 1) i := by
    change A (N + k) (cu (N + k) (N + (k + (i + 1)) + 1) (f (k + (i + 1)))) =
      cu (N + (k + 1)) (N + ((k + 1) + i) + 1) (f ((k + 1) + i))
    rw [← ContinuousLinearMap.comp_apply, hcu k i, show k + (i + 1) = (k + 1) + i by omega]
  have hc (k : ℕ) : A (N + k) (C k) = Q (f k) + C (k + 1) := by
    dsimp only [C]
    rw [(A (N + k)).map_tsum (hsum k), ((A (N + k)).summable (hsum k)).tsum_eq_zero_add, hc₀]
    congr 1
    exact tsum_congr (hcstep k)
  refine ⟨?_, ?_, ?_⟩
  · change P (x 0) = 0
    rw [hx, map_sub]
    have hs0 : S 0 = 0 := by simp [S]
    have hc0 : P (C 0) = 0 := by
      dsimp only [C]
      rw [P.map_tsum (hsum 0)]
      have h0 (i : ℕ) : P (W 0 i) = 0 := by
        change P (cu (N + 0) (N + (0 + i) + 1) (f (0 + i))) = 0
        rw [Nat.add_zero, Nat.zero_add, ← ContinuousLinearMap.comp_apply, hstCu i]
        rfl
      change (∑' i, P (W 0 i)) = 0
      simp only [h0, tsum_zero]
    rw [hs0, map_zero, hc0, sub_self]
  · intro k
    change ‖(Real.sqrt ((N + k : ℕ) : ℝ))⁻¹ • u k‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsqrt k))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero u k).trans hu)
      (inv_nonneg.mpr (hsqrt k).le)
  · intro k
    change x (k + 1) = A (N + k) (x k) + f k
    rw [hx k, hx (k + 1), hs, map_sub, hc]
    calc
      _ = A (N + k) (S k) - (Q (f k) + C (k + 1)) + (P (f k) + Q (f k)) := by abel
      _ = _ := by rw [hPQ]

end ForsytheCG