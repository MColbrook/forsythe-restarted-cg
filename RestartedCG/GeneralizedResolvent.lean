module

public import RestartedCG.GeneralizedResolventStatement

@[expose] public section


namespace ForsytheCG

theorem generalizedResolvent : GeneralizedResolvent := by
  intro E _ _ A R eig z x m N hz hNm hInv
  let a := z-eig
  let Q := z • (1 : E →L[ℂ] E) - A
  let w (j : ℕ) := (a⁻¹)^j • (N^j) x
  let S (n : ℕ) := ∑ j ∈ Finset.range n, (a⁻¹)^(j+1) • (N^j) x
  have ha : a ≠ 0 := sub_ne_zero.mpr hz
  have hQ : Q = a • (1 : E →L[ℂ] E) - N := by
    change z • (1 : E →L[ℂ] E) - A = (z-eig) • 1 - (A - eig • 1)
    rw [sub_smul]
    abel
  have hStep (j : ℕ) : Q ((a⁻¹)^(j+1) • (N^j) x) = w j - w (j+1) := by
    rw [hQ, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, smul_sub, smul_smul]
    have hmul : (a⁻¹)^(j+1) * a = (a⁻¹)^j := by rw [pow_succ, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    rw [hmul]
    have hApp : N ((N^j) x) = (N^(j+1)) x := by
      rw [pow_succ']
      rfl
    rw [hApp]
  have hTel (n : ℕ) : Q (S n) = x-w n := by
    induction n with
    | zero => simp [S, w]
    | succ n ih =>
      change Q (∑ j ∈ Finset.range (n+1), (a⁻¹)^(j+1) • (N^j) x) = x - w (n+1)
      rw [Finset.sum_range_succ, map_add, show Q (∑ j ∈ Finset.range n, (a⁻¹)^(j+1) • (N^j) x) =
        x - w n from ih, hStep]
      abel
  have hZero : w m = 0 := by simp only [w, hNm, smul_zero]
  have hQx : Q (S m) = x := by rw [hTel, hZero, sub_zero]
  have hB : R (Q (S m)) = S m := hInv (S m)
  rw [hQx] at hB
  exact hB

end ForsytheCG
