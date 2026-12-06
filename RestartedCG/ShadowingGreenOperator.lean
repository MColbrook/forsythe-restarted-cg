module

public import RestartedCG.ShadowingGreenOperatorStatement
public import RestartedCG.ShadowingFixedPoint
public import RestartedCG.ShadowingGreen
public import RestartedCG.ShadowingPower

@[expose] public section


namespace RestartedCG

open scoped ENNReal BigOperators

theorem shadowingGreenOperator : shadowingGreenOperatorStatement := by
  intro E _ _ _ L P Q U ρ θ C hρ hρ₁ hθ hθ₁ hC hPQ hQQ hLU hQU hstable hunstable
  let Y := ShadowingSequence E
  let c := 2 * C / (1 - θ)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) hC) (sub_nonneg.mpr hθ₁.le)
  let F := shadowingCoordinate (E := E) ρ
  let S (f : Y) := shadowingForward L P (F f)
  let W (f : Y) := shadowingBackwardTerm U Q (F f)
  let V (f : Y) (j : ℕ) := S f j - ∑' i, W f j i
  have hF (f : Y) (j : ℕ) : ‖F f j‖ ≤ ‖f‖ * ρ ^ j := by
    dsimp only [F]
    rw [shadowingCoordinate, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hρ j),
      mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f j)
      (pow_pos hρ j).le
  have hG (f : Y) :
      (∀ j, Summable (W f j)) ∧ (∀ j, V f (j + 1) - L (V f j) = F f j) ∧
        (∀ j, ‖V f j‖ ≤ c * ‖f‖ * ρ ^ j) := by
    obtain ⟨ha, hb⟩ := shadowingPower E L P Q U (F f) ρ θ C ‖f‖
      hρ hθ hC (norm_nonneg _) (hF f) hstable hunstable
    obtain ⟨hs, hri, hn⟩ := shadowingGreen E L P Q U (F f) ρ θ (C * ‖f‖)
      hρ hρ₁ hθ hθ₁ (mul_nonneg hC (norm_nonneg _)) hPQ hQQ hLU hQU ha hb
    refine ⟨hs, hri, fun j ↦ (hn j).trans_eq ?_⟩
    dsimp [c]
    ring
  have hFadd (f g : Y) (j : ℕ) : F (f + g) j = F f j + F g j := by
    change ρ ^ j • (f j + g j) = ρ ^ j • f j + ρ ^ j • g j
    rw [smul_add]
  have hFsmul (a : ℝ) (f : Y) (j : ℕ) : F (a • f) j = a • F f j := by
    change ρ ^ j • (a • f j) = a • (ρ ^ j • f j)
    rw [smul_smul, smul_smul, mul_comm]
  have hVadd (f g : Y) (j : ℕ) : V (f + g) j = V f j + V g j := by
    have hS : S (f + g) j = S f j + S g j := by
      simp only [S, shadowingForward, hFadd, map_add, Finset.sum_add_distrib]
    have hW : (∑' i, W (f + g) j i) = (∑' i, W f j i) + ∑' i, W g j i := by
      calc
        _ = ∑' i, (W f j i + W g j i) := by
          apply tsum_congr
          intro i
          simp only [W, shadowingBackwardTerm, hFadd, map_add]
        _ = _ := ((hG f).1 j).tsum_add ((hG g).1 j)
    dsimp only [V]
    rw [hS, hW]
    abel
  have hVsmul (a : ℝ) (f : Y) (j : ℕ) : V (a • f) j = a • V f j := by
    have hS : S (a • f) j = a • S f j := by
      simp only [S, shadowingForward, hFsmul, map_smul, Finset.smul_sum]
    have hW : (∑' i, W (a • f) j i) = a • ∑' i, W f j i := by
      calc
        _ = ∑' i, a • W f j i := by
          apply tsum_congr
          intro i
          simp only [W, shadowingBackwardTerm, hFsmul, map_smul]
        _ = _ := ((hG f).1 j).tsum_const_smul a
    dsimp only [V]
    rw [hS, hW, smul_sub]
  let v (f : Y) (j : ℕ) := (ρ ^ j)⁻¹ • V f j
  have hv (f : Y) (j : ℕ) : ‖v f j‖ ≤ c * ‖f‖ := by
    have hj := pow_pos hρ j
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj)]
    exact (mul_le_mul_of_nonneg_left ((hG f).2.2 j) (inv_nonneg.mpr hj.le)).trans_eq
      (by field_simp)
  let k (f : Y) : Y := ⟨v f, memℓp_infty ⟨c * ‖f‖, by
    rintro _ ⟨j, rfl⟩
    exact hv f j⟩⟩
  let A : Y →ₗ[ℝ] Y :=
    { toFun := k
      map_add' := fun f g ↦ by
        apply lp.ext
        funext j
        change v (f + g) j = v f j + v g j
        simp only [v, hVadd, smul_add]
      map_smul' := fun a f ↦ by
        apply lp.ext
        funext j
        change v (a • f) j = a • v f j
        simp only [v, hVsmul, smul_smul]
        rw [mul_comm] }
  have hA (f : Y) : ‖A f‖ ≤ c * ‖f‖ :=
    lp.norm_le_of_forall_le' _ (hv f)
  let K := A.mkContinuous c hA
  refine ⟨K, A.mkContinuous_norm_le hc hA, ?_⟩
  have hK (f : Y) (j : ℕ) : shadowingCoordinate ρ (K f) j = V f j := by
    change ρ ^ j • ((ρ ^ j)⁻¹ • V f j) = V f j
    rw [smul_smul, mul_inv_cancel₀ (pow_pos hρ j).ne', one_smul]
  intro f j
  rw [hK, hK]
  exact (hG f).2.1 j

theorem shadowingBlockOrbit : shadowingBlockOrbitStatement := by
  intro E _ _ _ B L P Q U p ρ θ C r δ M η hρ hρ₁ hθ hθ₁ hC hr hδ hM
    hcontract hball hPQ hQQ hLU hQU hstable hunstable hzero hlip
  obtain ⟨K, hK, hright⟩ := shadowingGreenOperator E L P Q U ρ θ C hρ hρ₁ hθ hθ₁ hC
    hPQ hQQ hLU hQU hstable hunstable
  exact shadowingFixedPoint E B L p ρ r δ M η K hρ hρ₁ hr hδ (hK.trans hM)
    hcontract hball hright hzero hlip

end RestartedCG