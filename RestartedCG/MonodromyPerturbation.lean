module

public import RestartedCG.MonodromyPerturbationStatement

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

theorem monodromyPerturbation : MonodromyPerturbation := by
  intro A _ _ _ J E X T C ε hT hC hε hsmall hE hX₀ hODE hV hEbound
  have hX : ContinuousOn X (Icc 0 T) := fun t ht ↦ (hODE t ht).continuousAt.continuousWithinAt
  have hIntegral (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      X t - exp (t • J) = ∫ s in (0 : ℝ)..t, exp ((t - s) • J) * E s * X s := by
    let V (s : ℝ) := exp ((t - s) • J)
    let Z (s : ℝ) := V s * X s
    have hVcont : Continuous V :=
      (differentiable_exp_smul_const ℝ J).continuous.comp (continuous_const.sub continuous_id)
    have hSub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hDer (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) : HasDerivAt Z (V s * E s * X s) s := by
      have hs' := hSub hs
      have hVs : HasDerivAt V (-(V s * J)) s := by
        have hslope := (hasDerivAt_id s).const_sub t
        have he := (hasDerivAt_exp_smul_const J (t - s)).scomp s hslope
        simpa only [Function.comp_def, V, neg_one_smul] using he
      have hZ := hVs.mul (hODE s hs')
      change HasDerivAt Z (-(V s * J) * X s + V s * ((J + E s) * X s)) s at hZ
      have hEq : -(V s * J) * X s + V s * ((J + E s) * X s) = V s * E s * X s := by noncomm_ring
      rwa [hEq] at hZ
    have hDerC : ContinuousOn (fun s ↦ V s * E s * X s) (uIcc (0 : ℝ) t) :=
      (hVcont.continuousOn.mul (hE.mono hSub)).mul (hX.mono hSub)
    have hEval := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hDerC.intervalIntegrable
    rw [show Z t = X t by simp [Z, V], show Z 0 = exp (t • J) by simp [Z, V, hX₀]] at hEval
    exact hEval.symm
  have hNonempty : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨t₀, ht₀, hMax⟩ := isCompact_Icc.exists_isMaxOn hNonempty hX.norm
  let B := ‖X t₀‖
  have hB : 0 ≤ B := norm_nonneg _
  have hDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖X t - exp (t • J)‖ ≤ C * ε * B * t := by
    rw [hIntegral t ht]
    have hN := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (C := C * ε * B) (f := fun s ↦ exp ((t-s) • J) * E s * X s)
    have hNI : ∀ s ∈ uIoc (0 : ℝ) t, ‖exp ((t-s) • J) * E s * X s‖ ≤ C * ε * B := by
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hst : t - s ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1.le).trans ht.2⟩
      calc
        _ ≤ ‖exp ((t-s) • J)‖ * ‖E s‖ * ‖X s‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ C * ε * B := mul_le_mul (mul_le_mul (hV _ hst) (hEbound _ hsT) (norm_nonneg _) hC)
          (hMax hsT) (norm_nonneg _) (mul_nonneg hC hε)
    simpa only [sub_zero, abs_of_nonneg ht.1] using hN hNI
  have hBcap : B ≤ 2 * C := by
    have he := calc
      B ≤ ‖X t₀ - exp (t₀ • J)‖ + ‖exp (t₀ • J)‖ := norm_le_norm_sub_add _ _
      _ ≤ C * ε * B * t₀ + C := add_le_add (hDiff t₀ ht₀) (hV _ ht₀)
      _ ≤ (C * ε * T) * B + C := by
        apply add_le_add_left
        rw [mul_right_comm (C * ε) T B]
        exact mul_le_mul_of_nonneg_left ht₀.2 (mul_nonneg (mul_nonneg hC hε) hB)
      _ ≤ 1 / 2 * B + C := add_le_add_left (mul_le_mul_of_nonneg_right hsmall hB) _
    linarith only [he]
  refine ⟨hIntegral, fun t ht ↦ (hMax ht).trans hBcap, ?_⟩
  calc
    _ ≤ C * ε * B * T := hDiff T ⟨hT, le_rfl⟩
    _ ≤ C * ε * (2*C) * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBcap (mul_nonneg hC hε)) hT
    _ = _ := by ring

end ForsytheCG
