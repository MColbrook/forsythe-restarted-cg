module

public import RestartedCG.EulerCorrectedStepStatement

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

theorem banachExponentialNorm : BanachExponentialNorm := by
  intro A _ _ _ _ x
  rw [Real.exp_eq_exp_ℝ]
  simp only [exp_eq_tsum ℝ]
  have hAbs := norm_expSeries_summable' (𝕂 := ℝ) x
  have hReal := (exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).summable
  apply (norm_tsum_le_tsum_norm hAbs).trans
  refine hAbs.tsum_mono hReal fun i ↦ ?_
  change ‖((i.factorial : ℝ)⁻¹) • x ^ i‖ ≤ ((i.factorial : ℝ)⁻¹) • ‖x‖ ^ i
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

private theorem expHalfLeTwo : Real.exp (1/2 : ℝ) ≤ 2 := by
  have hSquare : Real.exp (1/2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  nlinarith only [hSquare, Real.exp_one_lt_d9, sq_nonneg (Real.exp (1/2 : ℝ) - 2)]

theorem eulerCorrectedStep : EulerCorrectedStep := by
  intro A _ _ _ _ B t ht hStep
  let E (s : ℝ) := exp (s • (-B))
  let f (s : ℝ) := (1 + s • B) * E s
  let c := 2 * (t * ‖B‖)^2
  have hB : 0 ≤ ‖B‖ := norm_nonneg _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hcHalf : c ≤ 1/2 := by
    have hs := pow_le_pow_left₀ (mul_nonneg ht hB) hStep 2
    dsimp only [c]
    nlinarith only [hs]
  have hDer (s : ℝ) : HasDerivAt f (-((s • B) * B * E s)) s := by
    have hE : HasDerivAt E (-(B * E s)) s := by
      simpa only [E, neg_mul] using hasDerivAt_exp_smul_const' (-B) s
    have hA : HasDerivAt (fun s : ℝ ↦ (1 : A) + s • B) B s := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const B).const_add (1 : A)
    have h := hA.mul hE
    change HasDerivAt f (B * E s + (1 + s • B) * (-(B * E s))) s at h
    have he : B * E s + (1 + s • B) * (-(B * E s)) = -((s • B) * B * E s) := by noncomm_ring
    rwa [he] at h
  have hDB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : ‖-((s • B) * B * E s)‖ ≤ 2 * t * ‖B‖ ^ 2 := by
    have hSN : ‖s • (-B)‖ ≤ 1/2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1, norm_neg]
      exact (mul_le_mul_of_nonneg_right hs.2 hB).trans hStep
    have hE : ‖E s‖ ≤ 2 := (banachExponentialNorm A (s • (-B))).trans
      ((Real.exp_le_exp.mpr hSN).trans expHalfLeTwo)
    rw [norm_neg]
    calc
      _ ≤ ‖s • B‖ * ‖B‖ * ‖E s‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (t * ‖B‖) * ‖B‖ * 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 hB) hB) hE
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hf : ‖f t - 1‖ ≤ c := by
    have he := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hDer s).hasDerivWithinAt) hDB ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    have hf0 : f 0 = 1 := by simp [f, E]
    rw [hf0, sub_zero, Real.norm_of_nonneg ht] at he
    exact he.trans_eq (by dsimp only [c]; ring)
  have hp : ‖1 - f t‖ < 1 := by
    rw [norm_sub_rev]
    exact hf.trans_lt (hcHalf.trans_lt (by norm_num))
  let u := Units.oneSub (1 - f t) hp
  have hu : (u : A) = f t := by
    change (Units.oneSub (1 - f t) hp : A) = f t
    rw [Units.val_oneSub, sub_sub_cancel]
  have hComm : Commute B (u : A) := by
    rw [hu]
    exact ((Commute.one_right B).add_right ((Commute.refl B).smul_right t)).mul_right
      (((Commute.refl B).neg_right.smul_right t).exp_right)
  have hInvComm : Commute B (↑u⁻¹ : A) := hComm.units_inv_right
  have hInvDiff : (↑u⁻¹ : A) = 1 + (↑u⁻¹ : A) * (1 - (u : A)) := by
    rw [mul_sub, mul_one, Units.inv_mul]
    abel
  have hInvN : ‖(↑u⁻¹ : A)‖ ≤ 1 + ‖(↑u⁻¹ : A)‖ * c := by
    nth_rw 1 [hInvDiff]
    apply (norm_add_le _ _).trans
    rw [norm_one]
    apply add_le_add le_rfl
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (by rw [hu, norm_sub_rev]; exact hf) (norm_nonneg _))
  have hInvCap : ‖(↑u⁻¹ : A)‖ ≤ 1 + 2*c := by
    have hDen : 0 < 1-c := by linarith
    have hInvB : ‖(↑u⁻¹ : A)‖ ≤ 1/(1-c) := (le_div_iff₀ hDen).2 (by nlinarith only [hInvN])
    refine hInvB.trans ((div_le_iff₀ hDen).2 ?_)
    nlinarith only [mul_nonneg hc (sub_nonneg.mpr hcHalf)]
  have hDist : ‖(u : A) - 1‖ ≤ c := by rwa [hu]
  refine ⟨u, hu, hComm, hInvComm, hDist, ?_, ?_⟩
  · have hN := norm_le_norm_sub_add (u : A) 1
    rw [norm_one] at hN
    exact hN.trans ((add_le_add hDist le_rfl).trans (Real.add_one_le_exp c))
  · exact hInvCap.trans ((add_comm 1 (2*c)).le.trans ((Real.add_one_le_exp (2*c)).trans_eq
      (congrArg Real.exp (by dsimp only [c]; ring))))

end ForsytheCG
