module

public import RestartedCG.PrescribedFloquetTrajectoryTimeStatement

@[expose] public section


namespace ForsytheCG

theorem prescribedFloquetTrajectoryTime : PrescribedFloquetTrajectoryTime := by
  intro E _ _ G DG D₂G γ T D A A₁ hPeriod hγ hG hNorm
  have hD : 0 ≤ D := zpow_nonneg (by norm_num) _
  have hDa (t : ℝ) : HasDerivAt A (A₁ t) t :=
    (hG t).2.comp_hasDerivAt t (hγ t)
  have hΓ (t : ℝ) :
      HasDerivAt (fun t ↦ G (γ t)) (DG (γ t) (G (γ t))) t :=
    (hG t).1.comp_hasDerivAt t (hγ t)
  have hΓ₂ (t : ℝ) : ‖DG (γ t) (G (γ t))‖ ≤ D ^ 2 := by
    rw [pow_two]
    exact ((DG (γ t)).le_opNorm (G (γ t))).trans
      (mul_le_mul (hNorm t).2.1 (hNorm t).1 (norm_nonneg _) hD)
  refine ⟨(fun t ↦ by simp only [A, hPeriod t]), ?_, ?_⟩
  · intro t
    refine ⟨hDa t, (hNorm t).2.1, ?_⟩
    have hDy : D * D = supplementDyadic 6000000 := by
      dsimp only [D, supplementDyadic]
      rw [← zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num)]
      norm_num
    exact (((D₂G (γ t)).le_opNorm (G (γ t))).trans
      (mul_le_mul (hNorm t).2.2 (hNorm t).1 (norm_nonneg _) hD)).trans_eq hDy
  · intro t u hu
    let Err (s : ℝ) := γ s - γ t - (s - t) • G (γ t)
    have htu : t ≤ t + u := le_add_of_nonneg_right hu
    have hDer (s : ℝ) : HasDerivAt Err (G (γ s) - G (γ t)) s := by
      have hLin : HasDerivAt (fun s : ℝ ↦ (s - t) • G (γ t)) (G (γ t)) s := by
        simpa only [one_smul, id_eq] using (((hasDerivAt_id s).sub_const t).smul_const (G (γ t)))
      exact ((hγ s).sub_const (γ t)).sub hLin
    have hB (s : ℝ) (hs : s ∈ Set.Icc t (t + u)) : ‖G (γ s) - G (γ t)‖ ≤ D ^ 2 * u := by
      have h := (convex_Icc t (t + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hΓ s).hasDerivWithinAt) (fun s _ ↦ hΓ₂ s) ⟨le_rfl, htu⟩ hs
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.2]) (sq_nonneg _))
    have hb := (convex_Icc t (t + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hDer s).hasDerivWithinAt) hB ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩
    have he : γ t + u • G (γ t) - γ (t + u) = -Err (t + u) := by
      dsimp only [Err]
      rw [add_sub_cancel_left]
      abel
    rw [he, norm_neg]
    simpa only [Err, sub_self, zero_smul, sub_zero, add_sub_cancel_left, Real.norm_of_nonneg hu,
      pow_two, ← mul_assoc] using hb

end ForsytheCG
