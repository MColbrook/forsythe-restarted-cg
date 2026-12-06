module

public import RestartedCG.DiagonalSpectralResolventStatement

@[expose] public section


namespace ForsytheCG

theorem diagonalSpectralResolvent : DiagonalSpectralResolvent := by
  classical
  intro A _ _ ι _ L P eig z C δ R hC hδ hSum hP hNorm hDist
  have hDen (i : ι) : z-eig i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hDist i))
  have hLeft (i : ι) : (z • (1 : A) - L) * ((z-eig i)⁻¹ • P i) = P i := by
    rw [mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, (hP i).1, ← sub_smul, smul_smul,
      inv_mul_cancel₀ (hDen i), one_smul]
  have hRight (i : ι) : ((z-eig i)⁻¹ • P i) * (z • (1 : A) - L) = P i := by
    rw [smul_mul_assoc, mul_sub, mul_smul_comm, mul_one, (hP i).2, ← sub_smul, smul_smul,
      inv_mul_cancel₀ (hDen i), one_smul]
  refine ⟨?_, ?_, ?_⟩
  · change (z • (1 : A) - L) * (∑ i, (z-eig i)⁻¹ • P i) = 1
    simpa only [Finset.mul_sum, hLeft] using hSum
  · change (∑ i, (z-eig i)⁻¹ • P i) * (z • (1 : A) - L) = 1
    simpa only [Finset.sum_mul, hRight] using hSum
  · change ‖∑ i, (z-eig i)⁻¹ • P i‖ ≤ _
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : ι, δ⁻¹ * C := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, norm_inv]
        exact mul_le_mul ((inv_le_inv₀ (hδ.trans_le (hDist i)) hδ).2 (hDist i)) (hNorm i)
          (norm_nonneg _) (inv_nonneg.mpr hδ.le)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]; ring

end ForsytheCG
