module

public import RestartedCG.DerivativeTubeContinuationStatement

@[expose] public section


open Set

namespace ForsytheCG

theorem derivativeTubeContinuation : DerivativeTubeContinuation := by
  intro E _ _ J V T δ M hT hδ hM hMT hDer hBound t ht
  let f (x : ℝ) := ‖J x - J 0‖
  have hf : ContinuousOn f (Icc 0 T) :=
    ((show ContinuousOn J (Icc 0 T) from fun s hs ↦ (hDer s hs).continuousAt.continuousWithinAt).sub
      continuousOn_const).norm
  have hf0 : f 0 = 0 := by simp [f]
  by_contra hp
  have hδt : δ ≤ f t := le_of_not_gt hp
  let S := Icc (0 : ℝ) t ∩ f ⁻¹' {δ}
  have hS : IsCompact S := by
    have hc : Continuous (fun x : Icc (0 : ℝ) t ↦ f x) :=
      continuousOn_iff_continuous_domRestrict.mp (hf.mono (Icc_subset_Icc_right ht.2))
    have hclosed := (isClosed_singleton : IsClosed ({δ} : Set ℝ)).preimage hc
    exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter_preimage_val_iff.mp hclosed) inter_subset_left
  have hS₀ : S.Nonempty := by
    have hInt := intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc_right ht.2))
    obtain ⟨y, hy, he⟩ := hInt (show δ ∈ Icc (f 0) (f t) from ⟨by simpa only [hf0] using hδ.le, hδt⟩)
    exact ⟨y, hy, he⟩
  obtain ⟨m, hm, hMin⟩ := hS.exists_isMinOn hS₀ continuous_id.continuousOn
  have hm₀ : 0 ≤ m := hm.1.1
  have hmT : m ≤ T := hm.1.2.trans ht.2
  have hmδ : f m = δ := hm.2
  have hSeg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) m) : f s ≤ δ := by
    by_contra hbad
    have hδs : δ < f s := lt_of_not_ge hbad
    have hInt := intermediate_value_Icc hs.1 (hf.mono (Icc_subset_Icc_right (hs.2.trans hmT)))
    obtain ⟨y, hy, he⟩ := hInt (show δ ∈ Icc (f 0) (f s) from ⟨by simpa only [hf0] using hδ.le, hδs.le⟩)
    have hylt : y < s := lt_of_le_of_ne hy.2 (fun hs' ↦ hδs.ne (hs' ▸ he.symm))
    exact ((hMin (show y ∈ S from ⟨⟨hy.1, hy.2.trans (hs.2.trans hm.1.2)⟩, he⟩)).not_gt
      (hylt.trans_le hs.2))
  have hIncl : Icc (0 : ℝ) m ⊆ Icc 0 T := Icc_subset_Icc_right hmT
  have hLimited : ‖J m - J 0‖ ≤ M * |m-0| :=
    (convex_Icc (0 : ℝ) m).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hDer s (hIncl hs)).hasDerivWithinAt)
      (fun s hs ↦ hBound s (hIncl hs) (hSeg s hs)) ⟨le_rfl, hm₀⟩ ⟨hm₀, le_rfl⟩
  rw [sub_zero, abs_of_nonneg hm₀] at hLimited
  change f m ≤ M * m at hLimited
  rw [hmδ] at hLimited
  exact hMT.not_ge (hLimited.trans (mul_le_mul_of_nonneg_left hmT hM))

end ForsytheCG
