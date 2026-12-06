module

public import RestartedCG.QuarticExampleRawCoefficientStatement
public import RestartedCG.QuarticExampleGramPerturbation

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

theorem prescribedRawCoefficientStability : PrescribedRawCoefficientStability := by
  intro nodes w₀ w hn hw₀ hsum select hs hgap hdist
  let Γ₀ := prescribedRawGram nodes w₀
  let Γ := prescribedRawGram nodes w
  let m := prescribedRawMomentRhs nodes
  let Δ := ‖w - w₀‖
  have hbase := prescribedRawGramInverse nodes w₀ hn hw₀ select hs hgap
  have hpert := prescribedSignedGramPerturbation nodes w₀ w hn hw₀ select hs hgap hdist
  obtain ⟨c₀, hc₀, _⟩ := hbase.2 (-m w₀)
  obtain ⟨c, hc, _⟩ := hpert.2 (-m w)
  change Γ₀.mulVec c₀ = -m w₀ at hc₀
  change Γ.mulVec c = -m w at hc
  have hw₀' (i : Fin 8) : |w₀ i| ≤ 1 := by
    rw [abs_of_nonneg (hw₀ i), ← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hw₀ j) (Finset.mem_univ i)
  have hΔ : Δ ≤ 1 :=
    hdist.trans (by
      change (2 : ℝ) ^ (-900000 : ℤ) ≤ 1
      rw [← zpow_zero (2 : ℝ)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hw (i : Fin 8) : |w i| ≤ 2 := by
    calc
      _ = |(w - w₀) i + w₀ i| := by simp
      _ ≤ |(w - w₀) i| + |w₀ i| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add
        ((by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w - w₀) i : _ ≤ Δ).trans hΔ)
        (hw₀' i)
      _ = _ := by norm_num
  have hmN (u : Fin 8 → ℝ) (hu : ∀ i, |u i| ≤ 2) : ‖m u‖ ≤ supplementDyadic 14 := by
    apply (pi_norm_le_iff_of_nonneg (zpow_pos (by norm_num) _).le).2
    intro i
    rw [Real.norm_eq_abs]
    exact ((prescribedRawMomentBounds nodes hn).2.2.1 u hu i).le
  have hbound₀ : ‖c₀‖ ≤ supplementDyadic 65 := by
    have h := hbase.1 c₀
    change ‖c₀‖ ≤ supplementDyadic 50 * ‖Γ₀.mulVec c₀‖ at h
    rw [hc₀, norm_neg] at h
    apply h.trans
    exact (mul_le_mul_of_nonneg_left (hmN w₀ (fun i ↦ (hw₀' i).trans (by norm_num)))
      (zpow_pos (by norm_num) _).le).trans (by norm_num [supplementDyadic])
  have hbound : ‖c‖ ≤ supplementDyadic 65 := by
    have h := hpert.1 c
    change ‖c‖ ≤ supplementDyadic 51 * ‖Γ.mulVec c‖ at h
    rw [hc, norm_neg] at h
    apply h.trans
    exact (mul_le_mul_of_nonneg_left (hmN w hw)
      (zpow_pos (by norm_num) _).le).trans (by norm_num [supplementDyadic])
  have hdiff : Γ = Γ₀ + prescribedRawGram nodes (w - w₀) := by
    ext i j
    change prescribedRawGram nodes w i j =
      prescribedRawGram nodes w₀ i j + prescribedRawGram nodes (w - w₀) i j
    unfold prescribedRawGram finiteMomentGram
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.sub_apply]
    ring
  have hmDiff : ‖m w - m w₀‖ ≤ supplementDyadic 13 * Δ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zpow_pos (by norm_num) _).le (norm_nonneg _))).2
    intro i
    change ‖prescribedMoment nodes (i : ℕ) w - prescribedMoment nodes (i : ℕ) w₀‖ ≤ _
    rw [← map_sub]
    exact ((prescribedMoment nodes i).le_opNorm (w - w₀)).trans
      (mul_le_mul_of_nonneg_right ((prescribedRawMomentBounds nodes hn).2.1 w i).2.le (norm_nonneg _))
  have hImage : Γ.mulVec (c - c₀) =
      -(m w - m w₀) - (prescribedRawGram nodes (w - w₀)).mulVec c₀ := by
    rw [Matrix.mulVec_sub, hc]
    have hh : Γ.mulVec c₀ = -m w₀ + (prescribedRawGram nodes (w - w₀)).mulVec c₀ := by
      rw [hdiff, Matrix.add_mulVec, hc₀]
    rw [hh]
    abel
  have hΓDiff : ‖(prescribedRawGram nodes (w - w₀)).mulVec c₀‖ ≤ supplementDyadic 92 * Δ := by
    apply (prescribedRawGramActionNorm nodes (w - w₀) hn c₀).trans
    have hC : (88880000 : ℝ) * supplementDyadic 65 ≤ supplementDyadic 92 := by
      norm_num [supplementDyadic]
    calc
      _ ≤ 88880000 * Δ * supplementDyadic 65 :=
        mul_le_mul_of_nonneg_left hbound₀ (by positivity)
      _ = (88880000 * supplementDyadic 65) * Δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  have hImageNorm : ‖Γ.mulVec (c - c₀)‖ ≤ supplementDyadic 93 * Δ := by
    rw [hImage]
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    apply (add_le_add hmDiff hΓDiff).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [supplementDyadic]) (norm_nonneg _)
  refine ⟨c₀, c, hc₀, hc, hbound₀, hbound, ?_⟩
  have hCdiff := hpert.1 (c - c₀)
  apply hCdiff.trans
  apply (mul_le_mul_of_nonneg_left hImageNorm (zpow_pos (by norm_num) _).le).trans
  change supplementDyadic 51 * (supplementDyadic 93 * Δ) ≤ supplementDyadic 144 * Δ
  rw [← mul_assoc, show supplementDyadic 51 * supplementDyadic 93 = supplementDyadic 144 by
    norm_num [supplementDyadic]]

end ForsytheCG