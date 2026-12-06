module

public import RestartedCG.QuarticExampleRawResidualStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

private theorem factorDifference (c d : Fin 4 → ℝ) (x : ℝ) (hx : x ∈ Set.Ioo 1 10) :
    |prescribedRawFactor c x - prescribedRawFactor d x| ≤ 11110 * ‖c - d‖ := by
  have h : prescribedRawFactor c x - prescribedRawFactor d x =
      ∑ i : Fin 4, (c - d) i * x ^ ((i : ℕ) + 1) := by
    simp only [prescribedRawFactor, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : Fin 4, ‖c - d‖ * (10 : ℝ) ^ ((i : ℕ) + 1) := Finset.sum_le_sum fun i _ ↦ by
      have hx₀ := zero_le_one.trans hx.1.le
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx₀ _)]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (c - d) i)
        (pow_le_pow_left₀ hx₀ hx.2.le _) (pow_nonneg hx₀ _) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; norm_num [Fin.sum_univ_four]; ring

private theorem rawFactorUpper (c : Fin 4 → ℝ) (hc : ‖c‖ ≤ supplementDyadic 65)
    (x : ℝ) (hx : x ∈ Set.Ioo 1 10) : |prescribedRawFactor c x| ≤ supplementDyadic 80 := by
  have h := factorDifference c 0 x hx
  have h0 : prescribedRawFactor 0 x = 1 := by simp [prescribedRawFactor]
  rw [h0, sub_zero] at h
  calc
    _ = |prescribedRawFactor c x - 1 + 1| := by ring_nf
    _ ≤ |prescribedRawFactor c x - 1| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ 11110 * supplementDyadic 65 + 1 := by
      rw [abs_one]
      exact add_le_add (h.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) le_rfl
    _ ≤ _ := by norm_num [supplementDyadic]

private theorem tinyProduct (a b : ℤ) (h : a - 900000 < b) :
    supplementDyadic a * supplementDyadic (-900000) < supplementDyadic b := by
  unfold supplementDyadic
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

theorem prescribedRawNumeratorPerturbation
    (nodes w₀ w : Fin 8 → ℝ) (c₀ c : Fin 4 → ℝ)
    (hn : ∀ i, nodes i ∈ Set.Ioo 1 10) (hw : ∀ i, |w₀ i| ≤ 1)
    (h0 : ‖c₀‖ ≤ supplementDyadic 65) (hc : ‖c‖ ≤ supplementDyadic 65)
    (hdiff : ‖c - c₀‖ ≤ supplementDyadic 144 * ‖w - w₀‖) :
    (∀ i, |prescribedRawFactor c (nodes i) - prescribedRawFactor c₀ (nodes i)| ≤
      supplementDyadic 158 * ‖w - w₀‖) ∧
    (∀ i, |prescribedRawNumerator nodes w c i - prescribedRawNumerator nodes w₀ c₀ i| ≤
      supplementDyadic 241 * ‖w - w₀‖) := by
  let Δ := ‖w - w₀‖
  let p₀ (i : Fin 8) := prescribedRawFactor c₀ (nodes i)
  let p (i : Fin 8) := prescribedRawFactor c (nodes i)
  let N₀ := prescribedRawNumerator nodes w₀ c₀
  let N := prescribedRawNumerator nodes w c
  have hp₀ (i : Fin 8) : |p₀ i| ≤ supplementDyadic 80 := rawFactorUpper c₀ h0 _ (hn i)
  have hp' (i : Fin 8) : |p i| ≤ supplementDyadic 80 := rawFactorUpper c hc _ (hn i)
  have hpd (i : Fin 8) : |p i - p₀ i| ≤ supplementDyadic 158 * Δ := by
    apply (factorDifference c c₀ _ (hn i)).trans
    apply (mul_le_mul_of_nonneg_left hdiff (by norm_num)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [supplementDyadic]) (norm_nonneg _)
  have hpadd (i : Fin 8) : |p i + p₀ i| ≤ supplementDyadic 81 := by
    exact (abs_add_le _ _).trans ((add_le_add (hp' i) (hp₀ i)).trans (by norm_num [supplementDyadic]))
  have hN (i : Fin 8) : |N i - N₀ i| ≤ supplementDyadic 241 * Δ := by
    have heq : N i - N₀ i = (w i - w₀ i) * (p i) ^ 2 +
        w₀ i * ((p i - p₀ i) * (p i + p₀ i)) := by
      dsimp only [N, N₀, prescribedRawNumerator, p, p₀]
      ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (p i))]
    have hterm₁ : |w i - w₀ i| * (p i) ^ 2 ≤ Δ * supplementDyadic 160 := by
      apply mul_le_mul _ _ (sq_nonneg _) (norm_nonneg _)
      · exact by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (w - w₀) i
      · have h := pow_le_pow_left₀ (abs_nonneg _) (hp' i) 2
        rw [sq_abs] at h
        exact h.trans (by norm_num [supplementDyadic])
    have hterm₂ : |w₀ i| * (|p i - p₀ i| * |p i + p₀ i|) ≤
        supplementDyadic 239 * Δ := by
      calc
        _ ≤ 1 * ((supplementDyadic 158 * Δ) * supplementDyadic 81) :=
          mul_le_mul (hw i) (mul_le_mul (hpd i) (hpadd i)
            (abs_nonneg _) (mul_nonneg (zpow_pos (by norm_num) _).le (norm_nonneg _)))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        _ = _ := by norm_num [supplementDyadic] <;> ring
    apply (add_le_add hterm₁ hterm₂).trans
    rw [mul_comm Δ, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [supplementDyadic]) (norm_nonneg _)
  exact ⟨hpd, hN⟩

theorem prescribedRawFactorStability : PrescribedRawFactorStability := by
  intro nodes w₀ w c₀ c hn hw hp h0 hc hdiff hbase hZ₀
  let Δ := ‖w - w₀‖
  let p₀ (i : Fin 8) := prescribedRawFactor c₀ (nodes i)
  let p (i : Fin 8) := prescribedRawFactor c (nodes i)
  let N₀ := prescribedRawNumerator nodes w₀ c₀
  let N := prescribedRawNumerator nodes w c
  let Z₀ := prescribedRawNormalization nodes w₀ c₀
  let Z := prescribedRawNormalization nodes w c
  obtain ⟨hpd, hN⟩ := prescribedRawNumeratorPerturbation nodes w₀ w c₀ c hn hw h0 hc hdiff
  have hZdiff : |Z - Z₀| ≤ supplementDyadic 244 * Δ := by
    change |(∑ i, N i) - ∑ i, N₀ i| ≤ _
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum fun i _ ↦ hN i).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [supplementDyadic]) (norm_nonneg _)
  change (∀ i, supplementDyadic (-31) < |p i|) ∧ supplementDyadic (-80) < Z ∧ _
  refine ⟨?_, ?_, hZdiff⟩
  · intro i
    have ht := (hpd i).trans_lt
      ((mul_le_mul_of_nonneg_left hp (zpow_pos (by norm_num) _).le).trans_lt
        (tinyProduct 158 (-31) (by norm_num)))
    have hbig := hbase i
    change supplementDyadic (-30) < |p₀ i| at hbig
    have htri : |p₀ i| ≤ |p i| + |p i - p₀ i| := by
      calc
        _ = |p i - (p i - p₀ i)| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
    have hb : supplementDyadic (-30) = 2 * supplementDyadic (-31) := by norm_num [supplementDyadic]
    linarith only [ht, hbig, htri, hb]
  · have ht := hZdiff.trans_lt
      ((mul_le_mul_of_nonneg_left hp (zpow_pos (by norm_num) _).le).trans_lt
        (tinyProduct 244 (-80) (by norm_num)))
    have hh := (abs_lt.mp ht).1
    have hb : supplementDyadic (-79) = 2 * supplementDyadic (-80) := by norm_num [supplementDyadic]
    change supplementDyadic (-79) < Z₀ at hZ₀
    linarith only [hh, hb, hZ₀]

end ForsytheCG