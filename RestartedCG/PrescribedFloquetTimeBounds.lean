module

public import RestartedCG.PrescribedFloquetTimeBoundsStatement

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

private theorem timeDyadicMul (m n : ℤ) :
    supplementDyadic m * supplementDyadic n = supplementDyadic (m + n) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem timeDyadicLE {m n : ℤ} (h : m ≤ n) :
    supplementDyadic m ≤ supplementDyadic n := zpow_le_zpow_right₀ (by norm_num) h

private theorem timeDyadicLT {m n : ℤ} (h : m < n) :
    supplementDyadic m < supplementDyadic n := zpow_lt_zpow_right₀ (by norm_num) h

private theorem timeDyadicNonneg (m : ℤ) : 0 ≤ supplementDyadic m := zpow_nonneg (by norm_num) _

set_option maxHeartbeats 3000000 in
theorem prescribedFloquetTimeBounds : PrescribedFloquetTimeBounds := by
  intro R _ _ _ X Y A A₁ B T E P Q P₁ Q₁ P₂ Q₂ hT hX₀ hXT hA hXY hX' hY' hA' hXYBound hEBound hB hAB
  let _ : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  have hE (t s : ℝ) : E (t + s) = E t * E s := by
    dsimp only [E]
    rw [add_smul]
    exact exp_add_of_commute (((Commute.refl B).smul_left t).smul_right s)
  have hE₀ : E 0 = 1 := by simp only [E, zero_smul, exp_zero]
  have hEinv (t : ℝ) : E t * E (-t) = 1 ∧ E (-t) * E t = 1 := by
    constructor
    · rw [← hE, add_neg_cancel, hE₀]
    · rw [← hE, neg_add_cancel, hE₀]
  have hY₀ : Y 0 = 1 := by
    simpa only [hX₀, one_mul] using (hXY 0).1
  let Z (t : ℝ) := Y t * X (t + T)
  have hZ (t : ℝ) : HasDerivAt Z 0 t := by
    have ht : HasDerivAt (fun t : ℝ ↦ t + T) 1 t := (hasDerivAt_id t).add_const T
    have h := (hY' t).mul ((hX' (t + T)).scomp t ht)
    change HasDerivAt Z (-(Y t * A t) * X (t + T) +
      Y t * (1 • (A (t + T) * X (t + T)))) t at h
    simp only [hA t, one_smul, neg_mul, mul_assoc, neg_add_cancel] at h
    exact h
  have hZconst (t : ℝ) : Z t = X T := by
    have hDiff := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hZ t).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    have he : Z t - Z 0 = 0 := norm_le_zero_iff.mp (by simpa only [zero_mul] using hDiff)
    have hz : Z 0 = X T := by simp only [Z, hY₀, zero_add, one_mul]
    exact (sub_eq_zero.mp he).trans hz
  have hShift (t : ℝ) : X (t + T) = X t * E T := by
    calc
      X (t + T) = X t * Z t := by dsimp only [Z]; rw [← mul_assoc, (hXY t).1, one_mul]
      _ = _ := by rw [hZconst, hXT]
  have hPper : Function.Periodic P T := by
    intro t
    change X (t + T) * E (-(t + T)) = X t * E (-t)
    rw [hShift, neg_add_rev, hE, mul_assoc, ← mul_assoc (E T), (hEinv T).1, one_mul]
  have hPQ (t : ℝ) : P t * Q t = 1 ∧ Q t * P t = 1 ∧ X t = P t * E t := by
    constructor
    · dsimp only [P, Q]
      rw [mul_assoc, ← mul_assoc (E (-t)), (hEinv t).2, one_mul, (hXY t).1]
    constructor
    · dsimp only [Q, P]
      rw [mul_assoc, ← mul_assoc (Y t), (hXY t).2, one_mul, (hEinv t).1]
    · dsimp only [P]
      rw [mul_assoc, (hEinv t).2, mul_one]
  have hQper : Function.Periodic Q T := by
    intro t
    calc
      Q (t + T) = Q (t + T) * (P t * Q t) := by rw [(hPQ t).1, mul_one]
      _ = Q (t + T) * (P (t + T) * Q t) := by rw [hPper t]
      _ = (Q (t + T) * P (t + T)) * Q t := (mul_assoc _ _ _).symm
      _ = Q t := by rw [(hPQ (t + T)).2.1, one_mul]
  have hP₁ (t : ℝ) : HasDerivAt P (P₁ t) t := by
    have he : HasDerivAt (fun s : ℝ ↦ E (-s)) (-(E (-t) * B)) t := by
      simpa only [E, smul_neg, neg_smul, mul_neg] using hasDerivAt_exp_smul_const (-B) t
    have h := (hX' t).mul he
    change HasDerivAt P (A t * X t * E (-t) + X t * (-(E (-t) * B))) t at h
    convert h using 1
    dsimp only [P₁, P]
    noncomm_ring
  have hQ₁ (t : ℝ) : HasDerivAt Q (Q₁ t) t := by
    have he : HasDerivAt E (B * E t) t := hasDerivAt_exp_smul_const' B t
    have h := he.mul (hY' t)
    change HasDerivAt Q (B * E t * Y t + E t * (-(Y t * A t))) t at h
    convert h using 1
    dsimp only [Q₁, Q]
    noncomm_ring
  have hP₂ (t : ℝ) : HasDerivAt P₁ (P₂ t) t :=
    ((hA' t).mul (hP₁ t)).sub ((hP₁ t).mul_const B)
  have hQ₂ (t : ℝ) : HasDerivAt Q₁ (Q₂ t) t := by
    have h := ((hQ₁ t).const_mul B).sub ((hQ₁ t).mul (hA' t))
    change HasDerivAt Q₁ (B * Q₁ t - (Q₁ t * A t + Q t * A₁ t)) t at h
    have he : B * Q₁ t - (Q₁ t * A t + Q t * A₁ t) = Q₂ t := by
      dsimp only [Q₂]
      abel
    rwa [he] at h
  let C₀ := supplementDyadic 36300021
  let C₁ := supplementDyadic 54500030
  let C₂ := supplementDyadic 72700050
  let K := supplementDyadic 80000000
  let L := supplementDyadic 18200000
  have hL : 0 ≤ L := timeDyadicNonneg _
  have hA₀ (t : ℝ) : ‖A t‖ ≤ L := (hAB t).1.trans (timeDyadicLE (by norm_num))
  have hA₁ (t : ℝ) : ‖A₁ t‖ ≤ L := (hAB t).2.trans (timeDyadicLE (by norm_num))
  have hPBound (t : ℝ) : ‖P t‖ < C₀ := by
    obtain ⟨s, hs, he⟩ := hPper.exists_mem_Ico₀ hT t
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
    rw [he]
    calc
      ‖P s‖ ≤ supplementDyadic 18100010 * supplementDyadic 18200010 :=
        (norm_mul_le _ _).trans
          (mul_le_mul ((le_add_of_nonneg_right (norm_nonneg (Y s))).trans (hXYBound s hs'))
            (hEBound s hs').2 (norm_nonneg _) (timeDyadicNonneg _))
      _ = supplementDyadic 36300020 := by rw [timeDyadicMul]; norm_num
      _ < C₀ := timeDyadicLT (by norm_num)
  have hQBound (t : ℝ) : ‖Q t‖ < C₀ := by
    obtain ⟨s, hs, he⟩ := hQper.exists_mem_Ico₀ hT t
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
    rw [he]
    calc
      ‖Q s‖ ≤ supplementDyadic 18200010 * supplementDyadic 18100010 :=
        (norm_mul_le _ _).trans (mul_le_mul (hEBound s hs').1
          ((le_add_of_nonneg_left (norm_nonneg (X s))).trans (hXYBound s hs'))
          (norm_nonneg _) (timeDyadicNonneg _))
      _ = supplementDyadic 36300020 := by rw [timeDyadicMul]; norm_num
      _ < C₀ := timeDyadicLT (by norm_num)
  have hFirst (t : ℝ) : ‖P₁ t‖ < C₁ ∧ ‖Q₁ t‖ < C₁ := by
    have hCalc : L * C₀ + C₀ * L = supplementDyadic 54500022 := by
      rw [mul_comm C₀ L, ← two_mul]
      dsimp only [L, C₀]
      rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, timeDyadicMul, timeDyadicMul]
      norm_num
    have hLt : L * C₀ + C₀ * L < C₁ := hCalc ▸ timeDyadicLT (by norm_num)
    exact ⟨((norm_sub_le _ _).trans
        (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul (hA₀ t) (hPBound t).le (norm_nonneg _) hL))
          ((norm_mul_le _ _).trans (mul_le_mul (hPBound t).le hB (norm_nonneg _) (timeDyadicNonneg _))))).trans_lt hLt,
      ((norm_sub_le _ _).trans
        (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul hB (hQBound t).le (norm_nonneg _) hL))
          ((norm_mul_le _ _).trans (mul_le_mul (hQBound t).le (hA₀ t) (norm_nonneg _) (timeDyadicNonneg _))))).trans_lt hLt⟩
  have hSecond (t : ℝ) : ‖P₂ t‖ < C₂ ∧ ‖Q₂ t‖ < C₂ := by
    have hcLe : C₀ ≤ C₁ := timeDyadicLE (by norm_num)
    have hLt : L * C₁ + L * C₁ + L * C₁ < C₂ := by
      have h0 : 0 ≤ L * C₁ := mul_nonneg hL (timeDyadicNonneg _)
      calc
        _ ≤ 4 * (L * C₁) := by linarith
        _ = supplementDyadic 72700032 := by
          dsimp only [L, C₁]
          rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic], timeDyadicMul, timeDyadicMul]
          norm_num
        _ < C₂ := timeDyadicLT (by norm_num)
    have hMul (a b : R) (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ C₁) : ‖a * b‖ ≤ L * C₁ :=
      (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hL)
    have hMul' (a b : R) (ha : ‖a‖ ≤ C₁) (hb : ‖b‖ ≤ L) : ‖a * b‖ ≤ L * C₁ := by
      rw [mul_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) (timeDyadicNonneg _))
    exact ⟨((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hMul _ _ (hA₁ t) ((hPBound t).le.trans hcLe))
        (hMul _ _ (hA₀ t) (hFirst t).1.le))) (hMul' _ _ (hFirst t).1.le hB))).trans_lt hLt,
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (hMul _ _ hB (hFirst t).2.le) (hMul' _ _ (hFirst t).2.le (hA₀ t))))
        (hMul' _ _ ((hQBound t).le.trans hcLe) (hA₁ t)))).trans_lt hLt⟩
  have hAll (t : ℝ) : ‖P t‖ + ‖Q t‖ + ‖P₁ t‖ + ‖P₂ t‖ < K := by
    have hc₀ : C₀ ≤ C₂ := timeDyadicLE (by norm_num)
    have hc₁ : C₁ ≤ C₂ := timeDyadicLE (by norm_num)
    calc
      _ ≤ C₂ + C₂ + C₂ + C₂ := add_le_add (add_le_add (add_le_add
        ((hPBound t).le.trans hc₀) ((hQBound t).le.trans hc₀)) ((hFirst t).1.le.trans hc₁)) (hSecond t).1.le
      _ = supplementDyadic 72700052 := by
        rw [show C₂ + C₂ + C₂ + C₂ = 4 * C₂ by ring,
          show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
        dsimp only [C₂]
        rw [timeDyadicMul]
        norm_num
      _ < K := timeDyadicLT (by norm_num)
  refine ⟨hPper, hQper, hPQ, (fun t ↦ ⟨hP₁ t, hQ₁ t, hP₂ t, hQ₂ t⟩),
    (fun t ↦ ⟨hPBound t, hQBound t, (hFirst t).1, (hFirst t).2, (hSecond t).1, (hSecond t).2, hAll t⟩),
    ?_⟩
  intro t u hu
  have hT : t ≤ t + u := le_add_of_nonneg_right hu
  have hFirstWide (s : ℝ) : ‖P₁ s‖ ≤ K := (hFirst s).1.le.trans (timeDyadicLE (by norm_num))
  have hSecondWide (s : ℝ) : ‖P₂ s‖ ≤ K := (hSecond s).1.le.trans (timeDyadicLE (by norm_num))
  have hFirstDiff := (convex_Icc t (t + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hP₁ s).hasDerivWithinAt) (fun s _ ↦ hFirstWide s) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  rw [add_sub_cancel_left, Real.norm_of_nonneg hu] at hFirstDiff
  refine ⟨hFirstDiff, ?_⟩
  let Err (s : ℝ) := P s - P t - (s - t) • P₁ t
  have hErr (s : ℝ) : HasDerivAt Err (P₁ s - P₁ t) s := by
    have hLinear : HasDerivAt (fun s : ℝ ↦ (s - t) • P₁ t) (P₁ t) s := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id s).sub_const t).smul_const (P₁ t))
    exact ((hP₁ s).sub_const (P t)).sub hLinear
  have hErrBound (s : ℝ) (hs : s ∈ Icc t (t + u)) : ‖P₁ s - P₁ t‖ ≤ K * u := by
    have h := (convex_Icc t (t + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hP₂ s).hasDerivWithinAt) (fun s _ ↦ hSecondWide s) ⟨le_rfl, hT⟩ hs
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.2]) (timeDyadicNonneg _))
  have h := (convex_Icc t (t + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hErr s).hasDerivWithinAt) hErrBound ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  simpa only [Err, sub_self, zero_smul, sub_zero, add_sub_cancel_left, Real.norm_of_nonneg hu,
    pow_two, ← mul_assoc] using h

end ForsytheCG
