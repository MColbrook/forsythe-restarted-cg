module

public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

private theorem dyadic_pos (a : ℤ) : 0 < supplementDyadic a :=
  zpow_pos (by norm_num) a

private theorem dyadic_lt {a b : ℤ} (h : a < b) : supplementDyadic a < supplementDyadic b :=
  zpow_lt_zpow_right₀ (by norm_num) h

private theorem dyadic_mul (a b : ℤ) :
    supplementDyadic a * supplementDyadic b = supplementDyadic (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm

private theorem dyadic_pow (a : ℤ) (n : ℕ) :
    supplementDyadic a ^ n = supplementDyadic (a * n) := by
  unfold supplementDyadic
  rw [zpow_mul, zpow_natCast]

private theorem dyadic_inv (a : ℤ) :
    (supplementDyadic a)⁻¹ = supplementDyadic (-a) :=
  (zpow_neg (2 : ℝ) a).symm

private theorem dyadic_zero : supplementDyadic 0 = 1 := zpow_zero _
private theorem dyadic_one : supplementDyadic 1 = 2 := zpow_one _
private theorem dyadic_two : supplementDyadic 2 = 4 := by norm_num [supplementDyadic]
private theorem dyadic_neg_two : supplementDyadic (-2) = 1 / 4 := by norm_num [supplementDyadic]

private theorem dyadic_double (a : ℤ) :
    supplementDyadic a + supplementDyadic a = supplementDyadic (a + 1) := by
  rw [← two_mul, ← dyadic_one, dyadic_mul, add_comm]

private theorem one_add_dyadic (a : ℤ) (ha : 0 < a) :
    1 + supplementDyadic a < supplementDyadic (a + 1) := by
  rw [← dyadic_double, ← dyadic_zero]
  exact add_lt_add_of_lt_of_le (dyadic_lt ha) le_rfl

private theorem dyadic_product_lt {x y : ℝ} {a b : ℤ}
    (hx : x < supplementDyadic a) (hy : y < supplementDyadic b) (hpos : 0 < y) :
    x * y < supplementDyadic (a + b) := by
  rw [← dyadic_mul]
  exact (mul_lt_mul_of_pos_right hx hpos).trans (mul_lt_mul_of_pos_left hy (dyadic_pos a))

theorem supplementHopfInverseScalars : SupplementHopfInverseScalars := by
  dsimp only [SupplementHopfInverseScalars]
  constructor
  · calc
      _ < supplementDyadic 18100000 ^ 2 * supplementDyadic 3000000 *
          supplementDyadic (21200000 + 1) * supplementDyadic 400000 :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left (one_add_dyadic 21200000 (by norm_num))
            (mul_pos (pow_pos (dyadic_pos _) _) (dyadic_pos _))) (dyadic_pos _)
      _ = _ := by simp only [dyadic_pow, dyadic_mul]; norm_num
  · exact dyadic_lt (by norm_num)

theorem supplementHopfContractionScalars : SupplementHopfContractionScalars := by
  dsimp only [SupplementHopfContractionScalars]
  have hR : 2 * supplementDyadic 70000000 * supplementDyadic 70000000 *
      supplementDyadic (-500000000) = supplementDyadic (-359999999) := by
    rw [← dyadic_one]
    simp only [dyadic_mul]
    norm_num
  refine ⟨hR, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · rw [hR]; exact dyadic_lt (by norm_num)
  · rw [hR]; exact dyadic_lt (by norm_num)
  · have hprod : 2 * supplementDyadic 70000000 * supplementDyadic 70000000 =
        supplementDyadic 140000001 := by
      rw [← dyadic_one]
      simp only [dyadic_mul]
      norm_num
    have hsum : supplementDyadic 140000001 + 1 < supplementDyadic (140000001 + 1) := by
      rw [add_comm]
      exact one_add_dyadic 140000001 (by norm_num)
    rw [hprod]
    calc
      _ < supplementDyadic 70000000 * supplementDyadic 70000000 *
          supplementDyadic (140000001 + 1) * supplementDyadic (-500000000) :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hsum (mul_pos (dyadic_pos _) (dyadic_pos _))) (dyadic_pos _)
      _ = _ := by simp only [dyadic_mul]; norm_num
  · rw [← dyadic_neg_two]
    exact dyadic_lt (by norm_num)

private theorem convolutionCoeffLt (q : ℝ) (e : ℤ) (hq : q / 3 < supplementDyadic e) :
    q * supplementDyadic 100000000 / 3 < supplementDyadic (e + 100000000) := by
  rw [← dyadic_mul]
  calc
    _ = (q / 3) * supplementDyadic 100000000 := by ring
    _ < _ := mul_lt_mul_of_pos_right hq (dyadic_pos _)

theorem supplementShadowingContractionScalars : SupplementShadowingContractionScalars := by
  dsimp only [SupplementShadowingContractionScalars]
  let M := supplementDyadic 600000000
  let K := supplementDyadic 100000000
  let L := supplementDyadic 250000000
  let R := supplementDyadic 410000000
  let C := 44 * K / 3
  change supplementDyadic 1200000000 = M ^ 2 ∧
    (supplementDyadic (-81000000))⁻¹ = supplementDyadic 81000000 ∧
    C * (L + R) < supplementDyadic 510000005 ∧
    352 * K / 3 * L < supplementDyadic 350000009 ∧
    176 * K / 3 * R < supplementDyadic 510000008 ∧
    (supplementDyadic (-81000000))⁻¹ < M ∧ C * (L + R) < M ∧
    352 * K / 3 * L < M ∧ 176 * K / 3 * R < M ^ 2 ∧
    C * (L + R) / M < 1 ∧ 2 * C * L / M + C * R / M ^ 2 < 1 / 2
  have hM : 0 < M := dyadic_pos _
  have hM_sq : M ^ 2 = supplementDyadic 1200000000 := by
    dsimp only [M]
    rw [dyadic_pow]
    norm_num
  have hinv : (supplementDyadic (-81000000))⁻¹ = supplementDyadic 81000000 := by
    rw [dyadic_inv]
    norm_num
  have hsum : L + R < supplementDyadic (410000000 + 1) := by
    calc
      L + R < R + R := add_lt_add_of_lt_of_le (dyadic_lt (by norm_num)) le_rfl
      _ = _ := dyadic_double _
  have hC : C < supplementDyadic (4 + 100000000) :=
    convolutionCoeffLt 44 4 (by norm_num [supplementDyadic])
  have hCL : 352 * K / 3 < supplementDyadic (9 + 100000000) :=
    convolutionCoeffLt 352 9 (by norm_num [supplementDyadic])
  have hCR : 176 * K / 3 < supplementDyadic (8 + 100000000) :=
    convolutionCoeffLt 176 8 (by norm_num [supplementDyadic])
  have hs : C * (L + R) < supplementDyadic 510000005 := by
    have h := dyadic_product_lt hC hsum (add_pos (dyadic_pos _) (dyadic_pos _))
    simpa only [show (4 + 100000000) + (410000000 + 1) = (510000005 : ℤ) by norm_num] using h
  have hL : 352 * K / 3 * L < supplementDyadic 350000009 := by
    calc
      _ < supplementDyadic (9 + 100000000) * L :=
        mul_lt_mul_of_pos_right hCL (dyadic_pos _)
      _ = _ := by dsimp only [L]; rw [dyadic_mul]; norm_num
  have hR : 176 * K / 3 * R < supplementDyadic 510000008 := by
    calc
      _ < supplementDyadic (8 + 100000000) * R :=
        mul_lt_mul_of_pos_right hCR (dyadic_pos _)
      _ = _ := by dsimp only [R]; rw [dyadic_mul]; norm_num
  have hsM : C * (L + R) < M := hs.trans (dyadic_lt (by norm_num))
  have hLM : 352 * K / 3 * L < M := hL.trans (dyadic_lt (by norm_num))
  have hRM : 176 * K / 3 * R < M ^ 2 := by
    rw [hM_sq]
    exact hR.trans (dyadic_lt (by norm_num))
  refine ⟨hM_sq.symm, hinv, hs, hL, hR, (by rw [hinv]; exact dyadic_lt (by norm_num)),
    hsM, hLM, hRM, ?_, ?_⟩
  · exact (div_lt_iff₀ hM).mpr (by simpa using hsM)
  · have hLquarter : 2 * C * L / M < 1 / 4 := by
      apply (div_lt_iff₀ hM).mpr
      dsimp only [C]
      linarith only [hLM]
    have hRquarter : C * R / M ^ 2 < 1 / 4 := by
      apply (div_lt_iff₀ (pow_pos hM _)).mpr
      dsimp only [C]
      linarith only [hRM]
    linarith only [hLquarter, hRquarter]

theorem supplementFloquetScalars : SupplementFloquetScalars := by
  dsimp only [SupplementFloquetScalars]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp : (0 : ℝ) < supplementDyadic 18100003 * supplementDyadic (-300000000) :=
      mul_pos (dyadic_pos _) (dyadic_pos _)
    calc
      _ < (supplementDyadic 18100003 * supplementDyadic (-300000000)) * 10 :=
        mul_lt_mul_of_pos_left (by norm_num) hp
      _ = _ := by ring
  · calc
      _ < supplementDyadic 4 * supplementDyadic 18100003 * supplementDyadic (-300000000) :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right (by norm_num [supplementDyadic]) (dyadic_pos _)) (dyadic_pos _)
      _ = supplementDyadic (-281899993) := by simp only [dyadic_mul]; norm_num
      _ < _ := dyadic_lt (by norm_num)
  · rw [← dyadic_neg_two]
    exact dyadic_lt (by norm_num)
  · rw [← dyadic_two, dyadic_pow, dyadic_mul, dyadic_mul]
    exact dyadic_lt (by norm_num)
  · rw [dyadic_mul]
    exact dyadic_lt (by norm_num)
  · rw [dyadic_pow, dyadic_mul, dyadic_mul]
    exact dyadic_lt (by norm_num)
  · rw [dyadic_pow, dyadic_mul, dyadic_mul]
    exact dyadic_lt (by norm_num)

end ForsytheCG