module

public import RestartedCG.QuarticExampleFloquetProductsStatement
public import RestartedCG.EulerProductEnvelope
public import RestartedCG.QuarticExampleContractions
public import RestartedCG.HarmonicClock

@[expose] public section


open NormedSpace

namespace ForsytheCG

private theorem inverseSquareTelescoping (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∑ j ∈ Finset.Ico m n, ((j : ℝ)⁻¹)^2) ≤ ((m-1 : ℕ) : ℝ)⁻¹ - ((n-1 : ℕ) : ℝ)⁻¹ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hn : 2 ≤ n := hm.trans hmn
    have hn₁ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn₂ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hI : ((n : ℝ)⁻¹)^2 ≤ ((n-1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      have h₃ : 0 < (n : ℝ) - 1 := sub_pos.mpr hn₂
      calc
        _ = 1 / (n : ℝ)^2 := by rw [inv_pow, one_div]
        _ ≤ 1 / (((n : ℝ)-1) * n) :=
          one_div_le_one_div_of_le (mul_pos h₃ hn₁) (by nlinarith [hn₁.le])
        _ = _ := by field_simp [h₃.ne', hn₁.ne']; ring
    rw [Finset.sum_Ico_succ_top hmn, Nat.succ_sub_one]
    linarith only [ih, hI]

private theorem sumReversedInterval (m n : ℕ) (f : ℕ → ℝ) :
    ((((Finset.Ico m n).sort (· ≤ ·)).reverse).map f).sum = ∑ j ∈ Finset.Ico m n, f j := by
  rw [List.map_reverse, List.sum_reverse]
  change ((↑((Finset.Ico m n).sort (· ≤ ·)) : Multiset ℕ).map f).sum = _
  rw [Finset.sort_eq]
  rfl

private theorem prodDyadic (u v : ℤ) :
    supplementDyadic u * supplementDyadic v = supplementDyadic (u+v) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem leDyadic {u v : ℤ} (h : u ≤ v) : supplementDyadic u ≤ supplementDyadic v :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem posDyadic (u : ℤ) : 0 < supplementDyadic u := zpow_pos (by norm_num) _

set_option maxHeartbeats 1000000 in
theorem prescribedFloquetProducts : PrescribedFloquetProducts := by
  intro A _ _ _ _ B Pst Pcu hB hSt hCu m n hN hmn V
  let Bmax := supplementDyadic 18200000
  let K := supplementDyadic 20000000
  have hB₀ : 0 ≤ ‖B‖ := norm_nonneg _
  have hBmax : 0 < Bmax := posDyadic _
  have hK : 0 ≤ K := (posDyadic _).le
  have hNreal : (prescribedStart : ℝ) = supplementDyadic 1200000000 := prescribedCGScales.2.2.2.2.2
  have hN₂ : (2 : ℝ) ≤ prescribedStart := by
    rw [hNreal, ← show supplementDyadic 1 = 2 from zpow_one _]
    exact leDyadic (by norm_num)
  have hm₂ : 2 ≤ m := (by exact_mod_cast hN₂ : 2 ≤ prescribedStart).trans hN
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hIm (j : ℕ) (hj : m ≤ j) : (j : ℝ)⁻¹ ≤ supplementDyadic (-1200000000) := by
    rw [show supplementDyadic (-1200000000) = (prescribedStart : ℝ)⁻¹ by
      rw [hNreal, supplementDyadic, supplementDyadic, zpow_neg]]
    have hle : (prescribedStart : ℝ) ≤ (j : ℝ) := by exact_mod_cast hN.trans hj
    exact (inv_le_inv₀ ((zero_lt_two.trans_le hN₂).trans_le hle) (zero_lt_two.trans_le hN₂)).2 hle
  have hMInv : (((m-1 : ℕ) : ℝ)⁻¹) ≤ 2 * supplementDyadic (-1200000000) := by
    have hhalf : (m : ℝ)/2 ≤ ((m-1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      have h := (show (2 : ℝ) ≤ m by exact_mod_cast hm₂)
      linarith
    calc
      _ ≤ ((m : ℝ)/2)⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le (by positivity : 0 < (m : ℝ)/2) hhalf)
        (by positivity)).2 hhalf
      _ = 2 * (m : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hIm m le_rfl) (by norm_num)
  let S : List ℕ := ((Finset.Ico m n).sort (· ≤ ·)).reverse
  let ts : List ℝ := S.map fun j : ℕ ↦ (j : ℝ)⁻¹
  let u := ts.sum
  let v := (ts.map fun t ↦ (t * ‖B‖)^2).sum
  have hSteps (t : ℝ) (ht : t ∈ ts) : 0 ≤ t ∧ t * ‖B‖ ≤ 1/2 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hi' : i ∈ Finset.Ico m n := (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hi)
    have hI := hIm i (Finset.mem_Ico.mp hi').1
    refine ⟨inv_nonneg.mpr (Nat.cast_nonneg i), ?_⟩
    calc
      _ ≤ supplementDyadic (-1200000000) * Bmax := mul_le_mul hI hB hB₀ (posDyadic _).le
      _ = supplementDyadic (-1181800000) := by dsimp only [Bmax]; rw [prodDyadic]; norm_num
      _ ≤ supplementDyadic (-1) := leDyadic (by norm_num)
      _ = _ := by norm_num [supplementDyadic]
  have hV₀ : v ≤ Bmax^2 * (((m-1 : ℕ) : ℝ)⁻¹) := by
    change (List.map (fun t ↦ (t * ‖B‖)^2) ts).sum ≤ _
    simp only [ts, S, List.map_map, Function.comp_def, mul_pow]
    rw [sumReversedInterval, ← Finset.sum_mul]
    have hs := inverseSquareTelescoping m n hm₂ hmn
    have hTail : (∑ j ∈ Finset.Ico m n, ((j : ℝ)⁻¹)^2) ≤ ((m-1 : ℕ) : ℝ)⁻¹ :=
      hs.trans (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _)))
    have hNorm := pow_le_pow_left₀ hB₀ hB 2
    exact (mul_le_mul hTail hNorm (sq_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_comm _ _)
  have hv₀ : 0 ≤ v := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _
  have hV₁ : 4*v ≤ 1 := by
    have hC : 4 * Bmax^2 * (2 * supplementDyadic (-1200000000)) = supplementDyadic (-1163599997) := by
      dsimp only [Bmax]
      rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic],
        show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, pow_two]
      simp only [prodDyadic]
      norm_num
    calc
      _ ≤ 4 * (Bmax^2 * (((m-1 : ℕ) : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hV₀ (by norm_num)
      _ ≤ 4 * Bmax^2 * (2 * supplementDyadic (-1200000000)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMInv (sq_nonneg _)) (by norm_num)
      _ = _ := hC
      _ ≤ 1 := by rw [← show supplementDyadic 0 = 1 from zpow_zero _]; exact leDyadic (by norm_num)
  have hSmallExp : Real.exp (2*v) ≤ 3 ∧ Real.exp (4*v) ≤ 3 := by
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans he, (Real.exp_le_exp.mpr hV₁).trans he⟩
  have hClock := harmonicClockError m n (by omega) hmn
  have huEq : u = ∑ j ∈ Finset.Ico m n, (j : ℝ)⁻¹ := sumReversedInterval m n (fun j : ℕ ↦ (j : ℝ)⁻¹)
  have hLog₀ : 0 ≤ Real.log ((n : ℝ)/m) := Real.log_nonneg (le_div_iff₀ hm₀ |>.mpr (by simpa using hmn'))
  have hTime₀ : Real.log ((n : ℝ)/m) ≤ u := by rw [huEq]; linarith only [hClock.1]
  have hTime₁ : u ≤ Real.log ((n : ℝ)/m) + (m : ℝ)⁻¹ := by
    rw [huEq]
    linarith only [hClock.2, inv_nonneg.mpr hn₀.le]
  have hu₀ : 0 ≤ u := hLog₀.trans hTime₀
  have hStExp : Real.exp (-(7*u/8)) ≤ ((m : ℝ)/n) ^ (3/4 : ℝ) := by
    rw [Real.rpow_def_of_pos (div_pos hm₀ hn₀)]
    apply Real.exp_le_exp.mpr
    have he : Real.log ((m : ℝ)/n) = -Real.log ((n : ℝ)/m) := by
      rw [Real.log_div hm₀.ne' hn₀.ne', Real.log_div hn₀.ne' hm₀.ne']; ring
    rw [he]
    linarith only [hTime₀, hLog₀]
  have hCuExp : Real.exp (u/8) ≤ 2 * ((n : ℝ)/m) ^ (1/4 : ℝ) := by
    have hmInv : (m : ℝ)⁻¹ ≤ 1 := (hIm m le_rfl).trans (by
      rw [← show supplementDyadic 0 = 1 from zpow_zero _]; exact leDyadic (by norm_num))
    rw [Real.rpow_def_of_pos (div_pos hn₀ hm₀)]
    calc
      _ ≤ Real.exp (1/8 + Real.log ((n : ℝ)/m) * (1/4)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have he := (Real.exp_le_exp.mpr (show (1/8 : ℝ) ≤ 1/2 by norm_num))
        have hSquare : Real.exp (1/2 : ℝ)^2 = Real.exp 1 := by rw [pow_two, ← Real.exp_add]; norm_num
        exact he.trans (by nlinarith only [hSquare, Real.exp_one_lt_d9, sq_nonneg (Real.exp (1/2 : ℝ)-2)])
  have hKcap : 6*K ≤ supplementDyadic 100000000 := by
    calc
      _ ≤ 8*K := mul_le_mul_of_nonneg_right (by norm_num) hK
      _ = supplementDyadic 20000003 := by
        dsimp only [K]
        rw [show (8 : ℝ) = supplementDyadic 3 by norm_num [supplementDyadic], prodDyadic]; norm_num
      _ ≤ _ := leDyadic (by norm_num)
  have hVe : (ts.map fun t ↦ (1 : A) + t • B).prod = V := by
    dsimp only [ts, S, V, prescribedFloquetForward]
    rw [List.map_map]
    rfl
  obtain ⟨W, hW, hW', hEnv⟩ := eulerProductEnvelope A B ts hSteps
  rw [hVe] at hW hW' hEnv
  refine ⟨W, hW, hW', ?_, ?_⟩
  · calc
      _ ≤ Real.exp (2*v) * ‖exp (u • B) * Pst‖ := (hEnv Pst).1
      _ ≤ 3 * (K * Real.exp (-(7*u/8))) :=
        mul_le_mul hSmallExp.1 (hSt u hu₀) (norm_nonneg _) (by norm_num)
      _ ≤ (3*K) * (((m : ℝ)/n) ^ (3/4 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hStExp hK) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by linarith : 3*K ≤ 6*K).trans hKcap)
        (Real.rpow_nonneg (div_pos hm₀ hn₀).le _)
  · calc
      _ ≤ Real.exp (4*v) * ‖exp ((-u) • B) * Pcu‖ := (hEnv Pcu).2
      _ ≤ 3 * (K * Real.exp (u/8)) := mul_le_mul hSmallExp.2 (hCu u hu₀) (norm_nonneg _) (by norm_num)
      _ ≤ (6*K) * (((n : ℝ)/m) ^ (1/4 : ℝ)) := by
        calc
          _ ≤ 3 * (K * (2 * (((n : ℝ)/m) ^ (1/4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCuExp hK) (by norm_num)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKcap (Real.rpow_nonneg (div_pos hn₀ hm₀).le _)

end ForsytheCG
