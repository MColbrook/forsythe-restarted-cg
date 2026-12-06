module

public import RestartedCG.FloquetDisksStatement

@[expose] public section


open Metric Set

namespace ForsytheCG

theorem prescribedFloquetDisks : PrescribedFloquetDisks := by
  intro T hT hT₂ c r
  have hT₀ : 0 < T := by linarith
  have hexpT : 5/2 < Real.exp T := (by linarith : (5/2 : ℝ) < T + 1).trans_le (Real.add_one_le_exp T)
  have hSmall : Real.exp (-T) < 2/5 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos T)).2
    linarith only [hexpT]
  have hBig : 1/9 < Real.exp (-T) := by
    have hTwo : Real.exp 2 < 9 := by
      have hOne : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [pow_two, ← Real.exp_add]; norm_num
      rw [he]
      have hSq : Real.exp 1 * Real.exp 1 < 3 * (3 : ℝ) :=
        mul_lt_mul hOne hOne.le (Real.exp_pos 1) (by norm_num)
      convert hSq using 1 <;> ring
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos T)]
    simpa only [one_mul] using (Real.exp_lt_exp.2 hT₂).trans hTwo
  have hGap01 : 1/2 < c 1-c 0 := by change 1/2 < 1 - Real.exp (-T); linarith
  have hGap12 : 1/2 < c 2-c 1 := by change 1/2 < Real.exp T - 1; linarith
  have hGap23 : 1/2 < c 3-c 2 := by
    change 1/2 < Real.exp (2*T) - Real.exp T
    rw [two_mul, Real.exp_add]
    have hp : 0 < Real.exp T - 2 := by linarith
    nlinarith only [hexpT, sq_nonneg (Real.exp T - 2)]
  have hc (i : Fin 4) : 0 < c i := by
    fin_cases i <;> first | exact Real.exp_pos _ | exact zero_lt_one
  have hr (i : Fin 4) : r i ≤ 1/16 := by
    fin_cases i <;> first | exact (show (1/64 : ℝ) ≤ 1/16 by norm_num) | exact le_rfl
  have hGap02 : 1/2 < c 2-c 0 := by linarith only [hGap01,hGap12]
  have hGap03 : 1/2 < c 3-c 0 := by linarith only [hGap01,hGap12,hGap23]
  have hGap13 : 1/2 < c 3-c 1 := by linarith only [hGap12,hGap23]
  have hN01 : 1/2 < -(c 0-c 1) := by linarith only [hGap01]
  have hN02 : 1/2 < -(c 0-c 2) := by linarith only [hGap02]
  have hN03 : 1/2 < -(c 0-c 3) := by linarith only [hGap03]
  have hN12 : 1/2 < -(c 1-c 2) := by linarith only [hGap12]
  have hN13 : 1/2 < -(c 1-c 3) := by linarith only [hGap13]
  have hN23 : 1/2 < -(c 2-c 3) := by linarith only [hGap23]
  have hCdist (i j : Fin 4) (hij : i ≠ j) : 1/2 < |c i - c j| := by
    fin_cases i <;> fin_cases j <;> first | contradiction |
      apply (lt_abs).mpr <;> first
      | exact Or.inr hN01 | exact Or.inr hN02 | exact Or.inr hN03
      | exact Or.inr hN12 | exact Or.inr hN13 | exact Or.inr hN23
      | exact Or.inl hGap01 | exact Or.inl hGap02 | exact Or.inl hGap03
      | exact Or.inl hGap12 | exact Or.inl hGap13 | exact Or.inl hGap23
  have hInside (i : Fin 4) (z : ℂ) (hz : z ∈ closedBall (c i : ℂ) (r i)) :
      ‖z-(c i : ℂ)‖ ≤ r i := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hReal (i : Fin 4) (z : ℂ) (hz : z ∈ closedBall (c i : ℂ) (r i)) : c i - r i ≤ z.re := by
    have hh := (Complex.abs_re_le_norm (z-(c i : ℂ))).trans (hInside i z hz)
    rw [Complex.sub_re, Complex.ofReal_re] at hh
    linarith [(abs_le.mp hh).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hDist := norm_sub_le_norm_sub_add_norm_sub (c i : ℂ) z (c j : ℂ)
    rw [norm_sub_rev (c i : ℂ) z, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hDist
    exact (hCdist i j hij).not_ge (hDist.trans (by linarith [hInside i z hz, hInside j z hz', hr i, hr j]))
  · intro i z hz
    apply (show 0 < c i-r i from ?_).trans_le (hReal i z hz)
    fin_cases i
    · change 0 < Real.exp (-T) - 1/64; linarith
    · change 0 < (1 : ℝ)-1/16; norm_num
    · change 0 < Real.exp T - 1/16; linarith
    · change 0 < Real.exp (2*T) - 1/16
      have h := Real.add_one_le_exp (2*T)
      linarith
  · intro z hz
    have hN := norm_le_norm_sub_add z (c 0 : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (hc 0).le] at hN
    have hzB : ‖z‖ ≤ Real.exp (-T) + 1/64 := by
      have h := hInside 0 z hz
      change ‖z - (Real.exp (-T) : ℂ)‖ ≤ 1/64 at h
      change ‖z‖ ≤ ‖z - (Real.exp (-T) : ℂ)‖ + Real.exp (-T) at hN
      linarith
    apply hzB.trans_lt
    have hEq : Real.exp (-(7*T/8)) = Real.exp (-T) * Real.exp (T/8) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hEq]
    have ht₃ : 3/16 < T/8 := by linarith
    have hIncr := (by linarith : (3/16 : ℝ) + 1 < T/8 + 1).trans_le (Real.add_one_le_exp (T/8))
    have hProd := mul_lt_mul_of_pos_left hIncr (Real.exp_pos (-T))
    linarith only [hProd, hBig]
  · intro i hi z hz
    have h15 : 15/16 ≤ c i - r i := by
      fin_cases i
      · exact (hi rfl).elim
      · change (15/16 : ℝ) ≤ 1-1/16; norm_num
      · change (15/16 : ℝ) ≤ Real.exp T-1/16; linarith
      · change (15/16 : ℝ) ≤ Real.exp (2*T)-1/16
        linarith [Real.add_one_le_exp (2*T)]
    have hBnd : (15/16 : ℝ) ≤ ‖z‖ := h15.trans ((hReal i z hz).trans (Complex.re_le_norm z))
    apply lt_of_lt_of_le _ hBnd
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos (T/8))).2
    linarith only [hT, Real.add_one_le_exp (T/8)]

end ForsytheCG
