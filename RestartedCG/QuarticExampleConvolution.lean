module

public import RestartedCG.QuarticExampleConvolutionStatement

@[expose] public section


namespace ForsytheCG

open scoped BigOperators
open Set MeasureTheory

private theorem powerTail (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s < -1) :
    Summable (fun i : ℕ ↦ ((N + i : ℕ) : ℝ) ^ s) ∧
      (∑' i : ℕ, ((N + i : ℕ) : ℝ) ^ s) ≤
        (1 + (-s - 1)⁻¹) * (N : ℝ) ^ (s + 1) := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hNreal
  have hsum₀ := Real.summable_nat_rpow.mpr hs
  have hsum : Summable (fun i : ℕ ↦ ((N + i : ℕ) : ℝ) ^ s) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff N).mpr hsum₀
  refine ⟨hsum, ?_⟩
  have ha : AntitoneOn (fun x : ℝ ↦ x ^ s) (Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hNpos.trans_le hx) hxy (by linarith)
  have hInt := ha.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt hs hNpos) (fun x hx ↦ Real.rpow_nonneg (hNpos.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt hs hNpos] at hInt
  have hInt' : (∑' i : ℕ, ((N + (i + 1) : ℕ) : ℝ) ^ s) ≤
      - (N : ℝ) ^ (s + 1) / (s + 1) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hInt
  calc
    _ = (N : ℝ) ^ s + ∑' i : ℕ, ((N + (i + 1) : ℕ) : ℝ) ^ s := by
      simpa only [Nat.add_zero] using hsum.tsum_eq_zero_add
    _ ≤ (N : ℝ) ^ (s + 1) + - (N : ℝ) ^ (s + 1) / (s + 1) :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)) hInt'
    _ = _ := by rw [show -s - 1 = -(s + 1) by ring, inv_neg]; ring

private theorem weightedRowTerm (n x α : ℝ) (hn : 0 < n) (hx : 1 ≤ x)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Real.sqrt n * ((x + 1) / n) ^ α / x ^ 2 ≤
      (2 * n ^ ((1 / 2 : ℝ) - α)) * x ^ (α - 2) := by
  have hxpos := zero_lt_one.trans_le hx
  have hbound : (x + 1) ^ α ≤ 2 * x ^ α := by
    calc
      _ ≤ (2 * x) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα₀
      _ = (2 : ℝ) ^ α * x ^ α := Real.mul_rpow (by norm_num) hxpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hα₁)
        (Real.rpow_nonneg hxpos.le _)
  have hpos : 0 ≤ n ^ ((1 / 2 : ℝ) - α) := Real.rpow_nonneg hn.le _
  calc
    _ = n ^ ((1 / 2 : ℝ) - α) * ((x + 1) ^ α / x ^ 2) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hn.le, Real.rpow_sub hn]
      ring
    _ ≤ n ^ ((1 / 2 : ℝ) - α) * (2 * x ^ α / x ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbound (sq_nonneg _)) hpos
    _ = _ := by
      rw [Real.rpow_sub hxpos, Real.rpow_two]
      ring

theorem prescribedGreenScalarRows : PrescribedGreenScalarRows := by
  intro N j hN
  let n : ℝ := ((N + j : ℕ) : ℝ)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_add_right N j)
  have hn1 := hNr.trans hnN
  have hn := zero_lt_one.trans_le hn1
  have hNp := zero_lt_one.trans_le hNr
  have hp₅ := powerTail N hN (-5 / 4)
  have hp₅' := hp₅ (by norm_num)
  obtain ⟨hs₅, h₅⟩ := hp₅'
  have h₅' : (∑' i : ℕ, ((N + i : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) ≤
      5 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
    convert h₅ using 2 <;> norm_num
  have hNn : 1 ≤ N + j := hN.trans (Nat.le_add_right N j)
  obtain ⟨hs₇, h₇⟩ := powerTail (N + j) hNn (-7 / 4) (by norm_num)
  have h₇' : (∑' i : ℕ, ((N + j + i : ℕ) : ℝ) ^ (-7 / 4 : ℝ)) ≤
      (7 / 3) * n ^ (-3 / 4 : ℝ) := by
    convert h₇ using 2 <;> norm_num [n]
  have hs (i : ℕ) : prescribedStableRowScalar N j i ≤
      (2 * n ^ (-1 / 4 : ℝ)) * ((N + i : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
    have hi : (1 : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast hN.trans (Nat.le_add_right N i)
    simpa only [prescribedStableRowScalar, n, Nat.cast_add_one,
      show (1 / 2 - 3 / 4 : ℝ) = -1 / 4 by norm_num,
      show (3 / 4 - 2 : ℝ) = -5 / 4 by norm_num] using
      weightedRowTerm n ((N + i : ℕ) : ℝ) (3 / 4) hn hi (by norm_num) (by norm_num)
  have hb (i : ℕ) : prescribedBackwardRowScalar N j i ≤
      (2 * n ^ (1 / 4 : ℝ)) * ((N + j + i : ℕ) : ℝ) ^ (-7 / 4 : ℝ) := by
    have hi : (1 : ℝ) ≤ ((N + j + i : ℕ) : ℝ) := by
      exact_mod_cast hNn.trans (Nat.le_add_right (N + j) i)
    simpa only [prescribedBackwardRowScalar, n, Nat.cast_add_one,
      show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num,
      show (1 / 4 - 2 : ℝ) = -7 / 4 by norm_num] using
      weightedRowTerm n ((N + j + i : ℕ) : ℝ) (1 / 4) hn hi (by norm_num) (by norm_num)
  have hb₀ (i : ℕ) : 0 ≤ prescribedBackwardRowScalar N j i := by
    unfold prescribedBackwardRowScalar
    positivity
  have hbs : Summable (prescribedBackwardRowScalar N j) :=
    (hs₇.mul_left (2 * n ^ (1 / 4 : ℝ))).of_nonneg_of_le hb₀ hb
  have hNrpow (a : ℝ) (ha : a ≤ 0) : n ^ a ≤ (N : ℝ) ^ a :=
    Real.rpow_le_rpow_of_nonpos hNp hnN ha
  have hrpow (x : ℝ) (hx : 0 < x) : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have hstable : (∑ i ∈ Finset.range j, prescribedStableRowScalar N j i) ≤ 10 / Real.sqrt N := by
    calc
      _ ≤ ∑ i ∈ Finset.range j, (2 * n ^ (-1 / 4 : ℝ)) * ((N + i : ℕ) : ℝ) ^ (-5 / 4 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hs i
      _ = (2 * n ^ (-1 / 4 : ℝ)) * ∑ i ∈ Finset.range j, ((N + i : ℕ) : ℝ) ^ (-5 / 4 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * n ^ (-1 / 4 : ℝ)) * (5 * (N : ℝ) ^ (-1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((hs₅.sum_le_tsum _ (fun i _ ↦ Real.rpow_nonneg (by positivity) _)).trans h₅')
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hn.le _))
      _ ≤ (2 * (N : ℝ) ^ (-1 / 4 : ℝ)) * (5 * (N : ℝ) ^ (-1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hNrpow _ (by norm_num)) (by norm_num))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hNp.le _))
      _ = _ := by
        calc
          _ = 10 * ((N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hNp, show (-1 / 4 + -1 / 4 : ℝ) = -1 / 2 by norm_num,
              hrpow _ hNp, div_eq_mul_inv]
  have hback : (∑' i, prescribedBackwardRowScalar N j i) ≤ (14 / 3) / Real.sqrt N := by
    calc
      _ ≤ ∑' i, (2 * n ^ (1 / 4 : ℝ)) * ((N + j + i : ℕ) : ℝ) ^ (-7 / 4 : ℝ) :=
        hbs.tsum_le_tsum hb (hs₇.mul_left _)
      _ = (2 * n ^ (1 / 4 : ℝ)) * ∑' i, ((N + j + i : ℕ) : ℝ) ^ (-7 / 4 : ℝ) := by
        rw [tsum_mul_left]
      _ ≤ (2 * n ^ (1 / 4 : ℝ)) * ((7 / 3) * n ^ (-3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h₇' (mul_nonneg (by norm_num) (Real.rpow_nonneg hn.le _))
      _ = (14 / 3) * n ^ (-1 / 2 : ℝ) := by
        calc
          _ = (14 / 3) * (n ^ (1 / 4 : ℝ) * n ^ (-3 / 4 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hn]; norm_num
      _ ≤ (14 / 3) * (N : ℝ) ^ (-1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hNrpow _ (by norm_num)) (by norm_num)
      _ = _ := by rw [hrpow _ hNp]; ring
  exact ⟨hbs, hstable, hback, (add_le_add hstable hback).trans_eq (by ring)⟩

end ForsytheCG