module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import RestartedCG.QuarticExampleRawFactorsStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open Polynomial ProofProject

private theorem actualQuarticUpper (q : ℝ) (hq : q ∈ restartFourQInterval) (x : ℝ)
    (hx : x ∈ Set.Icc (-5 : ℝ) 5) :
    |restartFourP.eval x| < supplementDyadic 14 ∧
      |(restartFourQ q).eval x| < supplementDyadic 14 := by
  have hp (i : Fin 4) : |x - restartFourPRoot i| ≤ 10 := by
    rw [abs_le]
    obtain ⟨hxl, hxu⟩ := hx
    fin_cases i <;> norm_num [restartFourPRoot] <;> constructor <;> linarith only [hxl, hxu]
  have hqf (i : Fin 3) : |x - restartFourQFixedRoot i| ≤ 10 := by
    rw [abs_le]
    obtain ⟨hxl, hxu⟩ := hx
    fin_cases i <;> norm_num [restartFourQFixedRoot] <;> constructor <;> linarith only [hxl, hxu]
  have hqv : |x - q| ≤ 10 := by
    rw [abs_le]
    obtain ⟨hxl, hxu⟩ := hx
    obtain ⟨hql, hqu⟩ := hq
    constructor <;> linarith only [hxl, hxu, hql, hqu]
  constructor
  · simp only [restartFourP, eval_prod, eval_sub, eval_X, eval_C, Finset.abs_prod]
    have hh := Finset.prod_le_prod₀ (f := fun i : Fin 4 ↦ |x - restartFourPRoot i|)
      (g := fun _ ↦ (10 : ℝ)) (s := Finset.univ)
      (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hp i)
    exact hh.trans_lt (by norm_num [supplementDyadic])
  · simp only [restartFourQ, eval_mul, eval_prod, eval_sub, eval_X, eval_C, abs_mul, Finset.abs_prod]
    have hh := Finset.prod_le_prod₀ (f := fun i : Fin 3 ↦ |x - restartFourQFixedRoot i|)
      (g := fun _ ↦ (10 : ℝ)) (s := Finset.univ)
      (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hqf i)
    exact (mul_le_mul hqv hh (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)).trans_lt
      (by norm_num [supplementDyadic])

theorem prescribedFixedPhaseFactors : PrescribedFixedPhaseFactors := by
  intro q hq x hx hlevel
  have hqroot : (-5 : ℝ) < q := by
    obtain ⟨hql, _⟩ := hq
    linarith only [hql]
  have hp₀ : restartFourP.eval (-5) ≠ 0 := by
    simp only [restartFourP, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_ne_zero_iff]
    intro i _
    fin_cases i <;> norm_num [restartFourPRoot]
  have hq₀ : (restartFourQ q).eval (-5) ≠ 0 := by
    simp only [restartFourQ, eval_mul, eval_prod, eval_sub, eval_X, eval_C, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff]
    refine ⟨sub_ne_zero.mpr hqroot.ne, ?_⟩
    intro i _
    fin_cases i <;> norm_num [restartFourQFixedRoot]
  have hup := actualQuarticUpper q hq x hx
  have hup₀ := actualQuarticUpper q hq (-5) (by constructor <;> norm_num)
  have hC : (1 / 4 : ℝ) < restartFourC := by norm_num [restartFourC]
  have hc : 0 < restartFourC := (by norm_num : (0 : ℝ) < 1 / 4).trans hC
  have hprod : |restartFourP.eval x| * |(restartFourQ q).eval x| = restartFourC := by
    rw [← abs_mul]
    rcases hlevel with hm | hp
    · simp only [restartFourFminus, eval_sub, eval_mul, eval_C, sub_eq_zero] at hm
      rw [hm, abs_of_pos hc]
    · simp only [restartFourFplus, eval_add, eval_mul, eval_C] at hp
      have heq : restartFourP.eval x * (restartFourQ q).eval x = -restartFourC := by
        linarith only [hp]
      rw [heq, abs_neg, abs_of_pos hc]
  have hl (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : b < supplementDyadic 14)
      (h : a * b = restartFourC) : supplementDyadic (-16) < a := by
    by_contra! hsmall
    have hle := mul_le_mul hsmall hbound.le hb
      (show 0 ≤ supplementDyadic (-16) from (zpow_pos (by norm_num) _).le)
    rw [h] at hle
    norm_num [supplementDyadic] at hle
    linarith only [hC, hle]
  have hp := hl _ _ (abs_nonneg _) (abs_nonneg _) hup.2 hprod
  have hq' := hl _ _ (abs_nonneg _) (abs_nonneg _) hup.1 (by rw [mul_comm, hprod])
  have hnorm (a b : ℝ) (hb : b ≠ 0) (ha : supplementDyadic (-16) < |a|)
      (hbound : |b| < supplementDyadic 14) : supplementDyadic (-30) < |a / b| := by
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr hb)]
    have hh := mul_le_mul_of_nonneg_left hbound.le
      (show 0 ≤ supplementDyadic (-30) from (zpow_pos (by norm_num) _).le)
    apply hh.trans_lt
    norm_num [supplementDyadic] at ha ⊢
    exact ha
  exact ⟨hp₀, hq₀, hp, hq', hnorm _ _ hp₀ hp hup₀.1, hnorm _ _ hq₀ hq' hup₀.2⟩

private theorem actualPhaseSumLower (w p : Fin 6 → ℝ)
    (hw : ∀ i, supplementDyadic (-20) < w i)
    (hp : ∀ i, supplementDyadic (-30) < |p i|) :
    supplementDyadic (-79) < ∑ i, w i * (p i) ^ 2 := by
  have h₁ : 0 < supplementDyadic (-20) := zpow_pos (by norm_num) _
  have h₂ : 0 < supplementDyadic (-30) := zpow_pos (by norm_num) _
  have hterm (i : Fin 6) : supplementDyadic (-80) < w i * (p i) ^ 2 := by
    have hpow := pow_lt_pow_left₀ (hp i) h₂.le (by norm_num : (2 : ℕ) ≠ 0)
    rw [sq_abs] at hpow
    have hmul := mul_lt_mul'' (hw i) hpow h₁.le (sq_nonneg _)
    norm_num [supplementDyadic] at hmul ⊢
    exact hmul
  have hs := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    (f := fun _ : Fin 6 ↦ supplementDyadic (-80)) (g := fun i ↦ w i * (p i) ^ 2)
    Finset.univ_nonempty (fun i _ ↦ hterm i)
  apply LT.lt.trans _ hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [supplementDyadic]

theorem prescribedFixedPhaseNormalization : PrescribedFixedPhaseNormalization := by
  intro q hq ξ w hξ hw
  constructor
  · apply actualPhaseSumLower w _ hw
    intro i
    exact (prescribedFixedPhaseFactors q hq (ξ i) (hξ i).1 (Or.inl (hξ i).2)).2.2.2.2.1
  · apply actualPhaseSumLower w _ hw
    intro i
    exact (prescribedFixedPhaseFactors q hq (ξ i) (hξ i).1 (Or.inl (hξ i).2)).2.2.2.2.2

end ForsytheCG