module

public import RestartedCG.QuarticExampleReverseLiftBoundsStatement
public import RestartedCG.QuarticExampleReverseLift
public import RestartedCG.QuarticExampleLiftRootBounds
public import RestartedCG.QuarticExampleLiftCoefficientBounds

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

open ProofProject

theorem prescribedReverseLiftBounds : PrescribedReverseLiftBounds := by
  classical
  intro d hd q hq a ha p qvar u h₀ h₁ c e M hM hp
  dsimp only
  intro hLift
  let Δ := restartFourDelta d q
  let H := restartFourH d q
  let m := restartFourRemovedRoot d q
  let C₀ := restartFourC
  let R := prescribedReverseLiftCubic H a (Δ.eval a) u h₀ h₁ c
  have hC : (1 : ℝ) / 4 ≤ C₀ := by norm_num [C₀, restartFourC]
  have hC₁ : C₀ ≤ 1 := by norm_num [C₀, restartFourC]
  have hCpos : 0 < C₀ := by linarith only [hC]
  have hα : |a| ≤ 1 := by
    obtain ⟨hl, hr⟩ := ha
    norm_num [restartFourAlphaInterval] at hl hr
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩
  have hq₅ : |q| ≤ 5 := by
    obtain ⟨hl, hr⟩ := hq
    norm_num [restartFourQInterval] at hl hr
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩
  obtain ⟨hValues, hAtA, hDeg, hCeq, h₂, h₁eq⟩ :=
    prescribedReverseLiftCubic_identity d hd q hq a p qvar u h₀ h₁ c e hLift
  have hd' := hd
  obtain ⟨_, _, _, _, _, hAll, _⟩ := hd'
  have hMono := (hAll q hq).1.1
  obtain ⟨_, _, _, _, _, _, _, hCore, _⟩ := hAll q hq
  have hm (k : Fin 2) : |m k| ≤ 5 := by
    have hlo : restartFourCoreIndex 0 ≤ restartFourRemovedIndex k := by fin_cases k <;> decide
    have hhi : restartFourRemovedIndex k ≤ restartFourCoreIndex 5 := by fin_cases k <;> decide
    have hl := hMono.monotone hlo
    have hr := hMono.monotone hhi
    change restartFourCoreRoot d q 0 ≤ m k at hl
    change m k ≤ restartFourCoreRoot d q 5 at hr
    exact abs_le.mpr ⟨by linarith only [hl, (hCore 0).2.2.1], hr.trans (hCore 5).2.2.2.le⟩
  have hH (r : ℝ) (hr : |r| ≤ 4) : |H.eval r| ≤ 100 := by
    change |(restartFourH d q).eval r| ≤ _
    rw [restartFourH, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      (fun k _ ↦ (abs_sub _ _).trans (by linarith only [hr, hm k] : _ ≤ (10 : ℝ)))).trans
      (by norm_num)
  have hqFixed (j : Fin 3) : |restartFourQFixedRoot j| ≤ 5 := by
    fin_cases j <;> norm_num [restartFourQFixedRoot]
  have hQUpper (r : ℝ) (hr : |r| ≤ 4) : |(restartFourQ q).eval r| ≤ (2 : ℝ) ^ 14 := by
    rw [restartFourQ, eval_mul, eval_prod, abs_mul, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    have h₁ : |r - q| ≤ 10 := (abs_sub _ _).trans (by linarith only [hr, hq₅])
    have h₂ : (∏ j : Fin 3, |r - restartFourQFixedRoot j|) ≤ 10 ^ 3 :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun j _ ↦ (abs_sub _ _).trans (by linarith only [hr, hqFixed j] : _ ≤ (10 : ℝ)))).trans
        (by norm_num)
    exact (mul_le_mul h₁ h₂ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hSample (i : Fin 4) : |R.eval (restartFourPRoot i)| ≤ (2 : ℝ) ^ 23 * M := by
    let r := restartFourPRoot i
    have hr := (prescribedLiftRootSeparation q hq a ha i).1
    have hL : |r - a| ≤ 5 := (abs_sub _ _).trans (by linarith only [hr, hα])
    change |R.eval r| ≤ _
    rw [hValues i, abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ 5 * 100 * (2 : ℝ) ^ 14 * M :=
        mul_le_mul (mul_le_mul (mul_le_mul hL (hH r hr) (abs_nonneg _) (by norm_num))
          (hQUpper r hr) (abs_nonneg _) (by norm_num)) (hp i) (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [hM]
  have hCoeff (j : Fin 4) : |R.coeff (j : ℕ)| ≤ (2 : ℝ) ^ 27 * M := by
    have h := prescribedLiftCoefficientBoundsTight R ((2 : ℝ) ^ 23 * M) hDeg (by positivity) hSample j
    convert h using 1
    ring
  have hAtNorm : |R.eval a| ≤ (2 : ℝ) ^ 29 * M := by
    have hExp := congrArg (Polynomial.eval a)
      (R.as_sum_range_C_mul_X_pow' (n := 4) (Nat.lt_succ_of_le hDeg))
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at hExp
    rw [hExp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : ℕ ↦ (2 : ℝ) ^ 27 * M) (fun k hk ↦ ?_)).trans ?_
    · have hki : k < 4 := Finset.mem_range.mp hk
      rw [abs_mul, abs_pow]
      have hkPower : |a| ^ k ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hα k
      simpa only [mul_one] using
        mul_le_mul (hCoeff ⟨k, hki⟩) hkPower (by positivity) (by positivity)
    · rw [Finset.sum_const, Finset.card_range]
      norm_num
      ring_nf
      rfl
  have hPLower : (1 : ℝ) / 16 ≤ |restartFourP.eval a| := by
    rw [restartFourP, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    have hLower (i : Fin 4) : (1 : ℝ) / 2 ≤ |a - restartFourPRoot i| := by
      rw [abs_sub_comm]
      exact (prescribedLiftRootSeparation q hq a ha i).2.1.le
    exact (by norm_num : (1 : ℝ) / 16 ≤ ∏ _i : Fin 4, (1 : ℝ) / 2).trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hLower i))
  have hQLower : (1 : ℝ) / 256 ≤ |(restartFourQ q).eval a| := by
    obtain ⟨hL, hU⟩ := ha
    have hqU := hq.2
    have hA : (1 : ℝ) / 4 ≤ |a - q| :=
      (show (1 : ℝ) / 4 ≤ a - q by
        norm_num [restartFourAlphaInterval, restartFourQInterval] at hL hqU
        linarith only [hL, hqU]).trans (le_abs_self _)
    have hFixed (i : Fin 3) : (1 : ℝ) / 4 ≤ |a - restartFourQFixedRoot i| := by
      fin_cases i <;>
        norm_num [restartFourQFixedRoot, restartFourAlphaInterval] at hL hU ⊢ <;>
        first
        | apply le_trans _ (le_abs_self _); linarith only [hL, hU]
        | apply le_trans _ (neg_le_abs _); linarith only [hL, hU]
    rw [restartFourQ, eval_mul, eval_prod, abs_mul, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    have hprod : (1 : ℝ) / 64 ≤ ∏ j : Fin 3, |a - restartFourQFixedRoot j| :=
      (by norm_num : (1 : ℝ) / 64 ≤ ∏ _i : Fin 3, (1 : ℝ) / 4).trans
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hFixed i))
    calc
      (1 : ℝ) / 256 = (1 / 4) * (1 / 64) := by norm_num
      _ ≤ _ := mul_le_mul hA hprod (by positivity) (abs_nonneg _)
  have hu : |u| ≤ (2 : ℝ) ^ 41 * M := by
    have h := hAtNorm
    rw [hAtA, abs_mul, abs_neg, abs_mul] at h
    have hlow : (1 : ℝ) / 4096 ≤ |restartFourP.eval a| * |(restartFourQ q).eval a| := by
      calc
        (1 : ℝ) / 4096 = (1 / 16) * (1 / 256) := by norm_num
        _ ≤ _ := mul_le_mul hPLower hQLower (by positivity) (abs_nonneg _)
    have h' := (mul_le_mul_of_nonneg_right hlow (abs_nonneg u)).trans h
    linarith only [h']
  have hc : |c| ≤ (2 : ℝ) ^ 27 * M := by
    rw [← hCeq]
    exact hCoeff 3
  have hmSum : |m 0 + m 1| ≤ 10 :=
    (abs_add_le _ _).trans (by linarith only [hm 0, hm 1])
  have hΔ : |Δ.eval a| ≤ (2 : ℝ) ^ 20 := by
    have hξ (i : Fin 6) : |restartFourCoreRoot d q i| ≤ 5 :=
      abs_le.mpr ⟨by linarith only [(hCore i).2.2.1], (hCore i).2.2.2.le⟩
    change |(restartFourDelta d q).eval a| ≤ _
    rw [restartFourDelta, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦
      (abs_sub _ _).trans (by linarith only [hα, hξ i] : _ ≤ (10 : ℝ)))).trans (by norm_num)
  have h₁Bound : |h₁| ≤ (2 : ℝ) ^ 64 * M := by
    have hEq : C₀ * h₁ = c * (-(m 0 + m 1) - a) - Δ.eval a * u - R.coeff 2 := by
      linear_combination h₂
    have hTerm : |-(m 0 + m 1) - a| ≤ 11 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      linarith only [hmSum, hα]
    have hRight : |C₀ * h₁| ≤ (2 : ℝ) ^ 62 * M := by
      rw [hEq]
      calc
        _ ≤ |c| * |-(m 0 + m 1) - a| + |Δ.eval a| * |u| + |R.coeff 2| := by
          have hInner := abs_sub (c * (-(m 0 + m 1) - a)) (Δ.eval a * u)
          have hOuter := abs_sub (c * (-(m 0 + m 1) - a) - Δ.eval a * u) (R.coeff 2)
          simpa only [abs_mul] using hOuter.trans (add_le_add_left hInner |R.coeff 2|)
        _ ≤ (2 : ℝ) ^ 27 * M * 11 + (2 : ℝ) ^ 20 * (2 ^ 41 * M) + (2 : ℝ) ^ 27 * M :=
          add_le_add (add_le_add (mul_le_mul hc hTerm (abs_nonneg _) (by positivity))
            (mul_le_mul hΔ hu (abs_nonneg _) (by positivity))) (hCoeff 2)
        _ ≤ _ := by nlinarith only [hM]
    rw [abs_mul, abs_of_pos hCpos] at hRight
    linarith only [(mul_le_mul_of_nonneg_right hC (abs_nonneg h₁)).trans hRight]
  have h₀Bound : |h₀| ≤ (2 : ℝ) ^ 70 * M := by
    have hEq : C₀ * h₀ =
        c * (m 0 * m 1 + a * (m 0 + m 1)) +
        (C₀ * a * h₁ + Δ.eval a * (m 0 + m 1) * u) - R.coeff 1 := by
      linear_combination h₁eq
    have hTerm : |m 0 * m 1 + a * (m 0 + m 1)| ≤ 35 := by
      rw [← show (25 + 10 : ℝ) = 35 by norm_num]
      apply (abs_add_le _ _).trans
      simp only [abs_mul]
      exact add_le_add
        (by
          have h := mul_le_mul (hm 0) (hm 1) (abs_nonneg (m 1)) (by norm_num)
          norm_num at h ⊢
          exact h)
        (by simpa only [one_mul] using mul_le_mul hα hmSum (abs_nonneg _) zero_le_one)
    have hRight : |C₀ * h₀| ≤ (2 : ℝ) ^ 68 * M := by
      rw [hEq]
      calc
        _ ≤ |c| * |m 0 * m 1 + a * (m 0 + m 1)| +
            (C₀ * |a| * |h₁| + |Δ.eval a| * |m 0 + m 1| * |u|) + |R.coeff 1| := by
          let A := c * (m 0 * m 1 + a * (m 0 + m 1))
          let B := C₀ * a * h₁
          let D := Δ.eval a * (m 0 + m 1) * u
          have hInner : |A + (B + D)| ≤ |A| + (|B| + |D|) :=
            (abs_add_le A (B + D)).trans (add_le_add_right (abs_add_le B D) |A|)
          have hOuter := (abs_sub (A + (B + D)) (R.coeff 1)).trans
            (add_le_add_left hInner |R.coeff 1|)
          simpa only [A, B, D, abs_mul, abs_of_pos hCpos] using hOuter
        _ ≤ (2 : ℝ) ^ 27 * M * 35 +
            (1 * 1 * ((2 : ℝ) ^ 64 * M) + (2 : ℝ) ^ 20 * 10 * (2 ^ 41 * M)) + (2 : ℝ) ^ 27 * M :=
          add_le_add (add_le_add (mul_le_mul hc hTerm (abs_nonneg _) (by positivity))
            (add_le_add
              (mul_le_mul (mul_le_mul hC₁ hα (abs_nonneg _) zero_le_one) h₁Bound (abs_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul hΔ hmSum (abs_nonneg _) (by positivity)) hu
                (abs_nonneg _) (by positivity)))) (hCoeff 1)
        _ ≤ _ := by nlinarith only [hM]
    rw [abs_mul, abs_of_pos hCpos] at hRight
    linarith only [(mul_le_mul_of_nonneg_right hC (abs_nonneg h₀)).trans hRight]
  refine ⟨hu.trans ?_, hc.trans ?_, h₀Bound, h₁Bound.trans ?_⟩ <;> nlinarith only [hM]

end ForsytheCG

#print axioms ForsytheCG.prescribedReverseLiftBounds
