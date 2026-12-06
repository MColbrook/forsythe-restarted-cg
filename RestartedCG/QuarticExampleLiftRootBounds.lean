module

public import RestartedCG.QuarticExampleLiftRootBoundsStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

open ProofProject

theorem prescribedLiftRootSeparation : PrescribedLiftRootSeparation := by
  intro q hq a ha i
  rcases hq with ⟨hqL, hqU⟩
  rcases ha with ⟨haL, haU⟩
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;>
      norm_num [restartFourPRoot]
  · fin_cases i <;>
      norm_num [restartFourPRoot, restartFourAlphaInterval] at haL haU ⊢ <;>
      first
      | apply lt_of_lt_of_le _ (le_abs_self _); linarith only [haL, haU]
      | apply lt_of_lt_of_le _ (neg_le_abs _); linarith only [haL, haU]
  · have hVariable : 1 < |restartFourPRoot i - q| := by
      fin_cases i <;>
        norm_num [restartFourPRoot, restartFourQInterval] at hqL hqU ⊢ <;>
        first
        | apply lt_of_lt_of_le _ (le_abs_self _); linarith only [hqL, hqU]
        | apply lt_of_lt_of_le _ (neg_le_abs _); linarith only [hqL, hqU]
    have hFixed : 1 < |∏ j : Fin 3, (restartFourPRoot i - restartFourQFixedRoot j)| := by
      fin_cases i <;>
        norm_num [restartFourPRoot, restartFourQFixedRoot, Fin.prod_univ_succ]
    have hmul := mul_lt_mul_of_pos_left hFixed (zero_lt_one.trans hVariable)
    rw [mul_one] at hmul
    simpa only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, eval_prod, abs_mul]
      using hVariable.trans hmul

theorem prescribedLiftRootBounds : PrescribedLiftRootBounds := by
  intro d hd q hq a ha p qvar u h₀ h₁ c e B hB hu hh₀ hh₁ hc
  dsimp only
  intro hLift
  let Δ := restartFourDelta d q
  let S := X - C a
  have he : e = -Δ.eval a * u := by
    have he := congrArg (Polynomial.eval a) hLift
    simp at he
    linarith only [he]
  refine ⟨he, ?_⟩
  intro i
  let r := restartFourPRoot i
  let Qr := (restartFourQ q).eval r
  obtain ⟨hr, hra, hQr⟩ := prescribedLiftRootSeparation q hq a ha i
  have hD : r - a ≠ 0 := by
    intro h
    change 1 / 2 < |r - a| at hra
    norm_num [h] at hra
  have hQ : Qr ≠ 0 := by
    intro h
    change 1 < |Qr| at hQr
    norm_num [h] at hQr
  have hP : restartFourP.eval r = 0 := by
    rw [restartFourP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [r])
  have hEvalP := congrArg (Polynomial.eval r) hLift
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, hP, zero_mul, add_zero] at hEvalP
  have hp : p.eval r =
      (Δ.eval r * (h₀ + h₁ * r) + c + ((Δ.eval r - Δ.eval a) / (r - a)) * u) / Qr := by
    change (r - a) * (Qr * p.eval r) =
      (r - a) * (Δ.eval r * (h₀ + h₁ * r) + c) +
        Δ.eval r * u + e at hEvalP
    rw [he] at hEvalP
    apply (eq_div_iff hQ).2
    apply mul_left_cancel₀ hD
    have hCancel : (r - a) * (((Δ.eval r - Δ.eval a) / (r - a)) * u) =
        (Δ.eval r - Δ.eval a) * u := by
      rw [← mul_assoc, mul_div_cancel₀ _ hD]
    rw [mul_add, hCancel]
    linear_combination hEvalP
  refine ⟨hp, ?_⟩
  have hd' := hd
  obtain ⟨_, _, _, _, _, hAll, _⟩ := hd'
  obtain ⟨_, _, _, _, _, _, _, hCore, _⟩ := hAll q hq
  have hξ (j : Fin 6) : |restartFourCoreRoot d q j| ≤ 5 :=
    abs_le.mpr ⟨by linarith only [(hCore j).2.2.1], (hCore j).2.2.2.le⟩
  have hΔ (x : ℝ) (hx : |x| ≤ 5) : |Δ.eval x| ≤ (2 : ℝ) ^ 20 := by
    change |(restartFourDelta d q).eval x| ≤ _
    rw [restartFourDelta, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    calc
      _ ≤ ∏ _j : Fin 6, (10 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦
        (abs_sub _ _).trans (by linarith only [hξ j, hx]))
      _ ≤ _ := by norm_num
  have hA : |a| ≤ 5 := by
    rcases ha with ⟨hal, hau⟩
    norm_num [restartFourAlphaInterval] at hal hau
    exact abs_le.mpr ⟨by linarith only [hal], by linarith only [hau]⟩
  have hdiff : |(Δ.eval r - Δ.eval a) / (r - a)| ≤ (2 : ℝ) ^ 22 := by
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hD)).2
    exact (abs_sub _ _).trans (by linarith only [hΔ r (hr.trans (by norm_num)), hΔ a hA, hra])
  have hH : |h₀ + h₁ * r| ≤ 5 * B := by
    calc
      _ ≤ |h₀| + |h₁| * |r| := by simpa only [abs_mul] using abs_add_le h₀ (h₁ * r)
      _ ≤ B + B * 4 := add_le_add hh₀ (mul_le_mul hh₁ hr (abs_nonneg _) hB)
      _ = _ := by ring
  change |p.eval r| ≤ _
  rw [hp, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hQ)).2
  have hNumerator :
      |Δ.eval r * (h₀ + h₁ * r) + c + ((Δ.eval r - Δ.eval a) / (r - a)) * u| ≤
        (2 : ℝ) ^ 20 * (5 * B) + B + (2 : ℝ) ^ 22 * B := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · apply (abs_add_le _ _).trans (add_le_add ?_ hc)
      rw [abs_mul]
      exact mul_le_mul (hΔ r (hr.trans (by norm_num))) hH (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hdiff hu (abs_nonneg _) (by positivity)
  exact hNumerator.trans (by nlinarith only [hQr, hB, mul_nonneg hB (sub_nonneg.mpr hQr.le)])

end ForsytheCG

#print axioms ForsytheCG.prescribedLiftRootSeparation
#print axioms ForsytheCG.prescribedLiftRootBounds
