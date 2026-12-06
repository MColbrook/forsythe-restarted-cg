module

public import Krylov.MixedJetMatch

import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic

private theorem inv_input_nonzero (ins : Nat → ℝ)
    (hin : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) (i j : Nat)
    (hi : i < rowsCount) (hw : (certRow i).op = .inv j) : scalarValue ins j ≠ 0 := by
  have hh := (bothTrue (eachRowValid i hi)).1
  rw [hw] at hh
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  obtain ⟨_,hj,hh⟩ := hh
  have en := wholeEncloses ins hin j (hj.trans hi)
  intro hz
  rw [Holds,hz,zero_mul] at en
  rcases hh with pos | neg
  · have h := pos.1.1.1.1
    exact (lt_irrefl (0:ℝ)) ((by exact_mod_cast h : (0:ℝ)<(certRow j).whole.lo).trans_le en.1)
  · have h := neg.1.1.1.1
    exact (lt_irrefl (0:ℝ)) (en.2.trans_lt (by exact_mod_cast h : ((certRow j).whole.hi:ℝ)<0))

/-- A matched expression has no vanishing denominator anywhere in the certified square. -/
theorem match_regular (ins : Nat → ℝ) (hin : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (e : Expr) (i : Nat) (hi : i < rowsCount) (hm : checkFormula certRow e i = true) :
    e.regular ins := by
  induction e generalizing i with
  | input | const => trivial
  | neg x ih =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    exact ih _ (hm.1.trans hi) hm.2
  | inv x ih =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    refine ⟨ih _ (hm.1.trans hi) hm.2,?_⟩
    rw [matches_sound ins _ _ hm.2]
    exact inv_input_nonzero ins hin _ _ hi hw
  | add x y ix iy =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    obtain ⟨⟨hj,hk⟩,hyp⟩ := hm
    rcases hyp with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨ix _ (hj.trans hi) hx,iy _ (hk.trans hi) hy⟩
    · exact ⟨ix _ (hk.trans hi) hx,iy _ (hj.trans hi) hy⟩
  | mul x y ix iy =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    obtain ⟨⟨hj,hk⟩,hyp⟩ := hm
    rcases hyp with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨ix _ (hj.trans hi) hx,iy _ (hk.trans hi) hy⟩
    · exact ⟨ix _ (hk.trans hi) hx,iy _ (hj.trans hi) hy⟩

private lemma abs_enclosed {b : Band} {x : ℝ} (h : Holds b x) : |x| * (scale:ℝ) ≤ (magnitude b:ℝ) := by
  have ds : 0 < (scale:ℝ) := by norm_num [scale]
  have low : -b.lo ≤ magnitude b := by
    unfold magnitude
    apply le_trans _ (le_max_left _ _)
    unfold magnitude.absInt
    split <;> omega
  have upp : b.hi ≤ magnitude b := by
    unfold magnitude
    apply le_trans _ (le_max_right _ _)
    unfold magnitude.absInt
    split <;> omega
  rw [← abs_of_pos ds,← abs_mul]
  apply abs_le.mpr
  exact ⟨(by exact_mod_cast (neg_le_of_neg_le low) : -(magnitude b:ℝ) ≤ b.lo).trans h.1,
    h.2.trans (by exact_mod_cast upp)⟩

theorem centerDrift_bound (ins : Nat → ℝ) (hin : ∀ j < centerInputs.size, Holds centerInputs[j]! (ins j))
    (i : Fin 2) : |(centerDrift i.val).eval ins| < 1/10^26 := by
  let k := driftNodes[i.val]!
  have hv : ∀ i : Fin 2, driftNodes[i.val]! < rowsCount ∧ magnitude (certRow driftNodes[i.val]!).center * 10^26 < scale := by
    decide +kernel
  have en := abs_enclosed (centerEncloses ins hin k (hv i).1)
  rw [matches_sound ins _ _ (driftMatches i)]
  have step : (magnitude (certRow k).center:ℝ)*10^26 < (scale:ℝ) := by exact_mod_cast (hv i).2
  have ds : 0 < (scale:ℝ) := by norm_num [scale]
  apply (lt_div_iff₀ (by norm_num : 0<(10:ℝ)^26)).2
  apply lt_of_mul_lt_mul_right _ ds.le
  have h := (mul_le_mul_of_nonneg_right en (by positivity : 0 ≤ (10:ℝ)^26)).trans_lt step
  simpa only [mul_right_comm,one_mul,k] using h

theorem rowDefect_bound (ins : Nat → ℝ) (hin : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i : Fin 2) : |(rowDefect i.val 0).eval ins| + |(rowDefect i.val 1).eval ins| < 1/10^4 := by
  let k := defectNodes[i.val]!
  have hv : ∀ i : Fin 2, let k := defectNodes[i.val]!
      k.1 < rowsCount ∧ k.2 < rowsCount ∧
        (magnitude (certRow k.1).whole + magnitude (certRow k.2).whole)*10^4 < scale := by
    decide +kernel
  have h₁ := abs_enclosed (wholeEncloses ins hin k.1 (hv i).1)
  have h₂ := abs_enclosed (wholeEncloses ins hin k.2 (hv i).2.1)
  rw [matches_sound ins _ _ (defectsMatch i).1,matches_sound ins _ _ (defectsMatch i).2]
  have step : ((magnitude (certRow k.1).whole:ℝ)+magnitude (certRow k.2).whole)*10^4 < (scale:ℝ) := by
    exact_mod_cast (hv i).2.2
  have ds : 0 < (scale:ℝ) := by norm_num [scale]
  apply (lt_div_iff₀ (by norm_num : 0<(10:ℝ)^4)).2
  apply lt_of_mul_lt_mul_right _ ds.le
  have h := (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (by positivity : 0 ≤ (10:ℝ)^4)).trans_lt step
  simpa only [← add_mul,mul_right_comm,one_mul,k] using h

theorem branchSlope_bound (ins : Nat → ℝ) (hin : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) :
    -5 < branchSlope.eval ins ∧ branchSlope.eval ins < -3 := by
  rw [matches_sound ins _ _ derivativeMatch]
  simpa using realRange ins hin 1996 (by decide) (-5) (-3) 1 1 (by decide +kernel)

#print axioms match_regular
#print axioms centerDrift_bound
#print axioms rowDefect_bound
#print axioms branchSlope_bound

end KrylovAnalysis.Mixed
