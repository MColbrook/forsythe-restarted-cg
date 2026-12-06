module

public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicEnergy

@[expose] public section


/-!
# Increment bounds for the adapted quotient

The adapted coefficient is `kappa = -f₂ / ell`. Its increment estimate is
purely scalar once `ell` stays uniformly positive: separate Lipschitz bounds
for `f₂` and `ell` give the required bound for `kappa`. Isolating this
calculation keeps the two exceptional faces and the later analytic chart
argument from duplicating quotient algebra.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Pointwise quotient-increment estimate. -/
theorem abs_neg_div_sub_neg_div_le_of_increment_bounds
    {f fNext ell ellNext B Cf Cell S ell0 : ℝ}
    (hell0 : 0 < ell0)
    (hell : ell0 ≤ ell) (hellNext : ell0 ≤ ellNext)
    (hB : 0 ≤ B) (hf : |f| ≤ B)
    (hCf : 0 ≤ Cf) (hfIncrement : |fNext - f| ≤ Cf * S)
    (hCell : 0 ≤ Cell)
    (hellIncrement : |ellNext - ell| ≤ Cell * S)
    (hS : 0 ≤ S) :
    |(-fNext / ellNext) - (-f / ell)| ≤
      (Cf / ell0 + B * Cell / ell0 ^ 2) * S := by
  have hellPos : 0 < ell := hell0.trans_le hell
  have hellNextPos : 0 < ellNext := hell0.trans_le hellNext
  have hCfS : 0 ≤ Cf * S := mul_nonneg hCf hS
  have hCellS : 0 ≤ Cell * S := mul_nonneg hCell hS
  have hden : ell0 ^ 2 ≤ ell * ellNext := by
    rw [pow_two]
    exact mul_le_mul hell hellNext hell0.le hellPos.le
  have hdenPos : 0 < ell * ellNext := mul_pos hellPos hellNextPos
  have htermOne : |f - fNext| / ellNext ≤ Cf * S / ell0 := by
    calc
      |f - fNext| / ellNext = |fNext - f| / ellNext := by
        rw [abs_sub_comm]
      _ ≤ (Cf * S) / ellNext :=
        div_le_div_of_nonneg_right hfIncrement hellNextPos.le
      _ ≤ (Cf * S) / ell0 :=
        div_le_div_of_nonneg_left hCfS hell0 hellNext
  have hnum : |f| * |ellNext - ell| ≤ B * (Cell * S) :=
    mul_le_mul hf hellIncrement (abs_nonneg _) hB
  have hnumNonnegative : 0 ≤ B * (Cell * S) :=
    mul_nonneg hB hCellS
  have htermTwo :
      |f| * |ellNext - ell| / (ell * ellNext) ≤
        B * (Cell * S) / ell0 ^ 2 := by
    calc
      |f| * |ellNext - ell| / (ell * ellNext) ≤
          B * (Cell * S) / (ell * ellNext) :=
        div_le_div_of_nonneg_right hnum hdenPos.le
      _ ≤ B * (Cell * S) / ell0 ^ 2 :=
        div_le_div_of_nonneg_left hnumNonnegative
          (sq_pos_of_pos hell0) hden
  calc
    |(-fNext / ellNext) - (-f / ell)| =
        |(f - fNext) / ellNext +
          f * (ellNext - ell) / (ell * ellNext)| := by
      congr 1
      field_simp
      ring
    _ ≤ |(f - fNext) / ellNext| +
        |f * (ellNext - ell) / (ell * ellNext)| := abs_add_le _ _
    _ = |f - fNext| / ellNext +
        |f| * |ellNext - ell| / (ell * ellNext) := by
      rw [abs_div, abs_div, abs_mul, abs_mul,
        abs_of_pos hellNextPos, abs_of_pos hellPos]
    _ ≤ Cf * S / ell0 + B * (Cell * S) / ell0 ^ 2 :=
      add_le_add htermOne htermTwo
    _ = (Cf / ell0 + B * Cell / ell0 ^ 2) * S := by ring

/-- Eventual sequence form of the quotient-increment estimate. -/
theorem eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_increment_le
    {f₂ ell S : ℕ → ℝ} {B Cf Cell ell0 : ℝ}
    (hell0 : 0 < ell0)
    (hB : 0 ≤ B) (hCf : 0 ≤ Cf) (hCell : 0 ≤ Cell)
    (hS : ∀ n, 0 ≤ S n)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hell : ∀ᶠ n in atTop, ell0 ≤ ell n)
    (hf₂Increment : ∀ᶠ n in atTop,
      |f₂ (n + 1) - f₂ n| ≤ Cf * S n)
    (hellIncrement : ∀ᶠ n in atTop,
      |ell (n + 1) - ell n| ≤ Cell * S n) :
    ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤
        (Cf / ell0 + B * Cell / ell0 ^ 2) * S n := by
  have hellNext : ∀ᶠ n in atTop, ell0 ≤ ell (n + 1) := by
    have h := (tendsto_add_atTop_nat 1).eventually hell
    simpa [Nat.add_comm] using h
  filter_upwards [hf₂, hell, hellNext, hf₂Increment,
    hellIncrement] with n hfn helln hellNextn hfin hellin
  exact abs_neg_div_sub_neg_div_le_of_increment_bounds
    hell0 helln hellNextn hB hfn hCf hfin hCell hellin (hS n)

end

end ProofProject
