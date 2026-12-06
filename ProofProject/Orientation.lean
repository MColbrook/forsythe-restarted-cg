module

public import ProofProject.FourNodeParameter

@[expose] public section


/-!
# One-dimensional orientation lemmas

These lemmas isolate the order-theoretic conclusion used after the
four-node defect has been transported with a fixed sign.
-/

namespace ProofProject

noncomputable section

/-- If a scalar defect is transported by positive multipliers and drives a
bounded scalar parameter with a coefficient of fixed sign, then the parameter
converges.  This is the zero-error core of the orientation argument. -/
theorem exact_orientation_tendsto
    {alpha c M A : ℕ → ℝ}
    (hc : ∀ n, c (n + 1) = M n * c n)
    (hM : ∀ n, 0 < M n)
    (halpha : ∀ n, alpha (n + 1) - alpha n = A n * c n)
    (hAsign : (∀ n, 0 ≤ A n) ∨ (∀ n, A n ≤ 0))
    (habove : BddAbove (Set.range alpha))
    (hbelow : BddBelow (Set.range alpha)) :
    ∃ a, Filter.Tendsto alpha Filter.atTop (nhds a) := by
  rcases lt_trichotomy (c 0) 0 with hc0 | hc0 | hc0
  · have hcneg : ∀ n, c n < 0 := by
      intro n
      induction n with
      | zero => exact hc0
      | succ n ihn =>
          rw [hc n]
          exact mul_neg_of_pos_of_neg (hM n) ihn
    rcases hAsign with hA | hA
    · have hanti : Antitone alpha := antitone_nat_of_succ_le fun n => by
        have hstep := halpha n
        have hprod : A n * c n ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hA n) (le_of_lt (hcneg n))
        linarith
      exact ⟨⨅ n, alpha n, tendsto_atTop_ciInf hanti hbelow⟩
    · have hmono : Monotone alpha := monotone_nat_of_le_succ fun n => by
        have hstep := halpha n
        have hprod : 0 ≤ A n * c n :=
          mul_nonneg_of_nonpos_of_nonpos (hA n) (le_of_lt (hcneg n))
        linarith
      exact ⟨⨆ n, alpha n, tendsto_atTop_ciSup hmono habove⟩
  · have hczero : ∀ n, c n = 0 := by
      intro n
      induction n with
      | zero => exact hc0
      | succ n ihn => simp [hc n, ihn]
    have halpha_const : ∀ n, alpha n = alpha 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
          have hstep := halpha n
          rw [hczero n, mul_zero] at hstep
          linarith
    refine ⟨alpha 0, ?_⟩
    have hfun : alpha = fun _ : ℕ ↦ alpha 0 := funext halpha_const
    rw [hfun]
    exact tendsto_const_nhds
  · have hcpos : ∀ n, 0 < c n := by
      intro n
      induction n with
      | zero => exact hc0
      | succ n ihn =>
          rw [hc n]
          exact mul_pos (hM n) ihn
    rcases hAsign with hA | hA
    · have hmono : Monotone alpha := monotone_nat_of_le_succ fun n => by
        have hstep := halpha n
        have hprod : 0 ≤ A n * c n :=
          mul_nonneg (hA n) (le_of_lt (hcpos n))
        linarith
      exact ⟨⨆ n, alpha n, tendsto_atTop_ciSup hmono habove⟩
    · have hanti : Antitone alpha := antitone_nat_of_succ_le fun n => by
        have hstep := halpha n
        have hprod : A n * c n ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (hA n) (le_of_lt (hcpos n))
        linarith
      exact ⟨⨅ n, alpha n, tendsto_atTop_ciInf hanti hbelow⟩

end

end ProofProject
