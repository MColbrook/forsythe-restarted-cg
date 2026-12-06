module

public import RestartedCG.SixNodeEndpointStatement

@[expose] public section


namespace RestartedCG

theorem sixNodeEndpoint : sixNodeEndpointStatement := by
  intro e w D P h ρ σ he hh _hρl hρu hσl _hσu hden hw
  have hzero (i : Fin 6) : w i = 0 ↔ ρ = e i ∨ σ = e i := by
    rw [hw, div_eq_zero_iff, or_iff_left (hden i), mul_eq_zero, or_iff_right hh.ne',
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact or_congr eq_comm eq_comm
  have hσ₂ : σ ≠ e 1 := ne_of_gt ((he (show (1 : Fin 6) < 3 by decide)).trans_le hσl)
  have hσ₃ : σ ≠ e 2 := ne_of_gt ((he (show (2 : Fin 6) < 3 by decide)).trans_le hσl)
  have hρ₄ : ρ ≠ e 3 := ne_of_lt (hρu.trans_lt (he (show (2 : Fin 6) < 3 by decide)))
  have hρ₅ : ρ ≠ e 4 := ne_of_lt (hρu.trans_lt (he (show (2 : Fin 6) < 4 by decide)))
  exact ⟨by simpa only [hσ₂, or_false] using hzero 1,
    by simpa only [hσ₃, or_false] using hzero 2,
    by simpa only [hρ₄, false_or] using hzero 3,
    by simpa only [hρ₅, false_or] using hzero 4⟩

end RestartedCG

#print axioms RestartedCG.sixNodeEndpoint
