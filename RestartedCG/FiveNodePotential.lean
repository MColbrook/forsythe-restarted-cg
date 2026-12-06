module

public import RestartedCG.FiveNodePotentialStatement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

theorem fiveNodePotentialIncrement : fiveNodePotentialIncrementStatement := by
  intro I h H₀ H₁ g q Q b₀ b₁ hh hH₀ hH₁ hq hI hξ htrans
  have hqabs := abs_ne_zero.mpr hq
  rw [hI, Real.log_div hh.ne' hH₁.ne'] at hξ
  rw [Real.log_div hqabs hH₁.ne'] at htrans
  unfold fiveNodePotential fiveNodePotentialResidual
  rw [Real.log_div (pow_ne_zero _ hh.ne') (mul_ne_zero hH₀.ne' hH₁.ne'), Real.log_pow,
    Real.log_mul hH₀.ne' hH₁.ne', Real.log_div hqabs hh.ne']
  linarith only [hξ, htrans]

private theorem potentialLeadingBound (h H₀ H₁ : ℝ) (hh : 0 < h) (hH₀ : 0 < H₀)
    (hH₁ : 0 < H₁) (hH₁h : H₁ ≤ h) :
    (h - H₀) / h ≤ Real.log (h ^ 2 / (H₀ * H₁)) := by
  have hlog₀ := Real.log_le_sub_one_of_pos (div_pos hH₀ hh)
  have hlog₁ := Real.log_nonneg ((le_div_iff₀ hH₁).mpr (by simpa using hH₁h) : 1 ≤ h / H₁)
  rw [Real.log_div hH₀.ne' hh.ne'] at hlog₀
  rw [Real.log_div hh.ne' hH₁.ne'] at hlog₁
  rw [sub_div, div_self hh.ne', Real.log_div (pow_ne_zero _ hh.ne') (mul_ne_zero hH₀.ne' hH₁.ne'),
    Real.log_pow, Real.log_mul hH₀.ne' hH₁.ne']
  linarith only [hlog₀, hlog₁]

theorem fiveNodePotentialMonotone : fiveNodePotentialMonotoneStatement := by
  intro I h g M Q H q b hh _hM hHlim hpos hx hrem
  have hsmall : ∀ᶠ k in atTop, M * (h - H k) < h⁻¹ := by
    have hδ : Tendsto (fun k ↦ M * (h - H k)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using (hHlim.const_sub h).const_mul M
    exact hδ.eventually_lt_const (inv_pos.mpr hh)
  filter_upwards [hpos, hx, hrem, hsmall] with k hk hξk hkrem hksmall
  obtain ⟨hH₀, hH₀h, hH₁, hH₁h, hqk⟩ := hk
  have hinc := fiveNodePotentialIncrement I h (H k) (H (k + 1)) g (q k) Q (b k) (b (k + 1))
    hh hH₀ hH₁ hqk hξk.1 hξk.2.1 hξk.2.2
  have hlead := potentialLeadingBound h (H k) (H (k + 1)) hh hH₀ hH₁ hH₁h
  have hcancel := (abs_le.mp hkrem).1
  have habsorb : 0 ≤ (h - H k) / h - M * (h - H k) ^ 2 := by
    calc
      0 ≤ (h - H k) * (h⁻¹ - M * (h - H k)) :=
        mul_nonneg (sub_nonneg.mpr hH₀h) (sub_nonneg.mpr hksmall.le)
      _ = _ := by rw [div_eq_mul_inv]; ring
  linarith only [hinc, hlead, hcancel, habsorb]

theorem fiveNodePotentialContradiction : fiveNodePotentialContradictionStatement := by
  intro I g M H b φ hφ hmon hblim hother
  let Φ := fun k ↦ fiveNodePotential I (H k) (b k) g
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmon
  have hlower (k : ℕ) (hk : N ≤ k) : Φ N ≤ Φ k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hN k hk)
  have hindex : ∀ᶠ n in atTop, N ≤ φ n := hφ.tendsto_atTop.eventually (eventually_ge_atTop N)
  have hsmall := tendsto_atBot.1 hblim (Φ N - M - 1)
  have himpossible : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hindex, hsmall, hother] with n hn hbn hon
    have hb := hlower (φ n) hn
    change Φ N ≤ Real.log (H (φ n)) + b (φ n) g + I (b (φ n)) at hb
    linarith only [hb, hbn, hon]
  exact himpossible.exists.elim fun _ hf ↦ hf

end RestartedCG

#print axioms RestartedCG.fiveNodePotentialIncrement
#print axioms RestartedCG.fiveNodePotentialMonotone
#print axioms RestartedCG.fiveNodePotentialContradiction
