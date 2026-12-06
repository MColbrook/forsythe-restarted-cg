module

public import RestartedCG.ExtremeRootStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem extremeRootRayleighStep : ExtremeRootRayleighStep := by
  intro X μ a b c α ha hb hne hμ hr hgap hmoment hden hRayleigh
  let r : ℝ → ℝ := fun x ↦ (x - a) / (x - b)
  let S : ℝ := (α - b) / (α - a)
  let U : ℝ := ∑ x ∈ X, μ x * r x
  let D : ℝ := ∑ x ∈ X, μ x * (r x) ^ 2
  have ha0 : 0 < α - a := sub_pos.mpr ha
  have hb0 : 0 < α - b := sub_pos.mpr hb
  have hidentity : (∑ x ∈ X, μ x * ((x - a) ^ 2 / (x - b))) = (b - a) * U := by
    calc
      _ = ∑ x ∈ X, (μ x * (x - a) + (b - a) * (μ x * r x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hd : x - b ≠ 0 := sub_ne_zero.mpr (hne x hx).symm
        dsimp [r]
        field_simp
        <;> ring
      _ = (b - a) * U := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmoment, zero_add]
  have hcompare : 0 ≤ ∑ x ∈ X, μ x * r x * ((b - a) * (1 - S * r x)) := by
    apply Finset.sum_nonneg
    intro x hx
    apply mul_nonneg (mul_nonneg (hμ x hx) (hr x hx))
    have hd : x - b ≠ 0 := sub_ne_zero.mpr (hne x hx).symm
    have hterm :
        (b - a) * (1 - S * r x) =
          ((b - a) ^ 2 / (α - a)) * ((x - α) / (x - b)) := by
      dsimp [S, r]
      field_simp
      <;> ring
    rw [hterm]
    exact mul_nonneg (div_nonneg (sq_nonneg _) ha0.le) (hgap x hx)
  have hsplit :
      (∑ x ∈ X, μ x * r x * ((b - a) * (1 - S * r x))) =
        (b - a) * U - (b - a) * S * D := by
    simp only [U, D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hsplit] at hcompare
  rw [hidentity] at hRayleigh
  have hD : 0 < D := hden
  have hbound : (b - a) * S ≤ c - b := by
    apply (mul_le_mul_iff_of_pos_right hD).mp
    exact (sub_nonneg.mp hcompare).trans ((div_le_iff₀ hD).mp hRayleigh)
  apply (div_le_iff₀ hb0).mpr
  change α - c ≤ S * (α - b)
  have hS : S * (α - a) = α - b :=
    div_mul_cancel₀ _ ha0.ne'
  nlinarith only [hbound, hS]

end ForsytheCG
