module

public import ProofProject.AnalyticLocalRingColon

@[expose] public section


/-!
# Analytic change of generators for a pair-square decomposition

This lemma records the elementary quadratic substitution used
after an analytic inverse change of two normal generators has been built.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic reverse change of two generators transports an explicit
analytic ordinary-square decomposition. -/
theorem exists_analyticAt_pair_sq_decomposition_of_reverse_generator_change
    {f y t z s A B C a b c d : E → ℝ} {x₀ : E}
    (hA : AnalyticAt ℝ A x₀) (hB : AnalyticAt ℝ B x₀)
    (hC : AnalyticAt ℝ C x₀)
    (ha : AnalyticAt ℝ a x₀) (hb : AnalyticAt ℝ b x₀)
    (hc : AnalyticAt ℝ c x₀) (hd : AnalyticAt ℝ d x₀)
    (hf : ∀ᶠ x in nhds x₀,
      f x = y x ^ 2 * A x + y x * t x * B x + t x ^ 2 * C x)
    (hy : ∀ᶠ x in nhds x₀, y x = a x * z x + b x * s x)
    (ht : ∀ᶠ x in nhds x₀, t x = c x * z x + d x * s x) :
    ∃ quad cross opposite : E → ℝ,
      AnalyticAt ℝ quad x₀ ∧ AnalyticAt ℝ cross x₀ ∧
      AnalyticAt ℝ opposite x₀ ∧
      ∀ᶠ x in nhds x₀,
        f x = z x ^ 2 * quad x + z x * s x * cross x +
          s x ^ 2 * opposite x := by
  let quad : E → ℝ := fun x ↦
    a x ^ 2 * A x + a x * c x * B x + c x ^ 2 * C x
  let cross : E → ℝ := fun x ↦
    2 * a x * b x * A x + (a x * d x + b x * c x) * B x +
      2 * c x * d x * C x
  let opposite : E → ℝ := fun x ↦
    b x ^ 2 * A x + b x * d x * B x + d x ^ 2 * C x
  have hquad : AnalyticAt ℝ quad x₀ := by
    dsimp only [quad]
    fun_prop
  have hcross : AnalyticAt ℝ cross x₀ := by
    dsimp only [cross]
    fun_prop
  have hopposite : AnalyticAt ℝ opposite x₀ := by
    dsimp only [opposite]
    fun_prop
  refine ⟨quad, cross, opposite, hquad, hcross, hopposite, ?_⟩
  filter_upwards [hf, hy, ht] with x hfx hyx htx
  rw [hfx, hyx, htx]
  dsimp only [quad, cross, opposite]
  ring

end

end ProofProject
