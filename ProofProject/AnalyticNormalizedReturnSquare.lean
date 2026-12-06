module

public import ProofProject.AnalyticPairSquareSeparateEvenRecovery

@[expose] public section


/-!
# Pair-square stability under return-gap normalization

Suppose a returned normal differs from its current normal by an element of
the square of the two-normal ideal. If the returned spectral gap differs
from the current gap by an element of the (first) normal ideal, then dividing
the two normals by their respective nonvanishing gaps preserves square-ideal
membership. This is the exact algebra behind the normalized source;
the returned gap must be restricted to its analytic graph, rather than added
as a freely varying passive coordinate.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2000000

/-- Construct analytic pair-square membership from a displayed analytic
three-coefficient decomposition. -/
theorem analyticPairSquareMembershipAt_of_explicit_decomposition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f z s quad cross opposite : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hz : AnalyticAt ℝ z x₀)
    (hs : AnalyticAt ℝ s x₀)
    (hquad : AnalyticAt ℝ quad x₀)
    (hcross : AnalyticAt ℝ cross x₀)
    (hopposite : AnalyticAt ℝ opposite x₀)
    (hdecomp : ∀ᶠ x in nhds x₀,
      f x = z x ^ 2 * quad x + z x * s x * cross x +
        s x ^ 2 * opposite x) :
    AnalyticPairSquareMembershipAt f z s x₀ := by
  refine ⟨hf, hz, hs, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun x₀ quad hquad,
    analyticGermOfFun x₀ cross hcross,
    analyticGermOfFun x₀ opposite hopposite, ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hdecomp] with x hx
  simpa only [analyticGermOfFun_coe, Filter.Germ.coe_pow,
    Filter.Germ.coe_mul, Filter.Germ.coe_add, Function.comp_apply] using hx

/-- Normalizing a current and returned normal by their own analytic gaps
preserves ordinary pair-square membership when the gap increment lies in
the first power of the same normal ideal. -/
theorem analyticPairSquareMembershipAt_normalizedReturn_of_gapIncrement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {returned primary opposite gap gapReturn : E → ℝ} {x₀ : E}
    (hreturned : AnalyticAt ℝ returned x₀)
    (hprimary : AnalyticAt ℝ primary x₀)
    (hopposite : AnalyticAt ℝ opposite x₀)
    (hgap : AnalyticAt ℝ gap x₀)
    (hgapReturn : AnalyticAt ℝ gapReturn x₀)
    (hgap_ne : gap x₀ ≠ 0)
    (hgapReturn_ne : gapReturn x₀ ≠ 0)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun x ↦ returned x - primary x) primary opposite x₀)
    (hgapIncrement : AnalyticPairIdealMembershipAt
      (fun x ↦ gapReturn x - gap x) primary opposite x₀) :
    AnalyticPairSquareMembershipAt
      (fun x ↦ -returned x / gapReturn x + primary x / gap x)
      primary opposite x₀ := by
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual, hreturn⟩ :=
    hsquare.toAnalyticData
  rcases hgapIncrement with
    ⟨gapPrimary, gapOpposite, hgapPrimary, hgapOpposite, hgapDiff⟩
  let normalizedQuad : E → ℝ := fun x ↦
    -quad x / gapReturn x +
      gapPrimary x / (gap x * gapReturn x)
  let normalizedCross : E → ℝ := fun x ↦
    -cross x / gapReturn x +
      gapOpposite x / (gap x * gapReturn x)
  let normalizedResidual : E → ℝ := fun x ↦
    -residual x / gapReturn x
  have hgapProduct_ne : gap x₀ * gapReturn x₀ ≠ 0 :=
    mul_ne_zero hgap_ne hgapReturn_ne
  have hnormalizedQuad : AnalyticAt ℝ normalizedQuad x₀ := by
    dsimp only [normalizedQuad]
    exact hquad.neg.div hgapReturn hgapReturn_ne |>.add
      (hgapPrimary.div (hgap.mul hgapReturn) hgapProduct_ne)
  have hnormalizedCross : AnalyticAt ℝ normalizedCross x₀ := by
    dsimp only [normalizedCross]
    exact hcross.neg.div hgapReturn hgapReturn_ne |>.add
      (hgapOpposite.div (hgap.mul hgapReturn) hgapProduct_ne)
  have hnormalizedResidual : AnalyticAt ℝ normalizedResidual x₀ := by
    dsimp only [normalizedResidual]
    exact hresidual.neg.div hgapReturn hgapReturn_ne
  have htarget : AnalyticAt ℝ
      (fun x ↦ -returned x / gapReturn x + primary x / gap x) x₀ :=
    (hreturned.neg.div hgapReturn hgapReturn_ne).add
      (hprimary.div hgap hgap_ne)
  have hgapEventually : ∀ᶠ x in nhds x₀, gap x ≠ 0 :=
    hgap.continuousAt.eventually_ne hgap_ne
  have hgapReturnEventually : ∀ᶠ x in nhds x₀, gapReturn x ≠ 0 :=
    hgapReturn.continuousAt.eventually_ne hgapReturn_ne
  apply analyticPairSquareMembershipAt_of_explicit_decomposition
    htarget hprimary hopposite hnormalizedQuad hnormalizedCross
      hnormalizedResidual
  filter_upwards [hreturn, hgapDiff, hgapEventually,
      hgapReturnEventually] with x hxReturn hxGap hxGapNe hxGapReturnNe
  dsimp only [normalizedQuad, normalizedCross, normalizedResidual]
  change gapReturn x - gap x =
    primary x * gapPrimary x + opposite x * gapOpposite x at hxGap
  have hxReturned : returned x = primary x +
      (primary x ^ 2 * quad x + primary x * opposite x * cross x +
        opposite x ^ 2 * residual x) := by
    linarith [hxReturn]
  have hxGapReturn : gapReturn x = gap x +
      (primary x * gapPrimary x + opposite x * gapOpposite x) := by
    linarith [hxGap]
  have hxGapReturnExprNe : gap x +
      (primary x * gapPrimary x + opposite x * gapOpposite x) ≠ 0 := by
    rw [← hxGapReturn]
    exact hxGapReturnNe
  rw [hxReturned, hxGapReturn]
  field_simp [hxGapNe, hxGapReturnExprNe]
  ring

end

end ProofProject
