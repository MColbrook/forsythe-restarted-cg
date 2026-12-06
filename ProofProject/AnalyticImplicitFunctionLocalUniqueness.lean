module

public import ProofProject.AnalyticImplicitFunction

@[expose] public section


/-!
# Local uniqueness for analytic implicit branches

Mathlib's product-domain implicit-function theorem includes a local
`apply = base value` iff characterization. This module gives
the direct consequence needed when two independently constructed branches
solve the same equation near the same base point.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Two branches converging to the same regular base solution and solving
the same level equation are eventually equal.  This is the local uniqueness
part of the product-domain implicit-function theorem, stated independently
of how either branch was constructed. -/
theorem AnalyticAt.implicitFunctionOfProdDomain_eventuallyEq_of_tendsto
    {x₀ : E₁} {y₀ : E₂} {f : E₁ × E₂ → F}
    (hf : AnalyticAt ℝ f (x₀, y₀))
    (if₂ : (fderiv ℝ f (x₀, y₀) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    {g h : E₁ → E₂}
    (hg : Tendsto g (nhds x₀) (nhds y₀))
    (hh : Tendsto h (nhds x₀) (nhds y₀))
    (hgSolve : ∀ᶠ x in nhds x₀, f (x, g x) = f (x₀, y₀))
    (hhSolve : ∀ᶠ x in nhds x₀, f (x, h x) = f (x₀, y₀)) :
    g =ᶠ[nhds x₀] h := by
  let implicit : E₁ → E₂ :=
    hf.hasStrictFDerivAt.implicitFunctionOfProdDomain if₂
  have hiff : ∀ᶠ z in nhds (x₀, y₀),
      f z = f (x₀, y₀) ↔ implicit z.1 = z.2 := by
    simpa [implicit] using
      hf.hasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
        if₂
  have hgGraph : Tendsto (fun x ↦ (x, g x))
      (nhds x₀) (nhds (x₀, y₀)) :=
    tendsto_id.prodMk_nhds hg
  have hhGraph : Tendsto (fun x ↦ (x, h x))
      (nhds x₀) (nhds (x₀, y₀)) :=
    tendsto_id.prodMk_nhds hh
  have hgIff := hgGraph.eventually hiff
  have hhIff := hhGraph.eventually hiff
  filter_upwards [hgSolve, hhSolve, hgIff, hhIff] with x hgx hhx hgiff hhiff
  exact (hgiff.mp hgx).symm.trans (hhiff.mp hhx)

/-- Analytic branches based at the same regular solution are eventually
equal as soon as both solve the same level equation locally. -/
theorem AnalyticAt.implicitFunctionOfProdDomain_eventuallyEq
    {x₀ : E₁} {y₀ : E₂} {f : E₁ × E₂ → F}
    (hf : AnalyticAt ℝ f (x₀, y₀))
    (if₂ : (fderiv ℝ f (x₀, y₀) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    {g h : E₁ → E₂}
    (hg : AnalyticAt ℝ g x₀) (hgBase : g x₀ = y₀)
    (hh : AnalyticAt ℝ h x₀) (hhBase : h x₀ = y₀)
    (hgSolve : ∀ᶠ x in nhds x₀, f (x, g x) = f (x₀, y₀))
    (hhSolve : ∀ᶠ x in nhds x₀, f (x, h x) = f (x₀, y₀)) :
    g =ᶠ[nhds x₀] h := by
  apply AnalyticAt.implicitFunctionOfProdDomain_eventuallyEq_of_tendsto
    hf if₂
  · simpa [hgBase] using hg.continuousAt.tendsto
  · simpa [hhBase] using hh.continuousAt.tendsto
  · exact hgSolve
  · exact hhSolve

end

end ProofProject
