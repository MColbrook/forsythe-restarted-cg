module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section


/-!
# A local branch of zeros from the product implicit-function theorem
-/

namespace ProofProject

noncomputable section

open Filter
open scoped ContDiff Topology

variable {U E : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A smooth equation with an invertible state derivative admits a smooth
local zero branch in its distinguished real parameter. -/
theorem exists_contDiff_implicit_zero_branch
    {n : ℕ∞ω} {H : ℝ × U → E} {u₀ : U}
    (hH : ContDiffAt ℝ n H (0, u₀)) (hn : n ≠ 0)
    (hzero : H (0, u₀) = 0)
    (hinv : (fderiv ℝ H (0, u₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ U).IsInvertible) :
    ∃ u : ℝ → U,
      u 0 = u₀ ∧ ContDiffAt ℝ n u 0 ∧
        ∀ᶠ r in nhds 0, H (r, u r) = 0 := by
  let u := hH.implicitFunction hn hinv
  refine ⟨u, hH.implicitFunction_apply_self hn hinv,
    hH.contDiffAt_implicitFunction hn hinv, ?_⟩
  have hbranch := hH.eventually_apply_implicitFunction hn hinv
  simpa [u, hzero] using hbranch

end

end ProofProject
