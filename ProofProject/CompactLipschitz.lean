module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section


/-!
# Uniform Lipschitz bounds on compact regular sets

This is the compactness step used by both positive restart-length proofs.
Local `C¹` rational formulas are converted once into a single uniform bound;
the convergence arguments then retain the geometric size of their errors.
-/

namespace ProofProject

noncomputable section

open Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_exists_lipschitzOnWith_of_contDiffAt
    {K : Set E} {f : E → F}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ C : NNReal, LipschitzOnWith C f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨C, U, hU, hfU⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hU, hfU⟩

theorem compact_exists_real_lipschitz_bound_of_contDiffAt
    {K : Set E} {f : E → F}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * dist x y := by
  obtain ⟨C, hC⟩ := compact_exists_lipschitzOnWith_of_contDiffAt hK hf
  exact ⟨C, C.2, fun x hx y hy ↦ hC.dist_le_mul x hx y hy⟩

end

end ProofProject
