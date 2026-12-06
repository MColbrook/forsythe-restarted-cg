module

public import Mathlib

@[expose] public section


open Asymptotics Filter
open scoped Topology

namespace ForsytheCG

/-- The derivative argument for the positive face. The quadratic error holds within the simplex,
represented in affine coordinates by a set having a spanning tangent cone at the fixed point. -/
def SquareZeroReturnDerivative.{u,v} : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (s : Set E) (p : E) (G : E → E) (b : E → F)
      (g' : E →L[ℝ] E) (b' : E →L[ℝ] F) (D : F →L[ℝ] E),
      UniqueDiffWithinAt ℝ s p → G p = p →
      HasFDerivAt G g' p → HasFDerivAt b b' p →
      (fun x ↦ b (G x) - b x) =O[𝓝[s] p] (fun x ↦ ‖x - p‖ ^ (2 : ℕ)) →
      g' - ContinuousLinearMap.id ℝ E = D.comp b' →
      b'.comp (g' - ContinuousLinearMap.id ℝ E) = 0 ∧
        (g' - ContinuousLinearMap.id ℝ E) ^ 2 = 0

/-- In the remaining coordinates, the return derivative minus the identity
has a square-zero core block and a zero bottom row. -/
def CubeZeroBlockDerivative.{u,v} : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (A : E →L[ℝ] E) (B : F →L[ℝ] E) (N : (E × F) →L[ℝ] (E × F)),
      A ^ 2 = 0 → (∀ x, N x = (A x.1 + B x.2, 0)) → N ^ 3 = 0

end ForsytheCG
