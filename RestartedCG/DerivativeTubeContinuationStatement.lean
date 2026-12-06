module

public import Mathlib

@[expose] public section


open Set

namespace ForsytheCG

/-- A differentiable path cannot leave a tube before a derivative bound
valid on that tube permits it to reach the boundary. -/
def DerivativeTubeContinuation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (J V : ℝ → E) (T δ M : ℝ),
      0 ≤ T → 0 < δ → 0 ≤ M → M * T < δ →
      (∀ t ∈ Icc 0 T, HasDerivAt J (V t) t) →
      (∀ t ∈ Icc 0 T, ‖J t - J 0‖ ≤ δ → ‖V t‖ ≤ M) →
      ∀ t ∈ Icc 0 T, ‖J t - J 0‖ < δ

end ForsytheCG
