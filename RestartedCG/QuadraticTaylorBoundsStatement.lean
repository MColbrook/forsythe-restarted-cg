module

public import Mathlib

@[expose] public section


open Metric

namespace ForsytheCG

/-- Bounds on the Taylor remainder after removing the linear term,
with one common derivative bound on the indicated ball. -/
def QuadraticTaylorBounds : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (G : E → E) (G' : E → E →L[ℝ] E) (p : E) (r D : ℝ),
      let Q := fun v ↦ G (p+v) - G p - G' p v
      0 ≤ r → 0 ≤ D →
      (∀ v, ‖v‖ ≤ r → HasFDerivAt G (G' (p+v)) (p+v)) →
      (∀ v, ‖v‖ ≤ r → ‖G' (p+v)-G' p‖ ≤ D * ‖v‖) →
      (∀ v, ‖v‖ ≤ r → ‖Q v‖ ≤ D * ‖v‖ ^ 2) ∧
      (∀ v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖Q v-Q w‖ ≤ D * (‖v‖+‖w‖) * ‖v-w‖)

end ForsytheCG
