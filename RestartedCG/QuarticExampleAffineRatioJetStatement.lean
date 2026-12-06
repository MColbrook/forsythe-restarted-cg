module

public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace ForsytheCG

/-- A mass-preserving weight return whose multiplier is a common scalar
times the squared ratio of two affine factors changes its first derivative
only in the recovery-root tangent direction at equal affine factors. -/
def PrescribedAffineRatioFirstJet : Prop :=
  ∀ (nodes : Fin 6 → ℝ) (a : ℝ) (w W : ℝ → Fin 6 → ℝ)
    (r s K : ℝ → ℝ) (dw dW : Fin 6 → ℝ) (dr ds dK : ℝ),
    (∀ i, nodes i - a ≠ 0) →
    (∀ i, HasDerivAt (fun t ↦ w t i) (dw i) 0) →
    (∀ i, HasDerivAt (fun t ↦ W t i) (dW i) 0) →
    HasDerivAt r dr 0 → HasDerivAt s ds 0 → HasDerivAt K dK 0 →
    r 0 = a → s 0 = a → K 0 = 1 →
    (∑ i, w 0 i) = 1 → (∑ i, w 0 i / (nodes i - a)) = 0 →
    (∀ᶠ t in 𝓝 0, (∑ i, W t i) = ∑ i, w t i) →
    (∀ᶠ t in 𝓝 0, ∀ i, W t i = w t i * K t * ((nodes i - s t) / (nodes i - r t)) ^ 2) →
    ∃ η : ℝ, ∀ i, dW i = dw i + η * (-w 0 i / (nodes i - a))

end ForsytheCG