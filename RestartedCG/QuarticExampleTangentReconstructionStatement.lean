module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Quantitative reconstruction of the three affine tangent coefficients
from the value of the C coefficient and the two exact rate evaluations. -/
def PrescribedTangentReconstruction : Prop :=
  ∀ (C₀ : ℝ) (x Δ R : Fin 2 → ℝ) (V : Fin 3 → ℝ),
    0 < C₀ → C₀ ≤ 1 → (∀ h, |x h| ≤ 5) → 1 ≤ |x 1 - x 0| →
    (∀ h, (1 : ℝ) / 256 ≤ |Δ h|) → |V 0| ≤ (2 : ℝ) ^ 29 →
    (∀ h, |R h| ≤ (2 : ℝ) ^ 19) →
    (∀ h, R h = (-2 / C₀) * (Δ h * (V 2 * x h + V 1) + 2 * V 0)) →
    ∀ j, |V j| ≤ (2 : ℝ) ^ 43

end ForsytheCG
