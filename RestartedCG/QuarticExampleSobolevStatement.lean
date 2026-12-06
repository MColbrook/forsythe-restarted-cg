module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The inverse-square weights in the Sobolev estimate for the Fourier coefficients. -/
def PrescribedFourierInverseWeights : Prop :=
  Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2)⁻¹) ∧
    (∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹) < 2 * Real.pi

/-- The bound used to control the pointwise size of the plane profile in S.6.
Each unit complex phase can in particular be chosen as exp(i k τ). -/
def PrescribedFourierSobolevBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (x : ℤ → E), Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖x k‖ ^ 2) →
    ∀ phase : ℤ → ℂ, (∀ k, ‖phase k‖ = 1) →
      Summable (fun k ↦ phase k • x k) ∧
      ‖∑' k : ℤ, phase k • x k‖ ≤
        Real.sqrt ((2 * Real.pi) * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) * ‖x k‖ ^ 2)

end ForsytheCG