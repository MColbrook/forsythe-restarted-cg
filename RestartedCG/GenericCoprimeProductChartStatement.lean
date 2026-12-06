module

public import ProofProject.TwoRestartCoprimeSplitting
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section


namespace RestartedCG

open Polynomial
open scoped Topology

/-- A variation of the lower coefficients of a monic degree-`s` factor. -/
noncomputable def coreFactorVariation (s : ℕ) (v : Fin s → ℝ) : ℝ[X] :=
  ((degreeLTEquiv ℝ s).symm v).val

/-- The product in evaluation coordinates, centred at coprime
monic factors `P` and `Q`. -/
noncomputable def coreProductValues (s : ℕ) (P Q : ℝ[X]) (x : Fin (2 * s) → ℝ)
    (v : (Fin s → ℝ) × (Fin s → ℝ)) : Fin (2 * s) → ℝ :=
  fun i ↦ ((P + coreFactorVariation s v.1) * (Q + coreFactorVariation s v.2)).eval (x i)

/-- The affine coefficient space of arbitrary coprime monic factors
has a real-analytic local inverse for multiplication. The output data
are evaluations of the monic product at `2 * s` distinct fixed points. -/
def genericCoprimeProductChartStatement : Prop :=
  ∀ (s : ℕ) (P Q : ℝ[X]), 0 < s → IsMonicOfDegree P s →
    IsMonicOfDegree Q s → IsCoprime P Q →
    ∀ (x : Fin (2 * s) → ℝ), Function.Injective x →
    let F := coreProductValues s P Q x
    ∃ split : (Fin (2 * s) → ℝ) → (Fin s → ℝ) × (Fin s → ℝ),
      split (F 0) = 0 ∧ AnalyticAt ℝ split (F 0) ∧
      (∀ᶠ y in 𝓝 (F 0), F (split y) = y) ∧
      (∀ᶠ v in 𝓝 (0 : (Fin s → ℝ) × (Fin s → ℝ)), split (F v) = v)

end RestartedCG
