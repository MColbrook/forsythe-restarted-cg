module

public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The actual factor in (S.2.3), with the constant coefficient fixed at one. -/
noncomputable def prescribedRawFactor (c : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  1 + ∑ i : Fin 4, c i * x ^ ((i : ℕ) + 1)

noncomputable def prescribedRawNumerator (nodes w : Fin 8 → ℝ) (c : Fin 4 → ℝ) (i : Fin 8) : ℝ :=
  w i * (prescribedRawFactor c (nodes i)) ^ 2

noncomputable def prescribedRawNormalization (nodes w : Fin 8 → ℝ) (c : Fin 4 → ℝ) : ℝ :=
  ∑ i, prescribedRawNumerator nodes w c i

/-- Stability of the actual normalization and residual factors from their
fixed-phase values, with the signed perturbation radius for both phases. -/
def PrescribedRawFactorStability : Prop :=
  ∀ (nodes w₀ w : Fin 8 → ℝ) (c₀ c : Fin 4 → ℝ),
    (∀ i, nodes i ∈ Set.Ioo 1 10) → (∀ i, |w₀ i| ≤ 1) →
    ‖w - w₀‖ ≤ supplementDyadic (-900000) →
    ‖c₀‖ ≤ supplementDyadic 65 → ‖c‖ ≤ supplementDyadic 65 →
    ‖c - c₀‖ ≤ supplementDyadic 144 * ‖w - w₀‖ →
    (∀ i, supplementDyadic (-30) < |prescribedRawFactor c₀ (nodes i)|) →
    supplementDyadic (-79) < prescribedRawNormalization nodes w₀ c₀ →
    (∀ i, supplementDyadic (-31) < |prescribedRawFactor c (nodes i)|) ∧
    supplementDyadic (-80) < prescribedRawNormalization nodes w c ∧
    |prescribedRawNormalization nodes w c - prescribedRawNormalization nodes w₀ c₀| ≤
      supplementDyadic 244 * ‖w - w₀‖

end ForsytheCG