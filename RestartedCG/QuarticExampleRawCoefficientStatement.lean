module

public import RestartedCG.QuarticExampleGramPerturbationStatement

@[expose] public section


namespace ForsytheCG

/-- The four CG coefficients solving (S.2.3) on the actual signed
weight perturbation, with their value and displacement bounds. -/
def PrescribedRawCoefficientStability : Prop :=
  ∀ nodes w₀ w : Fin 8 → ℝ, (∀ i, nodes i ∈ Set.Ioo 1 10) →
    (∀ i, 0 ≤ w₀ i) → (∑ i, w₀ i) = 1 →
    ∀ select : Fin 4 → Fin 8,
      (∀ i, supplementDyadic (-21) ≤ w₀ (select i)) →
      (∀ i j, i ≠ j → 1 < |nodes (select i) - nodes (select j)|) →
      ‖w - w₀‖ ≤ supplementDyadic (-900000) →
      ∃ c₀ c : Fin 4 → ℝ,
        (prescribedRawGram nodes w₀).mulVec c₀ = -(prescribedRawMomentRhs nodes w₀) ∧
        (prescribedRawGram nodes w).mulVec c = -(prescribedRawMomentRhs nodes w) ∧
        ‖c₀‖ ≤ supplementDyadic 65 ∧ ‖c‖ ≤ supplementDyadic 65 ∧
        ‖c - c₀‖ ≤ supplementDyadic 144 * ‖w - w₀‖

end ForsytheCG