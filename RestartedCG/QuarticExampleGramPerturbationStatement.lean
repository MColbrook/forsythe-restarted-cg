module

public import RestartedCG.QuarticExampleGramInverseStatement
public import RestartedCG.QuarticExampleRawDisplacementStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The signed moment Gram system remains invertible within the larger
fixed-node perturbation ball used for the intermediate CG phase in S.4. -/
def PrescribedSignedGramPerturbation : Prop :=
  ∀ nodes w₀ w : Fin 8 → ℝ, (∀ i, nodes i ∈ Set.Ioo 1 10) →
    (∀ i, 0 ≤ w₀ i) →
    ∀ select : Fin 4 → Fin 8,
      (∀ i, supplementDyadic (-21) ≤ w₀ (select i)) →
      (∀ i j, i ≠ j → 1 < |nodes (select i) - nodes (select j)|) →
      ‖w - w₀‖ ≤ supplementDyadic (-900000) →
      (∀ c : Fin 4 → ℝ, ‖c‖ ≤ supplementDyadic 51 * ‖(prescribedRawGram nodes w).mulVec c‖) ∧
      (∀ b : Fin 4 → ℝ, ∃! c : Fin 4 → ℝ, (prescribedRawGram nodes w).mulVec c = b)

/-- Invertibility and explicit maximum-norm bound on the entire raw chart
with its actual signed weight reconstruction and prescribed spectrum. -/
def PrescribedRawChartGramInverse : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (nodes : Fin 8 → ℝ),
    (∀ i, nodes i ∈ Set.Ioo 1 10) →
    (∀ i, nodes i - 5 ∈ prescribedSelectedBox i) →
    ∀ (a : ℝ) (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ),
    |a - d.alpha q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    let Γ := prescribedRawGram nodes (prescribedRawWeights d q a ζ E)
    (∀ c : Fin 4 → ℝ, ‖c‖ ≤ supplementDyadic 51 * ‖Γ.mulVec c‖) ∧
    (∀ b : Fin 4 → ℝ, ∃! c : Fin 4 → ℝ, Γ.mulVec c = b)

end ForsytheCG