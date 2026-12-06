module

public import RestartedCG.QuarticExampleRawMomentsStatement
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

/-- Cauchy stability for interpolation of a cubic at four separated nodes.
The coefficient norm and evaluation norm are the maximum norms. -/
def PrescribedCubicSamplingBound : Prop :=
  ∀ x : Fin 4 → ℝ, (∀ i, |x i| ≤ 10) →
    (∀ i j, i ≠ j → 1 < |x i - x j|) →
    ∀ p : ℝ[X], p.natDegree ≤ 3 →
      ‖fun i : Fin 4 ↦ p.coeff i‖ ≤ 5324 * ‖fun i : Fin 4 ↦ p.eval (x i)‖

/-- A uniform bound for the inverse of the actual Gram system of S.4.
Four selected core weights bounded below by 2⁻²¹ suffice. -/
def PrescribedRawGramInverse : Prop :=
  ∀ nodes w : Fin 8 → ℝ, (∀ i, nodes i ∈ Set.Ioo 1 10) →
    (∀ i, 0 ≤ w i) →
    ∀ select : Fin 4 → Fin 8,
      (∀ i, supplementDyadic (-21) ≤ w (select i)) →
      (∀ i j, i ≠ j → 1 < |nodes (select i) - nodes (select j)|) →
      (∀ c : Fin 4 → ℝ, ‖c‖ ≤ supplementDyadic 50 * ‖(prescribedRawGram nodes w).mulVec c‖) ∧
      (∀ b : Fin 4 → ℝ, ∃! c : Fin 4 → ℝ, (prescribedRawGram nodes w).mulVec c = b)

end ForsytheCG