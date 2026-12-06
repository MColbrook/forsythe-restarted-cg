module

public import RestartedCG.QuarticExampleRootPolynomialDerivativeStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

noncomputable def rootJet (x : ℝ → ℝ) (k : ℕ) (q : ℝ) : ℝ := (deriv^[k]) x q

/-- The equation at derivative order 1 of the implicit root relation. -/
def rootJetEquation1 (a b v : ℕ → ℝ) : ℝ :=
  a 0 * v 1 - b 0

/-- The equation at derivative order 2 of the implicit root relation. -/
def rootJetEquation2 (a b v : ℕ → ℝ) : ℝ :=
  a 0 * v 2 + a 1 * (v 1) ^ 2 - 2 * b 1 * v 1

/-- The equation at derivative order 3 of the implicit root relation. -/
def rootJetEquation3 (a b v : ℕ → ℝ) : ℝ :=
  a 0 * v 3 + a 2 * (v 1) ^ 3 + 3 * a 1 * v 1 * v 2 -
    3 * (b 2 * (v 1) ^ 2 + b 1 * v 2)

/-- The equation at derivative order 4 of the implicit root relation. -/
def rootJetEquation4 (a b v : ℕ → ℝ) : ℝ :=
  a 0 * v 4 + a 3 * (v 1) ^ 4 + 6 * a 2 * (v 1) ^ 2 * v 2 +
    3 * a 1 * (v 2) ^ 2 + 4 * a 1 * v 1 * v 3 -
    4 * (b 3 * (v 1) ^ 3 + 3 * b 2 * v 1 * v 2 + b 1 * v 3)

/-- The equation at derivative order 5 of the implicit root relation. -/
def rootJetEquation5 (a b v : ℕ → ℝ) : ℝ :=
  a 0 * v 5 + a 4 * (v 1) ^ 5 + 10 * a 3 * (v 1) ^ 3 * v 2 +
    15 * a 2 * v 1 * (v 2) ^ 2 + 10 * a 2 * (v 1) ^ 2 * v 3 +
    10 * a 1 * v 2 * v 3 + 5 * a 1 * v 1 * v 4 -
    5 * (b 4 * (v 1) ^ 4 + 6 * b 3 * (v 1) ^ 2 * v 2 + 3 * b 2 * (v 2) ^ 2 +
      4 * b 2 * v 1 * v 3 + b 1 * v 4)

/-- The four differentiated equations used in (S.4.9) for the exact
root branches, on the full closed parameter interval. -/
def PrescribedRootHigherDerivativeEquations : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ i : Fin 8,
    ∀ x, (x = (fun t ↦ restartFourMinusRootBranch t i) ∨
      x = (fun t ↦ restartFourPlusRootBranch t i)) →
      let a := fun k ↦ rootXDerivativeCoefficient k q (x q)
      let b := fun k ↦ rootQDerivativeCoefficient k (x q)
      let v := fun k ↦ rootJet x k q
      rootJetEquation2 a b v = 0 ∧ rootJetEquation3 a b v = 0 ∧
      rootJetEquation4 a b v = 0 ∧ rootJetEquation5 a b v = 0

end ForsytheCG