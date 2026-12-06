module

public import RestartedCG.QuarticExampleRootDerivativeStatement

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

noncomputable def rootQDerivativeCoefficient (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.derivative^[k]) restartFourR).eval x

noncomputable def rootXDerivativeCoefficient (k : ℕ) (q x : ℝ) : ℝ :=
  rootQDerivativeCoefficient (k + 1) x * (x - q) +
    (k + 1 : ℕ) * rootQDerivativeCoefficient k x

/-- Uniform bounds for the actual polynomial coefficient functions in
(S.4.9). The positive-order x derivative uses the same expression for both
choices of the constant term ±C. -/
def PrescribedRootPolynomialDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ x ∈ Set.Icc (-5 : ℝ) 5,
    (∀ k ≤ 5, |rootQDerivativeCoefficient k x| ≤ supplementDyadic 39) ∧
    (∀ k ≤ 4, |rootXDerivativeCoefficient k q x| < supplementDyadic 44)

end ForsytheCG