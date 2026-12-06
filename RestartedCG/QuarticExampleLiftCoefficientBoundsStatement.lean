module

public import RestartedCG.QuarticExampleLiftDerivativeStatement

@[expose] public section


open Polynomial
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The coefficient bound for interpolation on the four fixed roots of P.
The degree condition is the degree-three incoming phase perturbation. -/
def PrescribedLiftCoefficientBounds : Prop :=
  ∀ (p : ℝ[X]) (M : ℝ), p.natDegree ≤ 3 → 0 ≤ M →
    (∀ i : Fin 4, |p.eval (restartFourPRoot i)| ≤ M) →
    ∀ j : Fin 4, |p.coeff (j : ℕ)| ≤ (2 : ℝ) ^ 14 * M

/-- The same interpolation estimate with the tighter rational bound for
the four explicit fixed-root Lagrange polynomials. -/
def PrescribedLiftCoefficientBoundsTight : Prop :=
  ∀ (p : ℝ[X]) (M : ℝ), p.natDegree ≤ 3 → 0 ≤ M →
    (∀ i : Fin 4, |p.eval (restartFourPRoot i)| ≤ M) →
    ∀ j : Fin 4, |p.coeff (j : ℕ)| ≤ 16 * M

/-- The coefficients of the incoming perturbation have the stated
uniform derivative bound whenever the locally defined polynomial
family has the exact four fixed-root values. -/
def PrescribedDifferentiatedIncomingLift : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      ∀ (u h₀ h₁ c B : ℝ) (p : ℝ → ℝ[X]), 0 ≤ B → |u| ≤ B →
      (∀ᶠ b in nhds a, (p b).natDegree ≤ 3 ∧
        ∀ i : Fin 4, (p b).eval (restartFourPRoot i) = prescribedLiftNodalValue d q b u h₀ h₁ c i) →
      ∀ j : Fin 4, ∃ w : ℝ,
        HasDerivAt (fun b ↦ (p b).coeff (j : ℕ)) w a ∧ |w| ≤ (2 : ℝ) ^ 34 * B

end ForsytheCG
