module

public import RestartedCG.GenericCoreQuadraticMomentStatement
public import ProofProject.GeneralSquaredWeightOrbit

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The lower coefficient displacement after two core restarts factors
exactly by U². Its remaining factor is the regular moment Gram solve. -/
def GenericCoreQuadraticCoefficients : Prop :=
  ∀ (s : ℕ) (ξ w wPlus wNext : Fin (s + 2) → ℝ)
    (d : Fin s → ℝ) (DPlus : ℝ[X]) (a U ν CPlus : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let D := generalMonicPolynomial s d
    let dd := corePolynomialDividedDifference Δ a
    let e (i : Fin (s + 2)) := D.eval (ξ i) * DPlus.eval (ξ i) - CPlus
    let G := finiteMomentGram s ξ wNext
    let b (j : Fin s) := -(∑ i, w i * D.eval (ξ i) * (dd.eval (ξ i))^2 * ξ i ^ (j : ℕ)) / (ν * CPlus)
    Function.Injective ξ → ν ≠ 0 → CPlus ≠ 0 → G.det ≠ 0 →
    (∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i)) →
    (∀ i, wPlus i = w i * (D.eval (ξ i)) ^ 2 / ν) →
    (∀ i, wNext i = wPlus i * (DPlus.eval (ξ i)) ^ 2 / CPlus) →
    (∀ j : Fin s, (∑ i, wPlus i * DPlus.eval (ξ i) * ξ i ^ (j : ℕ)) = 0) →
    (∀ i, e i = U * dd.eval (ξ i)) →
    generalMonicCoefficients s ξ wNext - d = U^2 • G⁻¹.mulVec b

end RestartedCG
