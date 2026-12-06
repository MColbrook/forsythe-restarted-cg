module

public import RestartedCG.GenericCoreQuadraticCoefficientsStatement
public import RestartedCG.GenericCoreQuadraticFactorChangeStatement
public import RestartedCG.GenericCoreQuadraticScalarChangeStatement
public import ProofProject.TwoRestartFactorCoordinateJacobian

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- Exact pure-core remainder formulas for the unscaled two-restart return. The input moment
identities are the three consecutive core charts. All remainder factors retain their actual
Gram, polynomial, and energy denominators. -/
def GenericCorePureReturn : Prop :=
  ∀ (s : ℕ) (ξ w wPlus wNext : Fin (s + 2) → ℝ)
    (d dPlus : Fin s → ℝ) (a aPlus aNext ν CPlus CNext : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let D := generalMonicPolynomial s d
    let DPlus := generalMonicPolynomial s dPlus
    let DNext := canonicalMonicPolynomial s ξ wNext
    let Q := ((X - C a) * D * DPlus) /ₘ Δ
    let QPlus := ((X - C aPlus) * DPlus * DNext) /ₘ Δ
    let U := Q.eval a
    let UPlus := QPlus.eval aPlus
    let H := Q /ₘ (X - C a)
    let HPlus := QPlus /ₘ (X - C aPlus)
    let dd := corePolynomialDividedDifference Δ a
    let G := finiteMomentGram s ξ wNext
    let b (j : Fin s) := -(∑ i, w i * D.eval (ξ i) * (dd.eval (ξ i))^2 * ξ i ^ (j : ℕ)) / (ν * CPlus)
    let R := twoRestartLowerVariationPolynomial (G⁻¹.mulVec b)
    let T := DPlus * R
    let URem := (T %ₘ Δ).coeff (s + 1)
    let J (i : Fin (s + 2)) := dd.eval (ξ i) + U * T.eval (ξ i)
    let E := (∑ i, wPlus i * (J i)^2) / CPlus
    let K := Δ.eval a / CPlus
    let A := URem * Δ.eval aPlus / CNext +
      K * dd.eval aPlus / CNext - U * Δ.eval a * E / (CPlus * CNext)
    4 ≤ s → Function.Injective ξ → 0 < ν → 0 < CPlus → 0 < CNext → G.det ≠ 0 →
    (∑ i, wPlus i) = 1 →
    (∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i)) →
    (∀ i, wPlus i * DPlus.eval (ξ i) = CPlus * (ξ i - aPlus) / Δ.derivative.eval (ξ i)) →
    (∀ i, wNext i * DNext.eval (ξ i) = CNext * (ξ i - aNext) / Δ.derivative.eval (ξ i)) →
    (∀ i, wPlus i = w i * (D.eval (ξ i)) ^ 2 / ν) →
    (∀ i, wNext i = wPlus i * (DPlus.eval (ξ i)) ^ 2 / CPlus) →
    (∀ v : ℝ[X], v.natDegree < s → ∑ i, wPlus i * DPlus.eval (ξ i) * v.eval (ξ i) = 0) →
    (∑ i, wPlus i * DPlus.eval (ξ i)^2) = CPlus →
    (∑ i, wNext i * DNext.eval (ξ i)^2) = CNext →
    DNext - D = U^2 • R ∧ HPlus - H = U^2 • (T /ₘ Δ) ∧ UPlus - U = U^2 * URem ∧
      CNext - CPlus = U^2 * E ∧ aNext - a = 2 * U * K + U^2 * A

end RestartedCG
