module

public import RestartedCG.GenericCoreAnalyticRecoveryStatement
public import RestartedCG.GenericCoreNumeratorStatement
public import ProofProject.GeneralSquaredWeightFirstJet
public import ProofProject.SpectralAnalyticPolynomialFamilies

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject
open scoped BigOperators Topology

/-- The common numerator over the monic nodal polynomial. -/
noncomputable def coreNodalResiduePolynomial (s : ℕ) (ξ v : Fin (s + 2) → ℝ) : ℝ[X] :=
  ∑ i, C (v i) * Lagrange.nodal (Finset.univ.erase i) ξ

/-- The forward coordinate map on the core weights. The scalar recovery root is the negative
constant coefficient of the numerator divided by the incoming monic energy. -/
noncomputable def genericCoreForwardChart (s : ℕ) (ξ w : Fin (s + 2) → ℝ) : GenericCoreCoordinates s :=
  let Δ := Lagrange.nodal Finset.univ ξ
  let D := canonicalMonicPolynomial s ξ w
  let wplus := generalMonicSquaredWeightMap s ξ w
  let Dplus := canonicalMonicPolynomial s ξ wplus
  let ν := canonicalMonicEnergy s ξ w
  let Cplus := canonicalMonicEnergy s ξ wplus
  let N := coreNodalResiduePolynomial s ξ (fun i ↦ w i * D.eval (ξ i))
  let a := -N.eval 0 / ν
  let F := ((X - C a) * D * Dplus) /ₘ Δ
  (a, F.eval a, Cplus, fun j ↦ (F /ₘ (X - C a)).coeff j)

/-- The exact chart coordinates are jointly analytic for arbitrary analytic
nodal and weight families at every regular base point. -/
def genericCoreForwardChartStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (s : ℕ) (ξ w : E → Fin (s + 2) → ℝ) (x : E),
      let wplus := generalMonicSquaredWeightMap s (ξ x) (w x)
      4 ≤ s → (∀ i, AnalyticAt ℝ (fun y ↦ ξ y i) x) →
      (∀ i, AnalyticAt ℝ (fun y ↦ w y i) x) →
      (finiteMomentGram s (ξ x) (w x)).det ≠ 0 →
      canonicalMonicEnergy s (ξ x) (w x) ≠ 0 →
      (finiteMomentGram s (ξ x) wplus).det ≠ 0 →
      AnalyticAt ℝ (fun y ↦ genericCoreForwardChart s (ξ y) (w y)) x

/-- The finite residue sum equals the interpolation numerator at all
distinct core nodes, hence also as a polynomial. -/
def coreNodalResiduePolynomialStatement : Prop :=
  ∀ (s : ℕ) (ξ w : Fin (s + 2) → ℝ) (D : ℝ[X]), Function.Injective ξ →
    coreNodalResiduePolynomial s ξ (fun i ↦ w i * D.eval (ξ i)) = genericCoreNumerator s ξ w D

end RestartedCG
