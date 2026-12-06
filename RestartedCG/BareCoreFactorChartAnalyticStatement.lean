module

public import RestartedCG.GenericCoreNumeratorStatement
public import ProofProject.TwoRestartFactorCoordinateReconstruction
public import ProofProject.GeneralSquaredWeightJointAnalyticity
public import ProofProject.FiniteNodalPolynomialAnalyticity

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The root of the numerator, expressed directly using the barycentric
residues and the nodal products with one node removed. -/
noncomputable def bareCoreRecoveryRoot (s : ℕ) (ξ w : Fin (s + 2) → ℝ) : ℝ :=
  let P := canonicalMonicPolynomial s ξ w
  (-(∑ i, w i * P.eval (ξ i) * (Lagrange.nodal (Finset.univ.erase i) ξ).eval 0)) /
    canonicalMonicEnergy s ξ w

/-- The forward chart on a finite positive core, defined wherever the relevant moments are
regular. Its vector consists of U, C and the free coefficients of the monic quotient. -/
noncomputable def bareCoreFactorCoordinates (s : ℕ) (hs : 2 ≤ s)
    (ξ w : Fin (s + 2) → ℝ) : ℝ × (Fin s → ℝ) :=
  let a := bareCoreRecoveryRoot s ξ w
  let P := canonicalMonicPolynomial s ξ w
  let PPlus := canonicalMonicPolynomial s ξ (generalMonicSquaredWeightMap s ξ w)
  (a, twoRestartPhaseFactorCoordinates hs (Lagrange.nodal Finset.univ ξ) a P PPlus)

def BareCoreNumeratorRootIdentity : Prop :=
  ∀ (s : ℕ) (ξ w : Fin (s + 2) → ℝ), Function.Injective ξ →
    bareCoreRecoveryRoot s ξ w =
      -(genericCoreNumerator s ξ w (canonicalMonicPolynomial s ξ w)).coeff 0 /
        canonicalMonicEnergy s ξ w

/-- Joint analyticity of the actual forward chart for any analytic
parameterization of the nodes and weights. -/
def BareCoreFactorChartAnalytic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 2 ≤ s) (ξ w : E → Fin (s + 2) → ℝ) (p : E),
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    (∀ i, AnalyticAt ℝ (fun x ↦ w x i) p) →
    (finiteMomentGram s (ξ p) (w p)).det ≠ 0 →
    (finiteMomentGram s (ξ p) (generalMonicSquaredWeightMap s (ξ p) (w p))).det ≠ 0 →
    canonicalMonicEnergy s (ξ p) (w p) ≠ 0 →
    AnalyticAt ℝ (fun x ↦ bareCoreFactorCoordinates s hs (ξ x) (w x)) p

end RestartedCG
