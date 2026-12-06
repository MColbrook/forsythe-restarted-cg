module

public import RestartedCG.BareCoreFactorChartAnalyticStatement
public import ProofProject.SpectralAnalyticPolynomialFamilies
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- Read the actual derivative of U from the product derivatives at
two core nodes. The changing recovery root contributes no first-order
term since the base U vanishes. -/
def BareCoreNormalCoordinateJet : Prop :=
  ∀ (s : ℕ) (ξ : Fin (s+2) → ℝ) (a U Ccurve : ℝ → ℝ) (D DPlus : ℝ → ℝ[X])
    (S : ℝ[X]) (Cg Ag : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let dd (t : ℝ) := corePolynomialDividedDifference Δ (a t)
    Function.Injective ξ → Δ.eval (a 0) ≠ 0 → U 0 = 0 →
    AnalyticAt ℝ a 0 → DifferentiableAt ℝ U 0 →
    (∀ i, HasDerivAt (fun t ↦ (D t).eval (ξ i) * (DPlus t).eval (ξ i)) (S.eval (ξ i)) 0) →
    (∀ i, S.eval (ξ i) = Cg + Ag * (dd 0).eval (ξ i)) →
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (D t).eval (ξ i) * (DPlus t).eval (ξ i) =
      Ccurve t + U t * (dd t).eval (ξ i)) →
    HasDerivAt U Ag 0

end RestartedCG
