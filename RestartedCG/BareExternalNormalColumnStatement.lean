module

public import RestartedCG.BareExternalLineCoreIdentityStatement
public import RestartedCG.BareCoreNormalCoordinateJetStatement
public import RestartedCG.GenericExternalReturnedFactorJetStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The normal-coordinate column for insertion of an exterior mass, expressed through the
polynomial variation under the restart. -/
def BareExternalNormalColumn : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (g : Fin 2)
    (a : ℝ) (S : ℝ[X]) (Cg Ag : ℝ),
    let nd := Sum.elim ξ η
    let Δ := Lagrange.nodal Finset.univ ξ
    let w₀ := bareFullWeights s w 0
    let z := (Sum.inr g : BareFullNodes s)
    let e (t : ℝ) (h : Fin 2) := if h = g then t else 0
    let W (t : ℝ) := bareFullWeights s w (e t)
    let W₁ (t : ℝ) := generalMonicSquaredWeightMap s nd (W t)
    let W₂ (t : ℝ) := generalMonicSquaredWeightMap s nd (W₁ t)
    let V (t : ℝ) := bareNormalizedCore s (W₂ t)
    let V₁ (t : ℝ) := generalMonicSquaredWeightMap s ξ (V t)
    let F (t : ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s) ξ w η (e t)
    let iU : Fin s := ⟨0,by omega⟩
    let G (t : ℝ) := genericNormalizedReturnedCore s nd w₀ z t
    let D (t : ℝ) := canonicalMonicPolynomial s nd (G t)
    let DPlus (t : ℝ) := canonicalMonicPolynomial s nd (twoRestartUnnormalizedNextWeight s nd (G t))
    Function.Injective ξ → Δ.eval a ≠ 0 →
    (F 0).1.1 = a → (F 0).1.2 iU = 0 →
    AnalyticAt ℝ F 0 →
    (∀ i, HasDerivAt (fun t ↦ (D t).eval (ξ i)*(DPlus t).eval (ξ i)) (S.eval (ξ i)) 0) →
    (∀ i, S.eval (ξ i) = Cg+Ag*(corePolynomialDividedDifference Δ a).eval (ξ i)) →
    (∀ᶠ t in 𝓝 (0 : ℝ),
      canonicalMonicEnergy s nd (W t) ≠ 0 ∧
      canonicalMonicEnergy s nd (W₁ t) ≠ 0 ∧
      (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (W t))).det ≠ 0 ∧
      (finiteMomentGram s nd (W₁ t)).det ≠ 0 ∧
      0 < canonicalMonicEnergy s ξ (V t) ∧
      0 < canonicalMonicEnergy s ξ (V₁ t) ∧
      (finiteMomentGram s ξ (V t)).det ≠ 0 ∧
      (finiteMomentGram s ξ (V₁ t)).det ≠ 0 ∧
      (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (bareFullWeights s (V t) 0))).det ≠ 0) →
    HasDerivAt (fun t ↦ (F t).1.2 iU) Ag 0

end RestartedCG
