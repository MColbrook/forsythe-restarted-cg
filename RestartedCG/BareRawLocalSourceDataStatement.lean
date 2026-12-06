module

public import RestartedCG.BareRawChartFromFamilyStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- Local coefficients of the return in the unscaled chart of a regular core family. -/
def BareRawLocalSourceData : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (y₀ : ℝ × GenericWeightedState s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (w : RawCoreChart s → Fin (s+2) → ℝ),
    let p₀ : RawCoreChart s := ((y₀.1,y₀.2.1),0)
    let p (y : ℝ × GenericWeightedState s) : RawCoreChart s := ((y.1,y.2.1),0)
    let iU : Fin s := ⟨0,by omega⟩
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    let w₁ (x : RawCoreChart s) := generalMonicSquaredWeightMap s (ξ x.1.1) (w x)
    let P (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w x)
    let Q (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w₁ x)
    let cRaw := bareRawFactorC s hs c
    let hRaw := bareRawFactorH s hs H
    let F := bareRawRestart s hs ξ η c H w
    let M := bareRawRestartMultiplier s ξ η w
    (∀ i, AnalyticAt ℝ (fun q ↦ ξ q i) y₀.1) → (∀ h, AnalyticAt ℝ (fun q ↦ η q h) y₀.1) →
    AnalyticAt ℝ c y₀.1 → SpectralPolynomialCoeffAnalyticAt H y₀.1 →
    AnalyticAt ℝ w p₀ →
    (∀ᶠ x in 𝓝 p₀,
        (∑ i,w x i) = 1 ∧ (∀ i, 0 < w x i) ∧
        (finiteMomentGram s (ξ x.1.1) (w x)).det ≠ 0 ∧
        (finiteMomentGram s (ξ x.1.1) (w₁ x)).det ≠ 0 ∧
        P x * Q x = bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 iU) (cRaw x) (hRaw x) ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x.1.1) (w x) =
          bareCoreFactorState s x.1.2 (x.2 iU) (cRaw x) (hRaw x)) →
    (∀ᶠ y in 𝓝 y₀, Function.Injective (ξ y.1) ∧ 0 < c y.1 ∧
       (∀ i, ξ y.1 i ≠ y.2.1) ∧ (∀ i h, ξ y.1 i ≠ η y.1 h) ∧ (∀ h, η y.1 h ≠ y.2.1) ∧
       (P (p y)).eval y.2.1 ≠ 0 ∧ (Q (p y)).eval y.2.1 ≠ 0 ∧
       (∀ h, (C (c y.1) + Δ y.1*H y.1).eval (η y.1 h) = -c y.1)) →
    SourceWeightedLocalData s hs Δ η c (fun qa ↦ P (qa,0)) (fun qa ↦ Q (qa,0)) F M y₀

end RestartedCG
