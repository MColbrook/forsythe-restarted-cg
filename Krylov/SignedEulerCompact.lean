module

public import RestartedCG.BareRawCompactSourceExpansionStatement
public import Krylov.SignedEulerLocal
public import RestartedCG.SourceWeightedExpansion

/-! Compact signed Taylor estimate, using the rescaling proof of RestartedCG.BareRawCompactSourceExpansion. -/
@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The weighted expansion on compact subsets of the regular factor chart. -/
def SignedCompactSourceExpansion : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (K : Set (ℝ × GenericWeightedState s))
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (w : RawCoreChart s → Fin (s+2) → ℝ),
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
    IsCompact K →
    (∀ y₀ ∈ K,
    let p₀ := p y₀
    (∀ i, AnalyticAt ℝ (fun q ↦ ξ q i) y₀.1) ∧ (∀ h, AnalyticAt ℝ (fun q ↦ η q h) y₀.1) ∧
    AnalyticAt ℝ c y₀.1 ∧ SpectralPolynomialCoeffAnalyticAt H y₀.1 ∧
    AnalyticAt ℝ w p₀ ∧
    (∀ᶠ x in 𝓝 p₀,
        (∑ i,w x i) = 1 ∧
        (finiteMomentGram s (ξ x.1.1) (w x)).det ≠ 0 ∧
        (finiteMomentGram s (ξ x.1.1) (w₁ x)).det ≠ 0 ∧
        P x * Q x = bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 iU) (cRaw x) (hRaw x) ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x.1.1) (w x) =
          bareCoreFactorState s x.1.2 (x.2 iU) (cRaw x) (hRaw x)) ∧
    (∀ᶠ y in 𝓝 y₀, Function.Injective (ξ y.1) ∧ 0 < c y.1 ∧
       (∀ i, ξ y.1 i ≠ y.2.1) ∧ (∀ i h, ξ y.1 i ≠ η y.1 h) ∧ (∀ h, η y.1 h ≠ y.2.1) ∧
       (P (p y)).eval y.2.1 ≠ 0 ∧ (Q (p y)).eval y.2.1 ≠ 0 ∧
       (∀ h, (C (c y.1) + Δ y.1*H y.1).eval (η y.1 h) = -c y.1))) →
    let g := sourceWeightedRestartField s hs Δ η c (fun qa ↦ P (qa,0)) (fun qa ↦ Q (qa,0)) F
    let raw := F ∘ rawWeightedInput s
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ y ∈ K,
        AnalyticAt ℝ (genericWeightedDefect s raw g n) y ∧
        ‖genericWeightedDefect s raw g n y‖ ≤ C/(n : ℝ)^2 ∧
        ‖fderiv ℝ (genericWeightedDefect s raw g n) y‖ ≤ C/(n : ℝ)^2

theorem signedCompactSourceExpansion : SignedCompactSourceExpansion := by
  intro s hs K ξ η c H w p iU Δ w₁ P Q cRaw hRaw F M hK hLocal g raw
  apply sourceWeightedExpansion s hs Δ η c (fun qa ↦ P (qa,0)) (fun qa ↦ Q (qa,0)) F M K hK
  intro y₀ hy₀
  obtain ⟨hξ,hη,hc,hH,hw,hInv,hGeometry⟩ := hLocal y₀ hy₀
  exact signedLocalSourceData s hs y₀ ξ η c H w hξ hη hc hH hw hInv hGeometry

end RestartedCG
