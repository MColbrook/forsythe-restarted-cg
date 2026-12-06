module

public import RestartedCG.SourceWeightedExpansionStatement
public import RestartedCG.BareCoreInverseChartStatement
public import RestartedCG.BareFullReturnAnalyticAtCoreStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The unscaled affine core coordinates and the physical restart. -/
noncomputable def bareRawFactorC (s : ℕ) (hs : 4 ≤ s) (c : ℝ → ℝ) (x : RawCoreChart s) :=
  c x.1.1 + x.2 ⟨1,by omega⟩
noncomputable def bareRawFactorH (s : ℕ) (hs : 4 ≤ s) (H : ℝ → ℝ[X]) (x : RawCoreChart s) :=
  H x.1.1 + twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ x.2 ⟨j.val+2,by omega⟩)
noncomputable def bareRawBaseline (s : ℕ) (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (q : ℝ) :=
  (bareCoreFactorState s 0 0 (c q) (H q)).2
noncomputable def bareRawRestart (s : ℕ) (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ)
    (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (x : RawRestartInput s) : GenericWeightedState s :=
  let G := bareFullFactorReturn s (by omega : 2 ≤ s) (ξ x.1.1.1) (w x.1) (η x.1.1.1) x.2
  (G.1.1,G.1.2-bareRawBaseline s c H x.1.1.1,G.2)
noncomputable def bareRawRestartMultiplier (s : ℕ) (ξ : ℝ → Fin (s+2) → ℝ)
    (η : ℝ → Fin 2 → ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (x : RawRestartInput s) : Fin 2 → ℝ :=
  bareExternalMassMultiplier s (ξ x.1.1.1) (w x.1) (η x.1.1.1) x.2

/-- Exact affine coordinates in the actual unscaled chart and the local
analytic inverse from the bare monic pair. -/
def BareRawChartFromFamily : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (q₀ a₀ : ℝ) (ξ : ℝ → Fin (s+2) → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (P₀ Q₀ : ℝ[X]),
    let p₀ : RawCoreChart s := ((q₀,a₀),0)
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    let iU : Fin s := ⟨0,by omega⟩
    let cRaw := bareRawFactorC s hs c
    let hRaw := bareRawFactorH s hs H
    (∀ i, AnalyticAt ℝ (fun q ↦ ξ q i) q₀) → AnalyticAt ℝ c q₀ →
    SpectralPolynomialCoeffAnalyticAt H q₀ →
    (∀ᶠ q in 𝓝 q₀, IsMonicOfDegree (H q) (s-2)) →
    IsMonicOfDegree P₀ s → IsMonicOfDegree Q₀ s → IsCoprime P₀ Q₀ →
    C (c q₀)+Δ q₀*H q₀ = P₀*Q₀ → Function.Injective (ξ q₀) → 0 < c q₀ →
    (∀ i, P₀.eval (ξ q₀ i) ≠ 0) →
    (∀ i, 0 < (ξ q₀ i-a₀)/(P₀.eval (ξ q₀ i)*(Δ q₀).derivative.eval (ξ q₀ i))) →
    ∃ w : RawCoreChart s → Fin (s+2) → ℝ,
      let P (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w x)
      let w₁ (x : RawCoreChart s) := generalMonicSquaredWeightMap s (ξ x.1.1) (w x)
      let Q (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w₁ x)
      AnalyticAt ℝ w p₀ ∧ P p₀ = P₀ ∧ Q p₀ = Q₀ ∧
      (∀ᶠ x in 𝓝 p₀,
        (∑ i,w x i) = 1 ∧ (∀ i, 0 < w x i) ∧
        (finiteMomentGram s (ξ x.1.1) (w x)).det ≠ 0 ∧
        (finiteMomentGram s (ξ x.1.1) (w₁ x)).det ≠ 0 ∧
        P x * Q x = bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 iU) (cRaw x) (hRaw x) ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x.1.1) (w x) =
          bareCoreFactorState s x.1.2 (x.2 iU) (cRaw x) (hRaw x))

end RestartedCG
