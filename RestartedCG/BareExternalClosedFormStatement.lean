module

public import RestartedCG.BareExternalNormalColumnStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The C.3 normal insertion column of the physical restart at a
negative-neutral core two-cycle. The eventual assumptions are the
nonvanishing determinants and positive energies of the regular chart. -/
def BareExternalClosedForm : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (g : Fin 2) (a c : ℝ),
    let nd := Sum.elim ξ η
    let Δ := Lagrange.nodal Finset.univ ξ
    let w₀ := bareFullWeights s w 0
    let raw := twoRestartUnnormalizedNextWeight s nd w₀
    let wQ (i : Fin (s+2)) := raw (.inl i) / c
    let P := canonicalMonicPolynomial s nd w₀
    let Q := canonicalMonicPolynomial s nd raw
    let h := η g
    let e (t : ℝ) (h : Fin 2) := if h = g then t else 0
    let W (t : ℝ) := bareFullWeights s w (e t)
    let W₁ (t : ℝ) := generalMonicSquaredWeightMap s nd (W t)
    let W₂ (t : ℝ) := generalMonicSquaredWeightMap s nd (W₁ t)
    let V (t : ℝ) := bareNormalizedCore s (W₂ t)
    let V₁ (t : ℝ) := generalMonicSquaredWeightMap s ξ (V t)
    let F (t : ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s) ξ w η (e t)
    let iU : Fin s := ⟨0,by omega⟩
    Function.Injective ξ → Δ.eval a ≠ 0 → 0 < c → (∑ i, w i) = 1 →
    (∀ i, ξ i ≠ a) → (∀ i, ξ i ≠ h) → h ≠ a →
    P.eval a ≠ 0 → Q.eval a ≠ 0 →
    (finiteMomentGram s nd w₀).det ≠ 0 → (finiteMomentGram s nd raw).det ≠ 0 →
    (∀ i, P.eval (ξ i) * Q.eval (ξ i) = c) → P.eval h * Q.eval h = -c →
    (∀ i, w i * P.eval (ξ i) = c*(ξ i-a)/Δ.derivative.eval (ξ i)) →
    (∀ i, wQ i * Q.eval (ξ i) = c*(ξ i-a)/Δ.derivative.eval (ξ i)) →
    (F 0).1.1 = a → (F 0).1.2 iU = 0 → AnalyticAt ℝ F 0 →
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
    HasDerivAt (fun t ↦ (F t).1.2 iU) (externalFactorSlope P Q h a) 0

end RestartedCG
