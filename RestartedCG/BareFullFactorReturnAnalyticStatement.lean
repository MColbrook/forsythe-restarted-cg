module

public import RestartedCG.BareCoreFactorChartAnalyticStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

abbrev BareFullNodes (s : ℕ) := Sum (Fin (s+2)) (Fin 2)

/-- The two external masses have their actual values, and the core
measure consists of the remaining mass times its normalized profile. -/
noncomputable def bareFullWeights (s : ℕ) (w : Fin (s+2) → ℝ) (e : Fin 2 → ℝ) :
    BareFullNodes s → ℝ :=
  Sum.elim (fun i ↦ (1 - ∑ h, e h) * w i) e

/-- Normalize the restriction to the core nodes. -/
noncomputable def bareNormalizedCore (s : ℕ) (w : BareFullNodes s → ℝ) : Fin (s+2) → ℝ :=
  fun i ↦ w (.inl i) / ∑ j : Fin (s+2), w (.inl j)

/-- The two-restart chart output from a normalized core and two external masses at the specified
nodes. -/
noncomputable def bareFullFactorReturn (s : ℕ) (hs : 2 ≤ s)
    (ξ w : Fin (s+2) → ℝ) (η e : Fin 2 → ℝ) : (ℝ × (Fin s → ℝ)) × (Fin 2 → ℝ) :=
  let nodes := Sum.elim ξ η
  let W := bareFullWeights s w e
  let W₁ := generalMonicSquaredWeightMap s nodes W
  let W₂ := generalMonicSquaredWeightMap s nodes W₁
  (bareCoreFactorCoordinates s hs ξ (bareNormalizedCore s W₂), fun h ↦ W₂ (.inr h))

/-- Joint analyticity of the return in the factor chart on the regular domain. The determinant and
energy assumptions are those of the exact two full restarts and the two core polynomials used
for decoding. -/
def BareFullFactorReturnAnalytic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 2 ≤ s) (ξ w : E → Fin (s+2) → ℝ) (η e : E → Fin 2 → ℝ) (p : E),
    let nodes (x : E) := Sum.elim (ξ x) (η x)
    let W (x : E) := bareFullWeights s (w x) (e x)
    let W₁ (x : E) := generalMonicSquaredWeightMap s (nodes x) (W x)
    let W₂ (x : E) := generalMonicSquaredWeightMap s (nodes x) (W₁ x)
    let V (x : E) := bareNormalizedCore s (W₂ x)
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    (∀ i, AnalyticAt ℝ (fun x ↦ w x i) p) →
    (∀ h, AnalyticAt ℝ (fun x ↦ η x h) p) →
    (∀ h, AnalyticAt ℝ (fun x ↦ e x h) p) →
    (finiteMomentGram s (nodes p) (W p)).det ≠ 0 →
    canonicalMonicEnergy s (nodes p) (W p) ≠ 0 →
    (finiteMomentGram s (nodes p) (W₁ p)).det ≠ 0 →
    canonicalMonicEnergy s (nodes p) (W₁ p) ≠ 0 →
    (∑ j : Fin (s+2), W₂ p (.inl j)) ≠ 0 →
    (finiteMomentGram s (ξ p) (V p)).det ≠ 0 →
    (finiteMomentGram s (ξ p) (generalMonicSquaredWeightMap s (ξ p) (V p))).det ≠ 0 →
    canonicalMonicEnergy s (ξ p) (V p) ≠ 0 →
    AnalyticAt ℝ (fun x ↦ bareFullFactorReturn s hs (ξ x) (w x) (η x) (e x)) p

end RestartedCG
