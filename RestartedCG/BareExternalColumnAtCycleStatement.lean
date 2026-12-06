module

public import RestartedCG.BareExternalClosedFormStatement
public import RestartedCG.BareExternalRegularityStatement
public import RestartedCG.BareCoreReconstructionIdentityStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The normal insertion coefficient at a regular positive core two-cycle follows from the two
restarts and their moment Gram matrices. -/
def BareExternalColumnAtCycle : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (g : Fin 2)
    (a c : ℝ) (H : ℝ[X]),
    let w₁ := generalMonicSquaredWeightMap s ξ w
    let P := canonicalMonicPolynomial s ξ w
    let Q := canonicalMonicPolynomial s ξ w₁
    let iU : Fin s := ⟨0,by omega⟩
    let G (t : ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s) ξ w η (fun h ↦ if h = g then t else 0)
    Function.Injective ξ → 0 < c → (∑ i, w i) = 1 →
    (finiteMomentGram s ξ w).det ≠ 0 → (finiteMomentGram s ξ w₁).det ≠ 0 →
    (∀ i, ξ i ≠ a) → (∀ i, ξ i ≠ η g) → η g ≠ a → P.eval a ≠ 0 → Q.eval a ≠ 0 →
    (∀ i, P.eval (ξ i)*Q.eval (ξ i) = c) → (∀ h, P.eval (η h)*Q.eval (η h) = -c) →
    bareCoreFactorCoordinates s (by omega : 2 ≤ s) ξ w = bareCoreFactorState s a 0 c H →
    HasDerivAt (fun t ↦ (G t).1.2 iU) (externalFactorSlope P Q (η g) a) 0

end RestartedCG
