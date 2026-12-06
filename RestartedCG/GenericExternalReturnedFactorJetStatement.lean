module

public import RestartedCG.GenericActualReturnedMonicJetsStatement
public import RestartedCG.GenericExternalMonicJetsStatement
public import RestartedCG.GenericExternalFactorProductStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The derivatives of the two actual returned-core monic polynomials and
their product, in the explicit coordinates of the external-mass calculation. -/
def GenericExternalReturnedFactorJet : Prop :=
  ∀ (s : ℕ) (ξ w₀ : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (g : Fin 2) (a c : ℝ),
    let nodes := Sum.elim ξ η
    let w : Sum (Fin (s+2)) (Fin 2) → ℝ := Sum.elim w₀ (fun _ ↦ 0)
    let z := (Sum.inr g : Sum (Fin (s+2)) (Fin 2))
    let wRaw := twoRestartUnnormalizedNextWeight s nodes w
    let wQ (i : Fin (s+2)) := wRaw (Sum.inl i) / c
    let P := canonicalMonicPolynomial s nodes w
    let Q := canonicalMonicPolynomial s nodes wRaw
    let Δ := Lagrange.nodal Finset.univ ξ
    let h := η g
    let K_P := externalCoreKernel Δ P a h c
    let K_Q := externalCoreKernel Δ Q a h c
    let p_g := C (-4 * P.eval h) * K_P
    let q_g := C (4 * P.eval h) * K_Q
    let S_g := Q * p_g + P * q_g
    let C_g := 4 * P.eval h * (P.eval h - Q.eval h)
    let A_g := externalFactorSlope P Q h
    let W := genericNormalizedReturnedCore s nodes w z
    0 < s → 0 < c → Function.Injective ξ → (∑ i, w₀ i) = 1 →
    (∀ i, ξ i ≠ a) → (∀ i, ξ i ≠ h) → h ≠ a →
    P.eval a ≠ 0 → Q.eval a ≠ 0 →
    (finiteMomentGram s nodes w).det ≠ 0 → (finiteMomentGram s nodes wRaw).det ≠ 0 →
    (∀ i, P.eval (ξ i) * Q.eval (ξ i) = c) → P.eval h * Q.eval h = -c →
    (∀ i, w₀ i * P.eval (ξ i) = c * (ξ i - a) / Δ.derivative.eval (ξ i)) →
    (∀ i, wQ i * Q.eval (ξ i) = c * (ξ i - a) / Δ.derivative.eval (ξ i)) →
    W 0 = w ∧
    (∀ x, HasDerivAt (fun t ↦ (canonicalMonicPolynomial s nodes (W t)).eval x) (p_g.eval x) 0 ∧
      HasDerivAt (fun t ↦ (canonicalMonicPolynomial s nodes
        (twoRestartUnnormalizedNextWeight s nodes (W t))).eval x) (q_g.eval x) 0) ∧
    (∀ x, x ≠ a → P.eval x ≠ 0 → Q.eval x ≠ 0 →
      S_g.eval x = (P.eval x * Q.eval x / c) *
        (C_g + (Δ.eval x * A_g x - Δ.eval a * A_g a) / (x-a)))

end RestartedCG
