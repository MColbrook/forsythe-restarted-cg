module

public import ProofProject.TwoRestartGenericExternalPhaseColumn

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- Restrict the two-step shape to the original core, dropping the inserted
coordinate before renormalization. Other zero weights remain zero. -/
noncomputable def genericNormalizedReturnedCore
    {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (ξ w : ι → ℝ) (g : ι) (t : ℝ) : ι → ℝ :=
  let z := twoRestartExternalInsertionDirection w g
  let v := twoRestartUnnormalizedReturnShape s ξ (fun i ↦ w i + t * z i)
  let core (i : ι) := if i = g then 0 else v i
  fun i ↦ core i / ∑ j, core j

/-- The normalization-free Uvarov polynomials are the derivatives of the two monic polynomials of
the normalized returned core. -/
def GenericActualReturnedMonicJets : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  ∀ (s : ℕ) (ξ w : ι → ℝ) (g : ι) (c : ℝ),
    let raw := twoRestartUnnormalizedNextWeight s ξ w
    let P := canonicalMonicPolynomial s ξ w
    let Q := canonicalMonicPolynomial s ξ raw
    let z := twoRestartExternalInsertionDirection w g
    let zP := twoRestartExternalReturnedCoreDirection s ξ w z c
    let zQ := twoRestartExternalReturnedPartnerDirection s ξ w z c
    let pOut := twoRestartGeneralMonicVariation s ξ w zP
    let qOut := twoRestartGeneralMonicVariation s ξ raw zQ
    let W := genericNormalizedReturnedCore s ξ w g
    c ≠ 0 → w g = 0 → (∑ i, w i) = 1 →
    (finiteMomentGram s ξ w).det ≠ 0 →
    (finiteMomentGram s ξ raw).det ≠ 0 →
    (∀ i, w i ≠ 0 → P.eval (ξ i) * Q.eval (ξ i) = c) →
    W 0 = w ∧ ∀ x : ℝ,
      HasDerivAt (fun t ↦ (canonicalMonicPolynomial s ξ (W t)).eval x) (pOut.eval x) 0 ∧
      HasDerivAt (fun t ↦ (canonicalMonicPolynomial s ξ
        (twoRestartUnnormalizedNextWeight s ξ (W t))).eval x) (qOut.eval x) 0

end RestartedCG
