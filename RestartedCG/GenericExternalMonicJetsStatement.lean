module

public import ProofProject.TwoRestartGenericExternalUvarov
public import ProofProject.FiniteReproducingKernel

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The four monic polynomial variations of the external insertion
calculation, expressed with the reproducing kernels of the two normalized
phase measures. The statement allows arbitrary restart degree and arbitrary
finite spectra with a regular negative-neutral insertion. -/
def GenericExternalMonicJets : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  ∀ (s : ℕ) (ξ w : ι → ℝ) (g : ι) (ν : ℝ),
    let wRaw := twoRestartUnnormalizedNextWeight s ξ w
    let wQ (i : ι) := wRaw i / ν
    let P := canonicalMonicPolynomial s ξ w
    let Q := canonicalMonicPolynomial s ξ wRaw
    let z := twoRestartExternalInsertionDirection w g
    let p := twoRestartGeneralMonicVariation s ξ w z
    let q := twoRestartGeneralMonicVariation s ξ wRaw
      (twoRestartUnnormalizedNextWeightVariation s ξ w z)
    let pOut := twoRestartGeneralMonicVariation s ξ w
      (twoRestartExternalReturnedCoreDirection s ξ w z ν)
    let qOut := twoRestartGeneralMonicVariation s ξ wRaw
      (twoRestartExternalReturnedPartnerDirection s ξ w z ν)
    0 < s → 0 < ν → w g = 0 →
    (finiteMomentGram s ξ w).det ≠ 0 →
    (finiteMomentGram s ξ wRaw).det ≠ 0 →
    (∀ i, w i ≠ 0 → P.eval (ξ i) * Q.eval (ξ i) = ν) →
    P.eval (ξ g) * Q.eval (ξ g) = -ν →
    ∃ K_P K_Q : ℝ[X],
      K_P.natDegree < s ∧ K_Q.natDegree < s ∧
      (∀ j : Fin s, ∑ i, w i * K_P.eval (ξ i) * ξ i ^ (j : ℕ) = ξ g ^ (j : ℕ)) ∧
      (∀ j : Fin s, ∑ i, wQ i * K_Q.eval (ξ i) * ξ i ^ (j : ℕ) = ξ g ^ (j : ℕ)) ∧
      p = C (-P.eval (ξ g)) * K_P ∧
      q = C (3 * P.eval (ξ g)) * K_Q ∧
      pOut = C (-4 * P.eval (ξ g)) * K_P ∧
      qOut = C (4 * P.eval (ξ g)) * K_Q

end RestartedCG
