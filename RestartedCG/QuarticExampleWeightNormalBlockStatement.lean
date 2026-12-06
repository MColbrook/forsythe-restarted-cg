module

public import ProofProject.GeneralMomentGramInverse

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

def prescribedCoreNormalIndex (j : Fin 4) : Fin 6 := ⟨j.val + 1, by omega⟩

/-- The four normal rows in (S.5.7) detect every nonzero polynomial
perturbation. The two differentiated moment equations are the identities
for the weight variation and the tangent to the fixed family. -/
def PrescribedWeightNormalKernel : Prop :=
  ∀ (ξ w δ s A : Fin 6 → ℝ) (p : Fin 4 → ℝ),
    Function.Injective ξ → (∀ i, 0 < w i) → s 0 ≠ 0 →
    (∑ i, δ i) = 0 → (∑ i, s i) = 0 →
    (∀ j : Fin 4, δ (prescribedCoreNormalIndex j) -
      (s (prescribedCoreNormalIndex j) / s 0) * δ 0 = 0) →
    (∀ j : Fin 4, (∑ i, s i * A i * ξ i ^ (j : ℕ)) = 0) →
    (∀ j : Fin 4, (∑ i, δ i * A i * ξ i ^ (j : ℕ)) +
      (∑ i, w i * (∑ l : Fin 4, p l * ξ i ^ (l : ℕ)) * ξ i ^ (j : ℕ)) = 0) →
    (∀ i, δ i = (δ 0 / s 0) * s i) ∧ p = 0

end ForsytheCG
