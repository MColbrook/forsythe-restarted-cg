module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The exact finite Laurent expansion of an operator resolvent on a
generalized eigenvector. -/
def GeneralizedResolvent : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E],
    ∀ (A R : E →L[ℂ] E) (eig z : ℂ) (x : E) (m : ℕ),
      let N := A - eig • (1 : E →L[ℂ] E)
      z ≠ eig → (N^m) x = 0 →
      (∀ v, R ((z • (1 : E →L[ℂ] E) - A) v) = v) →
      R x = ∑ j ∈ Finset.range m, ((z-eig)⁻¹)^(j+1) • (N^j) x

end ForsytheCG
