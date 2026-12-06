module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Polynomial ProofProject
open scoped BigOperators

namespace RestartedCG

/-- Regard weights on a retained finite set as weights on all the nodes. -/
def extendWeightsByZero {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ↥S → ℝ) : ι → ℝ :=
  fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else 0

/-- Extending by zero preserves the canonical Gram system, its
polynomials and energies, and the exact one- and two-restart maps. -/
def CanonicalZeroExtension.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (s : ℕ)
    (lam : ι → ℝ) (v : ↥S → ℝ),
    let E := extendWeightsByZero S
    let mu := fun i : ↥S ↦ lam i
    let T := generalSquaredWeightMap s lam
    let T' := generalSquaredWeightMap s mu
    (∀ f : ι → ℝ, (∑ i, E v i * f i) = ∑ i : ↥S, v i * f i) ∧
    finiteMomentGram s lam (E v) = finiteMomentGram s mu v ∧
    generalMonicCoefficients s lam (E v) = generalMonicCoefficients s mu v ∧
    canonicalMonicPolynomial s lam (E v) = canonicalMonicPolynomial s mu v ∧
    canonicalResidualPolynomial s lam (E v) = canonicalResidualPolynomial s mu v ∧
    canonicalMonicEnergy s lam (E v) = canonicalMonicEnergy s mu v ∧
    canonicalResidualEnergy s lam (E v) = canonicalResidualEnergy s mu v ∧
    T (E v) = E (T' v) ∧ T (T (E v)) = E (T' (T' v))

end RestartedCG
