module

public import RestartedCG.ChebyshevStatements
public import ProofProject.Definitions

@[expose] public section


namespace RestartedCG

open ProofProject

/-- Equal-coordinate duplication indexed by the target diagonal matrix. -/
noncomputable def reindexDuplicate {n d : ℕ} (e : Fin n × Fin d ≃ Fin (n * d))
    (v : RealVector n) : RealVector (n * d) :=
  duplicateCoordinates d v ∘ e.symm

/-- Euclidean normalisation of a signed vector, taking the value zero at the zero vector. -/
noncomputable def normalizedVector {n : ℕ} (r : RealVector n) : RealVector n :=
  (euclideanNorm r)⁻¹ • r

/-- A pair of distinct subsequential limits of the source even normalised
residuals remains a pair of distinct limits under coordinate duplication. -/
def duplicateSignedLimitsStatement : Prop :=
  ∀ {n d : ℕ} (e : Fin n × Fin d ≃ Fin (n * d)), 0 < d →
  ∀ (r : ℕ → RealVector n) (v : ℕ → RealVector (n * d)),
    (∀ k, v k = reindexDuplicate e (r k)) →
  ∀ (a b : ℕ → ℕ), StrictMono a → StrictMono b →
  ∀ (u w : RealVector n), u ≠ w →
    ConvergesInEuclideanNorm (fun k ↦ normalizedVector (r (2 * a k))) u →
    ConvergesInEuclideanNorm (fun k ↦ normalizedVector (r (2 * b k))) w →
    reindexDuplicate e u ≠ reindexDuplicate e w ∧
    ConvergesInEuclideanNorm (fun k ↦ normalizedVector (v (2 * a k))) (reindexDuplicate e u) ∧
    ConvergesInEuclideanNorm (fun k ↦ normalizedVector (v (2 * b k))) (reindexDuplicate e w)

end RestartedCG
