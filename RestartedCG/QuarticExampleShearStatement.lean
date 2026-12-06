module

public import ProofProject.RestartFourPureNormalPhase

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

/-- The exact polynomial division and two phase identities (S.4.20)–(S.4.21)
for the variation in U at fixed q and a. The constant h is the nonzero
squared polynomial norm in the differentiated phase identity. -/
def PrescribedPureNormalShear : Prop :=
  ∀ (d : RestartFourAlgebraicData) (q a u h : ℝ), q ∈ restartFourQInterval → h ≠ 0 →
    let R := restartFourPureNormalQuotient d q a u
    let r := restartFourPureNormalRemainder d q a u
    let S := X - C a
    let δS (j : ℕ) := -(j : ℝ) * r / h
    R.natDegree ≤ 5 ∧
    restartFourDelta d q * C u = S * R + C r ∧
    (∃! pq : Polynomial.degreeLT ℝ 4 × Polynomial.degreeLT ℝ 4,
      restartFourQ q * pq.1.1 + restartFourP * pq.2.1 = R ∧
      (∀ j : Fin 2,
        C h * C (δS j) + S * (restartFourQ q * pq.1.1 + restartFourP * pq.2.1) =
          restartFourDelta d q * C u + C h * C (δS ((j : ℕ) + 1)))) ∧
    δS 0 = 0 ∧ δS 2 = -2 * r / h

end ForsytheCG