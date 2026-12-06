module

public import RestartedCG.QuarticExampleWeightedCenter
public import RestartedCG.QuarticExampleActualTangentBoundsStatement
public import RestartedCG.QuarticExampleWeightNormalLiftBoundsStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The norms of the normal lift, the prescribed equilibrium, and the differential (S.5.10b) in
Euclidean coordinates. -/
def PrescribedConcreteWeightSpectralNorms : Prop :=
  ∀ (hb : RestartFourCriticalAlphaBounds),
    let d := restartFourBranchSelectedData hb
    IsRestartFourAlgebraicHopfCertificate d → ∀ q ∈ restartFourQInterval,
    let a := d.alpha q
    let nStar : Fin 4 → ℝ := ![0, restartFourCriticalB d q 0,
      restartFourCriticalB d q 1, restartFourCriticalB d q 2]
    (∀ (n : Fin 4 → ℝ) (B : ℝ), 0 ≤ B → (∀ j, |n j| ≤ B) → ∀ i : Fin 4,
      |prescribedKwt d q a n i| ≤ (2 : ℝ) ^ 54 * B ∧
      |deriv (fun b ↦ prescribedKwt d q b n i) a| ≤ (2 : ℝ) ^ 70 * B) ∧
    (∀ i : Fin 4, |prescribedScaledNormalCenter d q i| +
        |d.amplitude q 0| + |d.amplitude q 1| < (2 : ℝ) ^ (500001 : ℕ)) ∧
    ∀ L : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7),
      (∀ x, L x 0 = x 0) →
      (∀ (x : EuclideanSpace ℝ (Fin 7)) (j : Fin 4),
        L x (j.succ.castAdd 2) =
          prescribedKwt d q a (fun i : Fin 4 ↦ x (i.succ.castAdd 2)) j +
            x 0 * deriv (fun b ↦ prescribedKwt d q b nStar j) a) →
      (∀ (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 2), L x (Fin.natAdd 5 i) = x (Fin.natAdd 5 i)) →
      ‖L‖ < (2 : ℝ) ^ (5000 : ℕ)

end ForsytheCG
