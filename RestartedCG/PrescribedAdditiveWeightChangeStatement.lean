module

public import RestartedCG.PrescribedWeightedBranchSpectralDataStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The differential (S.5.10b) in the maximum norm. -/
def HasPrescribedAdditiveWeightRows (d : RestartFourAlgebraicData) (q : ℝ)
    (M : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)) : Prop :=
  let a := d.alpha q
  let nStar : Fin 4 → ℝ := ![0,restartFourCriticalB d q 0,restartFourCriticalB d q 1,restartFourCriticalB d q 2]
  (∀ x, M x 0 = x 0) ∧
  (∀ (x : Fin 7 → ℝ) (j : Fin 4),
    M x (j.succ.castAdd 2) =
      prescribedKwt d q a (fun i : Fin 4 ↦ x (i.succ.castAdd 2)) j +
        x 0 * deriv (fun b ↦ prescribedKwt d q b nStar j) a) ∧
  ∀ (x : Fin 7 → ℝ) (i : Fin 2), M x (Fin.natAdd 5 i) = x (Fin.natAdd 5 i)

/-- The additive chart differential and its logarithmic counterpart
are injections, and the additive differential has the prescribed norm. -/
def PrescribedAdditiveWeightChange : Prop :=
  ∀ hb : RestartFourCriticalAlphaBounds,
    let d := restartFourBranchSelectedData hb
    IsRestartFourAlgebraicHopfCertificate d → ∀ q ∈ restartFourQInterval,
    ∀ L : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ),
    let M := prescribedAdditiveWeightDifferential L (d.amplitude q)
    let e := prescribedStateEquiv
    HasPrescribedAdditiveWeightRows d q M →
    (∀ n, prescribedKwt d q (d.alpha q) n = 0 → n = 0) →
    Function.Injective L ∧
    ∀ x : EuclideanSpace ℝ (Fin 7), ‖e (M (e.symm x))‖ ≤ (2:ℝ)^5000*‖x‖

end ForsytheCG
