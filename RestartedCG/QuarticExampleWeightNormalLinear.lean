module

public import RestartedCG.QuarticExampleWeightedCenter

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

/-- At a fixed recovery root the four normal rows are linear in the
scalar perturbation, by the explicit finite interpolation formula. -/
theorem prescribedKwt_affine (d : RestartFourAlgebraicData) (q a t : ℝ)
    (n m : Fin 4 → ℝ) (i : Fin 4) :
    prescribedKwt d q a (n + t • m) i =
      prescribedKwt d q a n i + t * prescribedKwt d q a m i := by
  simp [prescribedKwt, prescribedWeightNormalLift, prescribedCoreWeightVariation,
    prescribedIncomingLift, prescribedLiftNodalValue, eval_mul, eval_C,
    Fin.sum_univ_four]
  ring

end ForsytheCG
