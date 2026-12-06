module

public import RestartedCG.QuarticExampleWeightNormalLiftStatement
public import RestartedCG.QuarticExampleLiftCoefficientBounds
public import ProofProject.RestartFourLeadingField

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The explicit normal lift in the supplement's scalar coordinate order
`(u,B_C,B_0,B_1)`. -/
noncomputable def prescribedKwt (d : RestartFourAlgebraicData)
    (q a : ℝ) (n : Fin 4 → ℝ) : Fin 4 → ℝ :=
  prescribedWeightNormalLift d q a (prescribedIncomingLift d q a (n 0) (n 2) (n 3) (n 1)) (n 1)

noncomputable def prescribedScaledNormalCenter (d : RestartFourAlgebraicData)
    (q : ℝ) : Fin 4 → ℝ :=
  prescribedKwt d q (d.alpha q) ![0, restartFourCriticalB d q 0,
    restartFourCriticalB d q 1, restartFourCriticalB d q 2]

/-- The prescribed S.4.2e and S.6 center, as a seven-component vector in
weight coordinates with additive exterior masses. -/
noncomputable def prescribedWeightedCenter (d : RestartFourAlgebraicData)
    (q : ℝ) : Fin 7 → ℝ :=
  let s := prescribedScaledNormalCenter d q
  ![d.alpha q, s 0, s 1, s 2, s 3, d.amplitude q 0, d.amplitude q 1]

end ForsytheCG
