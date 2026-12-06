module

public import RestartedCG.QuarticExampleWeightedCenter
public import RestartedCG.QuarticExampleScalarToWeightChartExtensionStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The zero-scale expression for the concrete chart, with the logarithmic exterior amplitudes
converted to additive exterior masses. -/
noncomputable def prescribedScalarToWeightChartAtZero (d : RestartFourAlgebraicData)
    (q : ℝ) (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let V := prescribedKwt d q (z 0) ![z 1,z 2,z 3,z 4]
  ![z 0,V 0,V 1,V 2,V 3,prescribedLogCoordinateMass d (q,z) 0,
    prescribedLogCoordinateMass d (q,z) 1]

/-- The real state derivative in the same maximum norms as the two
unscaled state charts. -/
noncomputable def prescribedRealWeightDifferential (d : RestartFourAlgebraicData)
    (q : ℝ) : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  fderiv ℝ (prescribedScalarToWeightChartAtZero d q) (restartFourLeadingEquilibrium d q)

@[simp] theorem prescribedScalarToWeightChartAtZero_center
    (d : RestartFourAlgebraicData) (q : ℝ) :
    prescribedScalarToWeightChartAtZero d q (restartFourLeadingEquilibrium d q) =
      prescribedWeightedCenter d q := by
  unfold prescribedScalarToWeightChartAtZero prescribedWeightedCenter prescribedScaledNormalCenter
  funext i
  fin_cases i <;> simp [restartFourLeadingEquilibrium, prescribedLogCoordinateMass, prescribedChartExterior]

end ForsytheCG
