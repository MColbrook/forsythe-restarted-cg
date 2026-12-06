module

public import RestartedCG.PrescribedCanonicalRealFloquetStatement
public import RestartedCG.PrescribedCanonicalRealFloquetWitnessUniqueStatement
public import RestartedCG.PrescribedCanonicalFloquetForRealOrbitStatement
public import RestartedCG.PrescribedCanonicalPeriodicOrbitShadowStatement
public import RestartedCG.PrescribedCanonicalShadowInWeightChartStatement
public import RestartedCG.CertifiedCanonicalRestartFourConfigurationFromOrbitsStatement
public import RestartedCG.QuarticExampleExactWeightedExpansionStatement
public import RestartedCG.QuarticExampleExactWeightTimeDerivativeStatement
public import RestartedCG.QuarticExampleWeightedCenter
public import ProofProject.RestartFourCertificateAssembly
public import RestartedCG.QuarticExampleActualWeightedHopfNormStatement
public import RestartedCG.PrescribedActualFourierInverseStatement
public import RestartedCG.PrescribedAngularOrbitStatement
public import RestartedCG.PrescribedPhysicalCoordinateTransferStatement
public import RestartedCG.PrescribedAnalyticCenterJacobianStatement
public import RestartedCG.PrescribedHopfNewtonForFieldStatement
public import RestartedCG.PrescribedGlobalWeightedEquilibriumStatement

@[expose] public section


namespace ForsythePrescribed

open ProofProject

theorem prescribedCanonicalRealFloquet : ForsytheCG.PrescribedCanonicalRealFloquet := by
  sorry

theorem prescribedCanonicalRealFloquetWitnessUnique : ForsytheCG.PrescribedCanonicalRealFloquetWitnessUnique := by
  sorry

theorem prescribedCanonicalFloquetForRealOrbit : ForsytheCG.PrescribedCanonicalFloquetForRealOrbit := by
  sorry

theorem prescribedCanonicalPeriodicOrbitShadow : ForsytheCG.PrescribedCanonicalPeriodicOrbitShadow := by
  sorry

theorem prescribedCanonicalShadowInWeightChart : ForsytheCG.PrescribedCanonicalShadowInWeightChart := by
  sorry

theorem certifiedCanonicalRestartFourConfigurationFromOrbits : ForsytheCG.CertifiedCanonicalRestartFourConfigurationFromOrbits := by
  sorry

theorem prescribedExactWeightedExpansion : ForsytheCG.PrescribedExactWeightedExpansion := by
  sorry

theorem prescribedExactWeightTimeDerivative : ForsytheCG.PrescribedExactWeightTimeDerivative := by
  sorry

theorem prescribedWeightedCentersAnalytic : ∀ (hb : RestartFourCriticalAlphaBounds) {d : RestartFourAlgebraicData},
      d = restartFourBranchSelectedData hb → IsRestartFourAlgebraicHopfCertificate d →
      AnalyticOnNhd ℝ (ForsytheCG.prescribedScaledNormalCenter d) restartFourQInterval ∧
      AnalyticOnNhd ℝ (ForsytheCG.prescribedWeightedCenter d) restartFourQInterval := by
  sorry

theorem prescribedActualWeightedHopfNorm : ForsytheCG.PrescribedActualWeightedHopfNorm := by
  sorry

theorem prescribedActualFourierInverse : ForsytheCG.PrescribedActualFourierInverse := by
  sorry

theorem prescribedAngularOrbit : ForsytheCG.PrescribedAngularOrbit := by
  sorry

theorem prescribedPhysicalCoordinateTransfer : ForsytheCG.PrescribedPhysicalCoordinateTransfer := by
  sorry

theorem prescribedAnalyticCenterJacobian : ForsytheCG.PrescribedAnalyticCenterJacobian := by
  sorry

theorem prescribedHopfNewtonForField : ForsytheCG.PrescribedHopfNewtonForField := by
  sorry

theorem prescribedGlobalWeightedEquilibrium : ForsytheCG.PrescribedGlobalWeightedEquilibrium := by
  sorry

end ForsythePrescribed
