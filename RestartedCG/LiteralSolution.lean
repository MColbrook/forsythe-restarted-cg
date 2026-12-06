module

public import RestartedCG.QuarticExampleRawChartRegularity
public import RestartedCG.QuarticExampleConjugatedReturn
public import RestartedCG.QuarticExampleLeadingFieldJet
public import RestartedCG.QuarticExampleNormalizedTimeJet
public import RestartedCG.QuarticExampleTimeTaylor
public import RestartedCG.QuarticExampleScaledSource
public import RestartedCG.QuarticExampleLiteralScaling
public import RestartedCG.PrescribedEuclideanField
public import RestartedCG.PrescribedParametricDiagonal
public import RestartedCG.EquilibriumBranchDifferentials
public import RestartedCG.QuarticExamplePeriodicEvaluation
public import RestartedCG.QuarticExamplePeriodicEvaluationCompatibility
public import RestartedCG.QuarticExampleLiteralLinearization
public import RestartedCG.QuarticExampleHopfRegularity
public import RestartedCG.QuarticExamplePeriodWindow
public import RestartedCG.QuarticExampleCosineAmplitude
public import RestartedCG.QuarticExampleWeightedEigenbranch
public import RestartedCG.QuarticExampleWeightedSpectralProjectors
public import RestartedCG.QuarticExampleWeightChartDifferential
public import RestartedCG.QuarticExampleWeightConjugacy
public import RestartedCG.PrescribedHopfRayBounds
public import RestartedCG.PrescribedHopfRayJet
public import RestartedCG.HopfRayContinuity
public import RestartedCG.PrescribedHopfCenterBound
public import RestartedCG.PrescribedLiteralHopfJointJet
public import RestartedCG.PrescribedPeriodicHopfRayAssembly
public import RestartedCG.PrescribedLiteralNewtonBounds
public import RestartedCG.PrescribedLiteralNewtonFromJoint
public import RestartedCG.PrescribedFloquetHolomorphic
public import RestartedCG.PrescribedFloquetReality
public import RestartedCG.PrescribedRealFloquet
public import RestartedCG.FiniteMaxComplexification
public import RestartedCG.PrescribedFloquetForRealOrbit
public import RestartedCG.PrescribedFloquetVariation
public import RestartedCG.PrescribedFloquetForcing
public import RestartedCG.PrescribedFloquetExactOrbit
public import RestartedCG.PrescribedSampledFloquetOrbit
public import RestartedCG.GlobalLinearFundamental
public import RestartedCG.PrescribedPeriodicOrbitShadow
public import RestartedCG.PrescribedScaledOrbitDomain
public import RestartedCG.PrescribedRawPolynomialStep
public import RestartedCG.ExactSignedWeightRealization
public import RestartedCG.PrescribedRawWeightOrbit
public import RestartedCG.PrescribedEvenWeightNonconvergence
public import RestartedCG.PrescribedSeedReconstruction
public import RestartedCG.PrescribedChebyshevInput
public import RestartedCG.SignedResidualLimits
public import RestartedCG.PrescribedChebyshevSeed

@[expose] public section


namespace ForsytheAnalysis

theorem prescribedRawChartPhaseData : ForsytheCG.PrescribedRawChartPhaseData := 
  ForsytheCG.prescribedRawChartPhaseData

theorem prescribedRawChartSharpRegularity : ForsytheCG.PrescribedRawChartSharpRegularity := 
  ForsytheCG.prescribedRawChartSharpRegularity

theorem prescribedRawChartRegularity : ForsytheCG.PrescribedRawChartRegularity := 
  ForsytheCG.prescribedRawChartRegularity

theorem prescribedConjugatedReturnDerivativeBounds : ForsytheCG.PrescribedConjugatedReturnDerivativeBounds := 
  ForsytheCG.prescribedConjugatedReturnDerivativeBounds

theorem prescribedConjugatedReturnSharpJet : ForsytheCG.PrescribedConjugatedReturnSharpJet := 
  ForsytheCG.prescribedConjugatedReturnSharpJet

theorem prescribedLeadingWeightFieldDerivativeBounds : ForsytheCG.PrescribedLeadingWeightFieldDerivativeBounds := 
  ForsytheCG.prescribedLeadingWeightFieldDerivativeBounds

theorem prescribedNormalizedTimeReturnJet : ForsytheCG.PrescribedNormalizedTimeReturnJet := 
  ForsytheCG.prescribedNormalizedTimeReturnJet

theorem prescribedTimeTaylorRemainderBound : ForsytheCG.PrescribedTimeTaylorRemainderBound := 
  ForsytheCG.prescribedTimeTaylorRemainderBound

theorem prescribedScaledRawSource : ForsytheCG.PrescribedScaledRawSource := 
  ForsytheCG.prescribedScaledRawSource

theorem prescribedLiteralScaling : ForsytheCG.PrescribedLiteralScaling := 
  ForsytheCG.prescribedLiteralScaling

theorem prescribedLiteralSheetNeutrality : ForsytheCG.PrescribedLiteralSheetNeutrality := 
  ForsytheCG.prescribedLiteralSheetNeutrality

theorem prescribedEuclideanField : ForsytheCG.PrescribedEuclideanField := 
  ForsytheCG.prescribedEuclideanField

theorem prescribedParametricDiagonal : ForsytheCG.PrescribedParametricDiagonal := 
  ForsytheCG.prescribedParametricDiagonal

theorem equilibriumBranchDifferentials : ForsytheCG.EquilibriumBranchDifferentials := 
  ForsytheCG.equilibriumBranchDifferentials

theorem prescribedPeriodicContinuousSynthesis : ForsytheCG.PrescribedPeriodicContinuousSynthesis := 
  ForsytheCG.prescribedPeriodicContinuousSynthesis

theorem prescribedRealPeriodicEvaluation : ForsytheCG.PrescribedRealPeriodicEvaluation := 
  ForsytheCG.prescribedRealPeriodicEvaluation

theorem prescribedPeriodicEvaluationCompatibility : ForsytheCG.PrescribedPeriodicEvaluationCompatibility := 
  ForsytheCG.prescribedPeriodicEvaluationCompatibility

theorem prescribedLiteralHopfLinearization : ForsytheCG.PrescribedLiteralHopfLinearization := 
  ForsytheCG.prescribedLiteralHopfLinearization

theorem prescribedFourierHopfRegularity : ForsytheCG.PrescribedFourierHopfRegularity := 
  ForsytheCG.prescribedFourierHopfRegularity

theorem prescribedPeriodWindow : ForsytheCG.PrescribedPeriodWindow := 
  ForsytheCG.prescribedPeriodWindow

theorem prescribedPhysicalCosineAmplitude : ForsytheCG.PrescribedPhysicalCosineAmplitude := 
  ForsytheCG.prescribedPhysicalCosineAmplitude

theorem prescribedWeightedEigenbranch : ForsytheCG.PrescribedWeightedEigenbranch := 
  ForsytheCG.prescribedWeightedEigenbranch

theorem prescribedWeightedSpectralProjectors : ForsytheCG.PrescribedWeightedSpectralProjectors := 
  ForsytheCG.prescribedWeightedSpectralProjectors

theorem prescribedWeightChartDifferential : ForsytheCG.PrescribedWeightChartDifferential := 
  ForsytheCG.prescribedWeightChartDifferential

theorem prescribedWeightConjugacyFirstJet : ForsytheCG.PrescribedWeightConjugacyFirstJet := 
  ForsytheCG.prescribedWeightConjugacyFirstJet

theorem prescribedWeightJacobianConjugacy : ForsytheCG.PrescribedWeightJacobianConjugacy := 
  ForsytheCG.prescribedWeightJacobianConjugacy

theorem prescribedHopfRayBounds : ForsytheCG.PrescribedHopfRayBounds := 
  ForsytheCG.prescribedHopfRayBounds

theorem prescribedHopfRayJet : ForsytheCG.PrescribedHopfRayJet := 
  ForsytheCG.prescribedHopfRayJet

theorem hopfRayContinuity : ForsytheCG.HopfRayContinuity := 
  ForsytheCG.hopfRayContinuity

theorem prescribedHopfCenterBound : ForsytheCG.PrescribedHopfCenterBound := 
  ForsytheCG.prescribedHopfCenterBound

theorem prescribedLiteralHopfJointJet : ForsytheCG.PrescribedLiteralHopfJointJet := 
  ForsytheCG.prescribedLiteralHopfJointJet

theorem prescribedPeriodicHopfRayAssembly : ForsytheCG.PrescribedPeriodicHopfRayAssembly := 
  ForsytheCG.prescribedPeriodicHopfRayAssembly

theorem prescribedLiteralNewtonBounds : ForsytheCG.PrescribedLiteralNewtonBounds := 
  ForsytheCG.prescribedLiteralNewtonBounds

theorem prescribedLiteralNewtonFromJoint : ForsytheCG.PrescribedLiteralNewtonFromJoint := 
  ForsytheCG.prescribedLiteralNewtonFromJoint

theorem prescribedFloquetHolomorphic : ForsytheCG.PrescribedFloquetHolomorphic := 
  ForsytheCG.prescribedFloquetHolomorphic

theorem prescribedFloquetReality : ForsytheCG.PrescribedFloquetReality := 
  ForsytheCG.prescribedFloquetReality

theorem prescribedRealFloquet : ForsytheCG.PrescribedRealFloquet := 
  ForsytheCG.prescribedRealFloquet

theorem finiteMaxComplexification : ForsytheCG.FiniteMaxComplexification := 
  ForsytheCG.finiteMaxComplexification

theorem prescribedFloquetForRealOrbit : ForsytheCG.PrescribedFloquetForRealOrbit := 
  ForsytheCG.prescribedFloquetForRealOrbit

theorem prescribedFloquetVariation : ForsytheCG.PrescribedFloquetVariation := 
  ForsytheCG.prescribedFloquetVariation

theorem prescribedFloquetFrequency : ForsytheCG.PrescribedFloquetFrequency := 
  ForsytheCG.prescribedFloquetFrequency

theorem prescribedFloquetForcing : ForsytheCG.PrescribedFloquetForcing := 
  ForsytheCG.prescribedFloquetForcing

theorem prescribedFloquetExactOrbit : ForsytheCG.PrescribedFloquetExactOrbit := 
  ForsytheCG.prescribedFloquetExactOrbit

theorem prescribedSampledFloquetOrbit : ForsytheCG.PrescribedSampledFloquetOrbit := 
  ForsytheCG.prescribedSampledFloquetOrbit

theorem globalLinearFundamental : ForsytheCG.GlobalLinearFundamental := 
  ForsytheCG.globalLinearFundamental

theorem prescribedPeriodicOrbitShadow : ForsytheCG.PrescribedPeriodicOrbitShadow := 
  ForsytheCG.prescribedPeriodicOrbitShadow

theorem prescribedScaledOrbitDomain : ForsytheCG.PrescribedScaledOrbitDomain := 
  ForsytheCG.prescribedScaledOrbitDomain

theorem prescribedRawPolynomialStep : ForsytheCG.PrescribedRawPolynomialStep := 
  ForsytheCG.prescribedRawPolynomialStep

theorem exactSignedWeightRealization : ForsytheCG.ExactSignedWeightRealization := 
  ForsytheCG.exactSignedWeightRealization

theorem prescribedRawWeightOrbit : ForsytheCG.PrescribedRawWeightOrbit := 
  ForsytheCG.prescribedRawWeightOrbit

theorem prescribedEvenWeightNonconvergence : ForsytheCG.PrescribedEvenWeightNonconvergence := 
  ForsytheCG.prescribedEvenWeightNonconvergence

theorem prescribedSeedReconstruction : ForsytheCG.PrescribedSeedReconstruction := 
  ForsytheCG.prescribedSeedReconstruction

theorem prescribedChebyshevInput : ForsytheCG.PrescribedChebyshevInput := 
  ForsytheCG.prescribedChebyshevInput

theorem signedResidualLimits : RestartedCG.SignedResidualLimits := 
  RestartedCG.signedResidualLimits

theorem prescribedChebyshevSeed : ForsytheCG.PrescribedChebyshevSeed := 
  ForsytheCG.prescribedChebyshevSeed

end ForsytheAnalysis
