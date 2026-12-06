module

public import RestartedCG.FiniteRestrictionDefect
public import RestartedCG.CompactRestrictedWeightShadow
public import RestartedCG.FiniteProbabilityRestriction
public import RestartedCG.SixNodeEndpoint
public import RestartedCG.SupplementDyadic
public import RestartedCG.UniformInverseBranches
public import RestartedCG.UnipotentBlockBranches
public import RestartedCG.SixNodeOuterLagrange
public import RestartedCG.IntegerPeriodBoundaries
public import RestartedCG.PeriodBlockOrbitRecovery
public import RestartedCG.RootPairConvergence
public import RestartedCG.SupportedWeightReturn
public import RestartedCG.PeriodicPhaseRounding
public import RestartedCG.FiveNodePotential
public import RestartedCG.DegreeElevation
public import RestartedCG.RestrictedWeightShadow
public import RestartedCG.GeometricBlockDecay
public import RestartedCG.TimeIndexedOrbit
public import RestartedCG.FiveNodeHermite
public import RestartedCG.DiscreteDerivativeError
public import RestartedCG.BlockTracking
public import RestartedCG.ShadowingGreenOperator
public import RestartedCG.ReturnDerivative
public import RestartedCG.DistinctSpectralBridgeSigned
public import RestartedCG.ShadowingSpectral
public import RestartedCG.ShadowingFixedPoint
public import RestartedCG.FiveNodeRatioLimit
public import RestartedCG.GeometricPositivity
public import RestartedCG.ShadowingGreen
public import RestartedCG.ShadowingPower
public import RestartedCG.FiveNodeVariational
public import RestartedCG.PeriodicTail
public import RestartedCG.BackwardOrbit
public import RestartedCG.UnipotentInverse
public import RestartedCG.DistinctSpectralBridge
public import RestartedCG.ReducedODERecovery
public import RestartedCG.ReducedODEPeriodic
public import RestartedCG.SmallDualOrbit
public import RestartedCG.SignedResidualChord
public import RestartedCG.ReducedODE
public import RestartedCG.CoefficientLimits
public import RestartedCG.QuarticCrossing
public import RestartedCG.HopfForceDerivative
public import RestartedCG.HarmonicClock
public import RestartedCG.RayleighOrbit
public import RestartedCG.QuarticReduced
public import RestartedCG.Rayleigh
public import RestartedCG.WeightRecovery
public import RestartedCG.PeriodicLinear
public import RestartedCG.DiscreteFlowError
public import RestartedCG.HopfReduction
public import RestartedCG.DualTransport
public import RestartedCG.FixedGap
public import RestartedCG.ChebyshevCG
public import RestartedCG.ChebyshevLimits
public import RestartedCG.ChebyshevLift
public import RestartedCG.LogCancellation
public import RestartedCG.ExtremeRoots
public import RestartedCG.RootLimit
public import RestartedCG.HarmonicPhase

@[expose] public section


universe u

namespace ForsytheCG

theorem rayleighRatio : ExtremeRootRayleighStep := extremeRootRayleighStep

theorem extremeRootLimit : ExtremeRootDistanceLimit := extremeRootDistanceLimit

theorem harmonicPhaseLimit : HarmonicPhaseAccumulation := harmonicPhaseAccumulation

theorem cancellationByInterpolation : RestartedCG.CancellationByInterpolation.{u} := 
  @RestartedCG.cancellationByInterpolation

theorem locationOfPersistentNegativeNodes : RestartedCG.SpectralLocationOfPersistentNegativeNodes.{u} := 
  RestartedCG.spectralLocationOfPersistentNegativeNodes

theorem polyMomentTransfer : RestartedCG.polyMomentTransferStatement := 
  RestartedCG.polyMomentTransfer

theorem duplicateDistance : RestartedCG.duplicateDistanceStatement := 
  RestartedCG.duplicateDistance

theorem duplicateIntertwining : RestartedCG.duplicateIntertwiningStatement := 
  RestartedCG.duplicateIntertwining

theorem chebyshevZero : RestartedCG.chebyshevZeroStatement := 
  RestartedCG.chebyshevZero

theorem chebyshevDegree : RestartedCG.chebyshevDegreeStatement := 
  RestartedCG.chebyshevDegree

theorem chebyshevFibre : RestartedCG.chebyshevFibreStatement := 
  RestartedCG.chebyshevFibre

theorem affineFibreMoments : RestartedCG.affineFibreMomentsStatement := 
  RestartedCG.affineFibreMoments

theorem chebyshevLiftMoments : RestartedCG.chebyshevLiftMomentsStatement := 
  RestartedCG.chebyshevLiftMoments

theorem finiteOrthogonalDuality : RestartedCG.FiniteOrthogonalDuality.{u} := 
  RestartedCG.finiteOrthogonalDuality

theorem dualWeightTransport : RestartedCG.DualWeightTransport := 
  RestartedCG.dualWeightTransport

theorem rightGapRootLimit : FixedGapExtremeRoot := 
  rightGapExtremeRoot_of_rayleigh

theorem chebyshevLiftCG : RestartedCG.chebyshevCGStatement := 
  RestartedCG.chebyshevCG

theorem chebyshevLiftLimits : RestartedCG.duplicateSignedLimitsStatement := 
  RestartedCG.duplicateSignedLimits

theorem quadratureExactness : FiniteOrthogonalityQuadrature := 
  gaussianQuadrature_ofOrthogonality

theorem centeredQuotient : CenteredQuotientMoment := 
  quotientRitzMoment

theorem shiftedRayleigh : ShiftedPolynomialRayleighBound := 
  polynomialRayleighShifted_ofOrthogonality

theorem transportedGapRatio : DualTransportGapRatio := 
  transportedPolynomialGapRatio

theorem weightRecovery : WeightRecoveryFromDualLimits := 
  weightRecoveryFromDualLimits

theorem periodicReconstructionUnique : PeriodicLinearUniqueness := 
  periodicLinearUniqueness

theorem periodicReconstructionExists : PeriodicLinearSolution := 
  periodicLinearSolution

theorem blockValueError : DiscreteFlowErrorBound := 
  discreteFlowErrorBound

theorem secondOrderCharacteristicDeterminant : RestartedCG.secondOrderDeterminantStatement := 
  RestartedCG.secondOrderDeterminant

theorem reducedDerivativeSimilarity : RestartedCG.hopfDerivativeSimilarityStatement := 
  RestartedCG.hopfDerivativeSimilarity

theorem reducedCharacteristicFactor : RestartedCG.hopfReducedCharpolyStatement := 
  RestartedCG.hopfReducedCharpoly

theorem rightExtremeRoot : RightExtremeRootLimitForDualOrbit := 
  rightExtremeRootLimitForDualOrbit

theorem leftExtremeRoot : LeftExtremeRootLimitForDualOrbit := 
  leftExtremeRootLimitForDualOrbit

theorem quarticSixDimensionalCharpoly : RestartedCG.quarticReducedCharpolyStatement := 
  RestartedCG.quarticReducedCharpoly

theorem quarticSixDimensionalHopf : RestartedCG.quarticReducedAtHopfStatement := 
  RestartedCG.quarticReducedAtHopf

theorem spectralVariance : RestartedCG.SpectralVarianceStep.{u} := 
  RestartedCG.spectralVarianceStep

theorem spectralOrbitMomentBounds : RestartedCG.SpectralOrbitMomentBounds.{u} := 
  RestartedCG.spectralOrbitMomentBounds

theorem spectralOrbitCoefficientLimits : RestartedCG.FiniteSpectralOrbitCoefficientLimits.{u} := 
  RestartedCG.finiteSpectralOrbitCoefficientLimits

theorem quarticReducedCrossing : RestartedCG.quarticReducedCrossingStatement := 
  RestartedCG.quarticReducedCrossing

theorem reducedForceDerivative : RestartedCG.hopfForceFDerivStatement := 
  RestartedCG.hopfForceFDeriv

theorem harmonicClockBound : HarmonicClockError := 
  harmonicClockError

theorem geometricClockBound : GeometricBoundaryError := 
  geometricBoundaryError

theorem signedResidualChord : RestartedCG.SpectralSignedChordIdentity.{u} := 
  RestartedCG.spectralSignedChordIdentity

theorem reducedSecondOrderODE : RestartedCG.reducedODEEliminationStatement := 
  RestartedCG.reducedODEElimination

theorem convergeOnPositiveSupport : SmallDualParityConvergenceFromSpectralData := 
  smallDualParityConvergenceFromSpectralData

theorem factorInSignGaps : FactorInStableSignGaps := 
  factorInStableSignGaps

theorem smallDualPolynomialLimits : SmallDualEvaluationLimits := 
  smallDualEvaluationLimits

theorem dualSignsStabilize : EventuallyStableDualSigns := 
  eventuallyStableDualSigns

theorem dualGapCount : DualGapsFromAlternatingMultipliers := 
  dualGapsFromAlternatingMultipliers

theorem backwardBlockOrbit : BackwardOrbitFromInverseBounds := 
  backwardOrbitFromInverseBounds

theorem unipotentBlockInverse : UnipotentInversePowers := 
  unipotentInversePowers

theorem distinctSpectralFibres : RestartedCG.DistinctSpectralAggregation.{u, v} := 
  RestartedCG.distinctSpectralAggregation

theorem spdKrylovSpectralBlock : RestartedCG.SPDDistinctSpectralBlock := 
  RestartedCG.spdDistinctSpectralBlock

theorem reducedReverseODE : RestartedCG.reducedODERecoveryStatement := 
  RestartedCG.reducedODERecovery

theorem reducedPeriodicRecovery : RestartedCG.reducedODEPeriodicStatement := 
  RestartedCG.reducedODEPeriodic

theorem unipotentInverseNorm : UnipotentInverseNormBound := 
  unipotentInverseNormBound

theorem inverseBlockSelection : InverseBlockLength := 
  inverseBlockLength

theorem periodicTailRepresentation : RestartedCG.periodicTailStatement := 
  RestartedCG.periodicTail

theorem fiveSupportEnergyMinimum : FiveNodeEnergyMinimum := 
  fiveNodeEnergyMinimum

theorem fiveSupportEnergyCauchy : FiveNodeEnergyCauchy := 
  fiveNodeEnergyCauchy

theorem fiveSupportEnergyNodal : FiveNodeEnergyNodal := 
  fiveNodeEnergyNodal

theorem fiveSupportEnergyTransport : FiveNodeEnergyTransport := 
  fiveNodeEnergyTransport

theorem fiveSupportRatioIdentity : FiveNodeRatioIdentity := 
  fiveNodeRatioIdentity

theorem fiveSupportRatioMonotone : FiveNodeRatioMonotone := 
  fiveNodeRatioMonotone

theorem fiveSupportLogLimit : FiveNodeLogLimit := 
  fiveNodeLogLimit

theorem spectralMonicNormalization : RestartedCG.MonicSpectralNormalization := 
  RestartedCG.monicSpectralNormalization

theorem spdMonicOrbit : RestartedCG.SPDMonicSpectralOrbit := 
  RestartedCG.spdMonicSpectralOrbit

theorem spdCoefficientLimits : RestartedCG.SPDSpectralCoefficientLimits := 
  RestartedCG.spdSpectralCoefficientLimits

theorem signOfMonicAtZero : RestartedCG.PositiveNodeMonicSign := 
  RestartedCG.positiveNodeMonicSign

theorem retainedCoordinatePositivity : GeometricErrorPreservesPositivity := 
  geometricErrorPreservesPositivity

theorem shadowingGreenFormula : RestartedCG.shadowingGreenStatement := 
  RestartedCG.shadowingGreen

theorem shadowingBoundedPowers : RestartedCG.shadowingPowerStatement := 
  RestartedCG.shadowingPower

theorem fiveSupportRatioLimit : FiveNodeRatioLimit := 
  fiveNodeRatioLimit

theorem returnDerivativeSquareZero : SquareZeroReturnDerivative.{u, v} := 
  squareZeroReturnDerivative

theorem returnDerivativeCubeZero : CubeZeroBlockDerivative.{u, v} := 
  cubeZeroBlockDerivative

theorem spdSignedRestart : RestartedCG.SPDSignedMonicBlock := 
  RestartedCG.spdSignedMonicBlock

theorem shadowingSpectralPowerBound : RestartedCG.shadowingSpectralStatement := 
  RestartedCG.shadowingSpectral

theorem shadowingWeightedFixedPoint : RestartedCG.shadowingFixedPointStatement := 
  RestartedCG.shadowingFixedPoint

theorem finiteStateErrorPropagation : FiniteStepErrorPropagation := 
  finiteStepErrorPropagation

theorem finiteBlockDefect : FiniteBlockDefectFromStepDefect := 
  finiteBlockDefectFromStepDefect

theorem trackingAtEveryIteration : GeometricTrackingBetweenBlocks := 
  geometricTrackingBetweenBlocks

theorem shadowingGreenRightInverse : RestartedCG.shadowingGreenOperatorStatement := 
  RestartedCG.shadowingGreenOperator

theorem shadowingNonlinearBlockOrbit : RestartedCG.shadowingBlockOrbitStatement := 
  RestartedCG.shadowingBlockOrbit

theorem blockDerivativeError : DiscreteDerivativeErrorBound.{u} := 
  discreteDerivativeErrorBound

theorem blockDecayExponent : GeometricBlockDecay := 
  geometricBlockDecay

theorem exactTimeIndexedOrbit : RecoverTimeIndexedOrbit := 
  recoverTimeIndexedOrbit

theorem fiveSupportHermiteCoefficient : RestartedCG.fiveNodeHermiteStatement := 
  RestartedCG.fiveNodeHermite

theorem restrictedFaceShadow : RestrictedWeightShadow := 
  restrictedWeightShadow

theorem returnRegularityOnSupport : RestartedCG.SupportedWeightReturnRegularity := 
  RestartedCG.supportedWeightReturnRegularity

theorem blockPhaseRounding : PeriodicPhaseRounding := 
  periodicPhaseRounding

theorem fiveSupportPotentialIncrement : RestartedCG.fiveNodePotentialIncrementStatement := 
  RestartedCG.fiveNodePotentialIncrement

theorem fiveSupportPotentialMonotone : RestartedCG.fiveNodePotentialMonotoneStatement := 
  RestartedCG.fiveNodePotentialMonotone

theorem fiveSupportPotentialContradiction : RestartedCG.fiveNodePotentialContradictionStatement := 
  RestartedCG.fiveNodePotentialContradiction

theorem degreeElevationBoundedProduct : ElevationBoundedProduct := 
  elevationBoundedProduct

theorem degreeElevationScaledProduct : ElevationScaledProduct := 
  elevationScaledProduct

theorem degreeElevationBoundedLimit : ElevationBoundedLimit := 
  elevationBoundedLimit

theorem degreeElevationDistantSigns : ElevationDistantRootSigns := 
  elevationDistantRootSigns

theorem degreeElevationRightSide : ElevationDistantRightSide := 
  elevationDistantRightSide

theorem orderedPeriodIndices : IntegerPeriodBoundaries := 
  integerPeriodBoundaries

theorem prescribedPhaseRecovery : PeriodBlockOrbitRecovery := 
  periodBlockOrbitRecovery

theorem compactRootPairLimits : RestartedCG.compactFiniteClusterConvergenceStatement := 
  RestartedCG.compactFiniteClusterConvergence

theorem sixSupportRootPairLimits : RestartedCG.sixNodeRootPairConvergenceStatement := 
  RestartedCG.sixNodeRootPairConvergence

theorem compactUniformInverse : UniformLocalInverseBranches := 
  uniformLocalInverseBranches

theorem unipotentBlockBranchesExist : UnipotentBlockBranches := 
  unipotentBlockBranches

theorem sixSupportOuterLagrangeSigns : RestartedCG.SixNodeOuterLagrangeSigns := 
  RestartedCG.sixNodeOuterLagrangeSigns

theorem vanishingCoreForNegativeExponent : RestartedCG.VanishingWeightWithNegativeExponent := 
  RestartedCG.vanishingWeightWithNegativeExponent

theorem sixSupportOuterWeightVanishing : RestartedCG.SixNodeOuterWeightVanishing := 
  RestartedCG.sixNodeOuterWeightVanishing

theorem supplementHopfInverseArithmetic : SupplementHopfInverseScalars := 
  supplementHopfInverseScalars

theorem supplementHopfContractionArithmetic : SupplementHopfContractionScalars := 
  supplementHopfContractionScalars

theorem supplementFloquetArithmetic : SupplementFloquetScalars := 
  supplementFloquetScalars

theorem supplementShadowingArithmetic : SupplementShadowingContractionScalars := 
  supplementShadowingContractionScalars

theorem sixSupportZeroEndpoints : RestartedCG.sixNodeEndpointStatement := 
  RestartedCG.sixNodeEndpoint

theorem probabilityRestrictionDistance : FiniteProbabilityRestriction.{u} := 
  finiteProbabilityRestriction

theorem compactFaceShadow : CompactRestrictedWeightShadow.{u} := 
  compactRestrictedWeightShadow

theorem restrictionGeometricDefect : FiniteRestrictionDefect.{u} := 
  finiteRestrictionDefect

end ForsytheCG
