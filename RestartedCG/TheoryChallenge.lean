module

public import RestartedCG.FiniteRestrictionDefectStatement
public import RestartedCG.CompactRestrictedWeightShadowStatement
public import RestartedCG.FiniteProbabilityRestrictionStatement
public import RestartedCG.SixNodeEndpointStatement
public import RestartedCG.SupplementDyadicStatement
public import RestartedCG.UniformInverseBranchesStatement
public import RestartedCG.UnipotentBlockBranchesStatement
public import RestartedCG.SixNodeOuterLagrangeStatement
public import RestartedCG.IntegerPeriodBoundariesStatement
public import RestartedCG.PeriodBlockOrbitRecoveryStatement
public import RestartedCG.RootPairConvergenceStatement
public import RestartedCG.SupportedWeightReturnStatement
public import RestartedCG.PeriodicPhaseRoundingStatement
public import RestartedCG.FiveNodePotentialStatement
public import RestartedCG.DegreeElevationStatement
public import RestartedCG.RestrictedWeightShadowStatement
public import RestartedCG.GeometricBlockDecayStatement
public import RestartedCG.TimeIndexedOrbitStatement
public import RestartedCG.FiveNodeHermiteStatement
public import RestartedCG.DiscreteDerivativeErrorStatement
public import RestartedCG.BlockTrackingStatement
public import RestartedCG.ShadowingGreenOperatorStatement
public import RestartedCG.ReturnDerivativeStatement
public import RestartedCG.DistinctSpectralBridgeSignedStatement
public import RestartedCG.ShadowingSpectralStatement
public import RestartedCG.ShadowingFixedPointStatement
public import RestartedCG.FiveNodeRatioLimitStatement
public import RestartedCG.GeometricPositivityStatement
public import RestartedCG.ShadowingGreenStatement
public import RestartedCG.ShadowingPowerStatement
public import RestartedCG.FiveNodeVariationalStatement
public import RestartedCG.PeriodicTailStatement
public import RestartedCG.BackwardOrbitStatement
public import RestartedCG.UnipotentInverseStatement
public import RestartedCG.DistinctSpectralBridgeStatement
public import RestartedCG.ReducedODERecoveryStatement
public import RestartedCG.ReducedODEPeriodicStatement
public import RestartedCG.SmallDualOrbitStatement
public import RestartedCG.SignedResidualChordStatement
public import RestartedCG.ReducedODEStatement
public import RestartedCG.CoefficientLimitsStatement
public import RestartedCG.QuarticCrossingStatement
public import RestartedCG.HopfForceDerivativeStatement
public import RestartedCG.HarmonicClockStatement
public import RestartedCG.RayleighOrbitStatement
public import RestartedCG.QuarticReducedStatement
public import RestartedCG.RayleighStatement
public import RestartedCG.WeightRecoveryStatement
public import RestartedCG.PeriodicLinearStatement
public import RestartedCG.DiscreteFlowErrorStatement
public import RestartedCG.HopfReductionStatement
public import RestartedCG.DualTransportStatement
public import RestartedCG.FixedGapStatement
public import RestartedCG.ChebyshevCGStatement
public import RestartedCG.ChebyshevLimitStatement
public import RestartedCG.ChebyshevStatements
public import RestartedCG.LogCancellationStatement
public import RestartedCG.ExtremeRootStatement
public import RestartedCG.RootLimitStatement
public import RestartedCG.HarmonicPhaseStatement

@[expose] public section


universe u

namespace ForsytheCG

/-- Rayleigh-quotient inequality for the extreme root of a finite orthogonal polynomial. -/
theorem rayleighRatio : ExtremeRootRayleighStep := by
  sorry

/-- Limit of the extreme root from the scalar ratio and endpoint estimates. -/
theorem extremeRootLimit : ExtremeRootDistanceLimit := by
  sorry

/-- Density of the sampled harmonic times modulo the period. -/
theorem harmonicPhaseLimit : HarmonicPhaseAccumulation := by
  sorry

theorem cancellationByInterpolation : RestartedCG.CancellationByInterpolation.{u} := by
  sorry

theorem locationOfPersistentNegativeNodes : RestartedCG.SpectralLocationOfPersistentNegativeNodes.{u} := by
  sorry

theorem polyMomentTransfer : RestartedCG.polyMomentTransferStatement := by
  sorry

theorem duplicateDistance : RestartedCG.duplicateDistanceStatement := by
  sorry

theorem duplicateIntertwining : RestartedCG.duplicateIntertwiningStatement := by
  sorry

theorem chebyshevZero : RestartedCG.chebyshevZeroStatement := by
  sorry

theorem chebyshevDegree : RestartedCG.chebyshevDegreeStatement := by
  sorry

theorem chebyshevFibre : RestartedCG.chebyshevFibreStatement := by
  sorry

theorem affineFibreMoments : RestartedCG.affineFibreMomentsStatement := by
  sorry

theorem chebyshevLiftMoments : RestartedCG.chebyshevLiftMomentsStatement := by
  sorry

theorem finiteOrthogonalDuality : RestartedCG.FiniteOrthogonalDuality.{u} := by
  sorry

theorem dualWeightTransport : RestartedCG.DualWeightTransport := by
  sorry

theorem rightGapRootLimit : FixedGapExtremeRoot := by
  sorry

theorem chebyshevLiftCG : RestartedCG.chebyshevCGStatement := by
  sorry

theorem chebyshevLiftLimits : RestartedCG.duplicateSignedLimitsStatement := by
  sorry

theorem quadratureExactness : FiniteOrthogonalityQuadrature := by
  sorry

theorem centeredQuotient : CenteredQuotientMoment := by
  sorry

theorem shiftedRayleigh : ShiftedPolynomialRayleighBound := by
  sorry

theorem transportedGapRatio : DualTransportGapRatio := by
  sorry

theorem weightRecovery : WeightRecoveryFromDualLimits := by
  sorry

theorem periodicReconstructionUnique : PeriodicLinearUniqueness := by
  sorry

theorem periodicReconstructionExists : PeriodicLinearSolution := by
  sorry

theorem blockValueError : DiscreteFlowErrorBound := by
  sorry

theorem secondOrderCharacteristicDeterminant : RestartedCG.secondOrderDeterminantStatement := by
  sorry

theorem reducedDerivativeSimilarity : RestartedCG.hopfDerivativeSimilarityStatement := by
  sorry

theorem reducedCharacteristicFactor : RestartedCG.hopfReducedCharpolyStatement := by
  sorry

theorem rightExtremeRoot : RightExtremeRootLimitForDualOrbit := by
  sorry

theorem leftExtremeRoot : LeftExtremeRootLimitForDualOrbit := by
  sorry

theorem quarticSixDimensionalCharpoly : RestartedCG.quarticReducedCharpolyStatement := by
  sorry

theorem quarticSixDimensionalHopf : RestartedCG.quarticReducedAtHopfStatement := by
  sorry

theorem spectralVariance : RestartedCG.SpectralVarianceStep.{u} := by
  sorry

theorem spectralOrbitMomentBounds : RestartedCG.SpectralOrbitMomentBounds.{u} := by
  sorry

theorem spectralOrbitCoefficientLimits : RestartedCG.FiniteSpectralOrbitCoefficientLimits.{u} := by
  sorry

theorem quarticReducedCrossing : RestartedCG.quarticReducedCrossingStatement := by
  sorry

theorem reducedForceDerivative : RestartedCG.hopfForceFDerivStatement := by
  sorry

theorem harmonicClockBound : HarmonicClockError := by
  sorry

theorem geometricClockBound : GeometricBoundaryError := by
  sorry

theorem signedResidualChord : RestartedCG.SpectralSignedChordIdentity.{u} := by
  sorry

theorem reducedSecondOrderODE : RestartedCG.reducedODEEliminationStatement := by
  sorry

theorem convergeOnPositiveSupport : SmallDualParityConvergenceFromSpectralData := by
  sorry

theorem factorInSignGaps : FactorInStableSignGaps := by
  sorry

theorem smallDualPolynomialLimits : SmallDualEvaluationLimits := by
  sorry

theorem dualSignsStabilize : EventuallyStableDualSigns := by
  sorry

theorem dualGapCount : DualGapsFromAlternatingMultipliers := by
  sorry

theorem backwardBlockOrbit : BackwardOrbitFromInverseBounds := by
  sorry

theorem unipotentBlockInverse : UnipotentInversePowers := by
  sorry

theorem distinctSpectralFibres : RestartedCG.DistinctSpectralAggregation.{u, v} := by
  sorry

theorem spdKrylovSpectralBlock : RestartedCG.SPDDistinctSpectralBlock := by
  sorry

theorem reducedReverseODE : RestartedCG.reducedODERecoveryStatement := by
  sorry

theorem reducedPeriodicRecovery : RestartedCG.reducedODEPeriodicStatement := by
  sorry

theorem unipotentInverseNorm : UnipotentInverseNormBound := by
  sorry

theorem inverseBlockSelection : InverseBlockLength := by
  sorry

theorem periodicTailRepresentation : RestartedCG.periodicTailStatement := by
  sorry

theorem fiveSupportEnergyMinimum : FiveNodeEnergyMinimum := by
  sorry

theorem fiveSupportEnergyCauchy : FiveNodeEnergyCauchy := by
  sorry

theorem fiveSupportEnergyNodal : FiveNodeEnergyNodal := by
  sorry

theorem fiveSupportEnergyTransport : FiveNodeEnergyTransport := by
  sorry

theorem fiveSupportRatioIdentity : FiveNodeRatioIdentity := by
  sorry

theorem fiveSupportRatioMonotone : FiveNodeRatioMonotone := by
  sorry

theorem fiveSupportLogLimit : FiveNodeLogLimit := by
  sorry

theorem spectralMonicNormalization : RestartedCG.MonicSpectralNormalization := by
  sorry

theorem spdMonicOrbit : RestartedCG.SPDMonicSpectralOrbit := by
  sorry

theorem spdCoefficientLimits : RestartedCG.SPDSpectralCoefficientLimits := by
  sorry

theorem signOfMonicAtZero : RestartedCG.PositiveNodeMonicSign := by
  sorry

theorem retainedCoordinatePositivity : GeometricErrorPreservesPositivity := by
  sorry

theorem shadowingGreenFormula : RestartedCG.shadowingGreenStatement := by
  sorry

theorem shadowingBoundedPowers : RestartedCG.shadowingPowerStatement := by
  sorry

theorem fiveSupportRatioLimit : FiveNodeRatioLimit := by
  sorry

theorem returnDerivativeSquareZero : SquareZeroReturnDerivative.{u, v} := by
  sorry

theorem returnDerivativeCubeZero : CubeZeroBlockDerivative.{u, v} := by
  sorry

theorem spdSignedRestart : RestartedCG.SPDSignedMonicBlock := by
  sorry

theorem shadowingSpectralPowerBound : RestartedCG.shadowingSpectralStatement := by
  sorry

theorem shadowingWeightedFixedPoint : RestartedCG.shadowingFixedPointStatement := by
  sorry

theorem finiteStateErrorPropagation : FiniteStepErrorPropagation := by
  sorry

theorem finiteBlockDefect : FiniteBlockDefectFromStepDefect := by
  sorry

theorem trackingAtEveryIteration : GeometricTrackingBetweenBlocks := by
  sorry

theorem shadowingGreenRightInverse : RestartedCG.shadowingGreenOperatorStatement := by
  sorry

theorem shadowingNonlinearBlockOrbit : RestartedCG.shadowingBlockOrbitStatement := by
  sorry

theorem blockDerivativeError : DiscreteDerivativeErrorBound.{u} := by
  sorry

theorem blockDecayExponent : GeometricBlockDecay := by
  sorry

theorem exactTimeIndexedOrbit : RecoverTimeIndexedOrbit := by
  sorry

theorem fiveSupportHermiteCoefficient : RestartedCG.fiveNodeHermiteStatement := by
  sorry

theorem restrictedFaceShadow : RestrictedWeightShadow := by
  sorry

theorem returnRegularityOnSupport : RestartedCG.SupportedWeightReturnRegularity := by
  sorry

theorem blockPhaseRounding : PeriodicPhaseRounding := by
  sorry

theorem fiveSupportPotentialIncrement : RestartedCG.fiveNodePotentialIncrementStatement := by
  sorry

theorem fiveSupportPotentialMonotone : RestartedCG.fiveNodePotentialMonotoneStatement := by
  sorry

theorem fiveSupportPotentialContradiction : RestartedCG.fiveNodePotentialContradictionStatement := by
  sorry

theorem degreeElevationBoundedProduct : ElevationBoundedProduct := by
  sorry

theorem degreeElevationScaledProduct : ElevationScaledProduct := by
  sorry

theorem degreeElevationBoundedLimit : ElevationBoundedLimit := by
  sorry

theorem degreeElevationDistantSigns : ElevationDistantRootSigns := by
  sorry

theorem degreeElevationRightSide : ElevationDistantRightSide := by
  sorry

theorem orderedPeriodIndices : IntegerPeriodBoundaries := by
  sorry

theorem prescribedPhaseRecovery : PeriodBlockOrbitRecovery := by
  sorry

theorem compactRootPairLimits : RestartedCG.compactFiniteClusterConvergenceStatement := by
  sorry

theorem sixSupportRootPairLimits : RestartedCG.sixNodeRootPairConvergenceStatement := by
  sorry

theorem compactUniformInverse : UniformLocalInverseBranches := by
  sorry

theorem unipotentBlockBranchesExist : UnipotentBlockBranches := by
  sorry

theorem sixSupportOuterLagrangeSigns : RestartedCG.SixNodeOuterLagrangeSigns := by
  sorry

theorem vanishingCoreForNegativeExponent : RestartedCG.VanishingWeightWithNegativeExponent := by
  sorry

theorem sixSupportOuterWeightVanishing : RestartedCG.SixNodeOuterWeightVanishing := by
  sorry

theorem supplementHopfInverseArithmetic : SupplementHopfInverseScalars := by
  sorry

theorem supplementHopfContractionArithmetic : SupplementHopfContractionScalars := by
  sorry

theorem supplementFloquetArithmetic : SupplementFloquetScalars := by
  sorry

theorem supplementShadowingArithmetic : SupplementShadowingContractionScalars := by
  sorry

theorem sixSupportZeroEndpoints : RestartedCG.sixNodeEndpointStatement := by
  sorry

theorem probabilityRestrictionDistance : FiniteProbabilityRestriction.{u} := by
  sorry

theorem compactFaceShadow : CompactRestrictedWeightShadow.{u} := by
  sorry

theorem restrictionGeometricDefect : FiniteRestrictionDefect.{u} := by
  sorry

end ForsytheCG
