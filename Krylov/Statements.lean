module
public import Krylov.FourierHessianContract
public import Krylov.BranchFieldIdentityContract
public import Krylov.QuarticBranchChartsContract

public import Krylov.LowGradeWeightsContract
public import Krylov.PrescribedWeightIntervalsContract
public import Krylov.CoreWeightIntervalsContract

public import Mathlib
public import Krylov.NormalContract
public import Krylov.HermitianContract
public import Krylov.ShadowContract
public import Krylov.AuxContract
public import Krylov.MixedContract
public import Krylov.NormalMatrixContract

public import Krylov.NormalOperatorContract
public import Krylov.NormalRealContract
public import Krylov.AdaptiveContract

public import Krylov.ClassificationTarget
public import Krylov.HermitianGradeContract
public import Krylov.HermitianOneContract
public import Krylov.MixedZeroContract
public import Krylov.MixedTransverseContract

public import Krylov.ApplicationsContract
public import Krylov.MixedSpectralContract
public import Krylov.OppositeContract
public import Krylov.ArnoldiContract

public import Krylov.ArnoldiSymmetricContract
public import Krylov.OppositeSpectralContract
public import Krylov.HermitianTwoContract
public import Krylov.RangeContract

public import Krylov.FurtherContract

public import Krylov.DimensionContract
public import Krylov.ArnoldiInverseContract

public import Krylov.NormalOrbitContract

public import Krylov.SignedODEContract

public import Krylov.AdaptiveBoundsContract
public import Krylov.SignedEulerContract


public import Krylov.PositiveComplexContract

public import Krylov.NormalLowGradeContract
public import Krylov.ArnoldiComplexContract
public import Krylov.HermitianFullSupportContract
public import Krylov.SignedGramContract

public import Krylov.SharpComplexContract
public import Krylov.PositiveComplexRunsContract

public import Krylov.ShadowOrbitFlowContract
public import Krylov.ShadowFlowContract
public import Krylov.ShadowIncrementContract

public import Krylov.ShadowUniformFlowContract
public import Krylov.ShadowFlowStepContract
public import Krylov.ShadowHessianContract

public import Krylov.ArnoldiCGContract

public import Krylov.ArnoldiTerminationContract
public import Krylov.FlowCompletionContract
public import Krylov.HermitianCompletionContract
public import Krylov.SupplementWeightAnalyticContract
public import Krylov.WideRootContract
public import Krylov.SmallDualWeightsContract
public import Krylov.SupplementEuclideanRemainderContract
public import Krylov.FixedGapContract

@[expose] public section

namespace KrylovTheorems

open Filter Set
open scoped Topology

/-- Supplement, Theorem on shadowing at logarithmic times, moving observations.
Here k counts steps after N, so Ψn k denotes the observation at N+k. -/
theorem movingObservations {E Y : Type*} [MetricSpace E] [MetricSpace Y]
    (N : ℕ) (T φ : ℝ) (γ : ℝ → E) (U : Set E) (z : ℕ → E)
    (Ψ : E → Y) (Ψn : ℕ → E → Y)
    (hN : 1 ≤ N) (hT : 0 < T) (hc : Continuous γ) (hp : Function.Periodic γ T)
    (hU : ∀ t, γ t ∈ U) (hzU : ∀ᶠ k in atTop, z k ∈ U)
    (hz : Tendsto (fun k : ℕ ↦ dist (γ (Real.log (((N+k : ℕ) : ℝ) / N) + φ)) (z k))
      atTop (𝓝 0))
    (hΨ : ContinuousOn Ψ U) (hu : TendstoUniformlyOn Ψn Ψ atTop U) :
    {y | ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun j ↦ Ψn (i j) (z (i j))) atTop (𝓝 y)} =
      Ψ '' (γ '' Icc 0 T) ∧
    ((∃ y, Tendsto (fun k ↦ Ψn k (z k)) atTop (𝓝 y)) ↔
      ∀ s t : ℝ, Ψ (γ s) = Ψ (γ t)) := by sorry

/-- Successive increments on the logarithmic clock for a Lipschitz reference curve. -/
theorem vanishingIncrements {E : Type*} [MetricSpace E] (N : ℕ) (φ : ℝ)
    (γ : ℝ → E) (K : NNReal) (z : ℕ → E) (hN : 1 ≤ N) (hγ : LipschitzWith K γ)
    (hz : Tendsto (fun k : ℕ ↦ dist (γ (Real.log (((N+k : ℕ) : ℝ) / N) + φ)) (z k))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (z (k+1)) (z k)) atTop (𝓝 0) := by sorry

theorem normalGradeOneMore : ForsytheKrylov.NormalContract.GradeOneMore := by sorry

theorem normalPlaneCircle : ForsytheKrylov.NormalContract.PlaneCircle := by sorry

theorem logarithmicShadowing : FullShadowing := by sorry

theorem positiveWitness : ForsytheKrylov.HermitianContract.PositiveWitness := by sorry

theorem squareRootChange : ForsytheKrylov.HermitianContract.SquareRootChange := by sorry

theorem smallPositive : ForsytheKrylov.HermitianContract.SmallPositive := by sorry

theorem gradeTermination : ForsytheKrylov.HermitianContract.GradeTermination := by sorry

theorem quadraticBound : ForsytheKrylov.HermitianContract.QuadraticBound := by sorry

theorem productMoments : ForsytheKrylov.HermitianContract.Moments := by sorry

theorem positiveEnergyLimit : ForsytheKrylov.HermitianContract.EnergyLimit := by sorry

theorem limitingGrade : ForsytheKrylov.HermitianContract.LimitingGrade := by sorry

theorem returnMaps : ReturnMaps := by sorry

theorem phaseDrift : Drift := by sorry

theorem cyclic : CyclicReduction := by sorry

theorem signedMinimum : KrylovAnalysis.MixedContract.SignedMinimum := by sorry

theorem quarticArithmetic : KrylovAnalysis.MixedContract.QuarticArithmetic := by sorry

theorem leastOrderCircles : ForsytheKrylov.NormalContract.LeastOrderCircles := by sorry

theorem residualPolynomialLimits : ForsytheKrylov.HermitianContract.ResidualPolynomialLimits := by sorry

theorem operatorPhases : ForsytheKrylov.NormalOperatorContract.OperatorPhases := by sorry

theorem realCircles : ForsytheKrylov.NormalRealContract.RealCircles := by sorry

theorem adaptiveWeights : AdaptiveWeights := by sorry

theorem gradeBound : ForsytheKrylov.ClassificationTarget.GradeBound := by sorry

theorem positiveClassification : ForsytheKrylov.ClassificationTarget.PositiveClassification := by sorry

theorem oneStep : ForsytheKrylov.HermitianOneContract.OneStep := by sorry

theorem matrixOneStep : ∀ (n : ℕ) (A : ForsytheKrylov.ClassificationTarget.CMat n) (b : ForsytheKrylov.ClassificationTarget.CVec n) (x : ℕ → ForsytheKrylov.ClassificationTarget.CVec n), A.IsHermitian → IsUnit A.det → ForsytheKrylov.ClassificationTarget.mrRun 1 A b x → ForsytheKrylov.ClassificationTarget.good (fun k => ForsytheKrylov.ClassificationTarget.residual A b (x k)) := by sorry

theorem commonZero : KrylovAnalysis.MixedContract.CommonZero := by sorry

theorem transverseBranch : KrylovAnalysis.MixedContract.TransverseBranch := by sorry

theorem signedAngles : ForsytheKrylov.HermitianGradeContract.SignedAngles := by sorry

theorem minimalSupportParity : ForsytheKrylov.HermitianGradeContract.MinimalSupportParity := by sorry

theorem reciprocalTransport : ForsytheKrylov.HermitianGradeContract.ReciprocalTransport := by sorry

theorem cyclicThreshold : CyclicThreshold := by sorry

theorem richardsonEndpoints : RichardsonEndpoints := by sorry

theorem fixedMetrics : FixedMetrics := by sorry

theorem directionEquivalence : DirectionEquivalence := by sorry

theorem signedSpectralCrossing : KrylovAnalysis.MixedContract.SpectralCrossing := by sorry

theorem oppositeClassification : ForsytheKrylov.OppositeContract.Classification := by sorry

theorem affineArnoldiCross : ForsytheKrylov.ArnoldiContract.AffineCross := by sorry

theorem symmetricArnoldi : ForsytheKrylov.ArnoldiSymmetricContract.Classification := by sorry

theorem pairedWeights : ForsytheKrylov.OppositeSpectralContract.PairedWeights := by sorry

theorem twoStep : ForsytheKrylov.HermitianTwoContract.TwoStep := by sorry

theorem singularOne : ForsytheKrylov.RangeContract.ShortHermitian 1 := by sorry

theorem singularTwo : ForsytheKrylov.RangeContract.ShortHermitian 2 := by sorry

theorem leastSquaresLimit : ForsytheKrylov.RangeContract.LeastSquaresLimit := by sorry

theorem minAres : ForsytheKrylov.RangeContract.MinAres := by sorry

theorem circlePhase : ForsytheKrylov.RangeContract.CirclePhase := by sorry

theorem extremalPair : ForsytheKrylov.FurtherContract.extremalPair := by sorry

theorem alternatingMinimum : ForsytheKrylov.FurtherContract.AlternatingMinimum := by sorry

theorem rectangularWitness : ForsytheKrylov.FurtherContract.RectangularWitness := by sorry

theorem metricMinima : ForsytheKrylov.FurtherContract.MetricMinima := by sorry

theorem hermitianDimension : ForsytheKrylov.DimensionContract.HermitianDimension := by sorry

theorem singularThree : ForsytheKrylov.RangeContract.ShortHermitian 3 := by sorry

theorem shortRestarts : ForsytheKrylov.DimensionContract.ShortRestarts := by sorry

theorem affineArnoldiConverse : ForsytheKrylov.ArnoldiContract.AffineCrossInverse := by sorry

theorem unitaryOrbit : ForsytheKrylov.NormalOrbitContract.UnitaryOrbit := by sorry

theorem leastAffineOrder : ForsytheKrylov.NormalOrbitContract.LeastAffineOrder := by sorry

theorem signedQuarticPeriodic : KrylovAnalysis.SignedODEContract.QuarticPeriodic := by sorry

theorem adaptiveBounds : KrylovTheorems.AdaptiveBounds := by sorry

theorem signedExpansion : ForsytheKrylov.SignedEulerContract.ParametricExpansion := by sorry

theorem leastDimensionClassification : ForsytheKrylov.PositiveComplexContract.LeastDimensionClassification := by sorry

theorem normalLowGrade : ForsytheKrylov.NormalLowGradeContract.FirstCycle := by sorry

theorem hermitianArnoldi : ForsytheKrylov.ArnoldiComplexContract.Classification := by sorry

theorem fullSupportExclusion : ForsytheKrylov.HermitianContract.FullSupportExclusion := by sorry

theorem signedPhaseGram : KrylovTheorems.SignedPhaseGram := by sorry

theorem restartedCGClassification : ForsytheKrylov.SharpComplexContract.RestartedCGClassification := by sorry

theorem positiveIndependentRuns : ForsytheKrylov.PositiveComplexRunsContract.IndependentRuns := by sorry

theorem positiveDirections : ForsytheKrylov.PositiveComplexRunsContract.DirectionCorrespondence := by sorry

theorem orbitFlowBlocks : KrylovTheorems.OrbitFlowBlocks := by sorry

theorem flowBlocks : KrylovTheorems.FlowBlocks := by sorry

theorem sharpIncrements : KrylovTheorems.SharpIncrements := by sorry

theorem uniformFlowBlocks : KrylovTheorems.UniformOrbitFlowBlocks := by sorry

theorem localFlowSteps : KrylovTheorems.LocalFlowSteps := by sorry

theorem flowHessian : KrylovTheorems.FlowHessian := by sorry

theorem arnoldiCGCorrespondence : ForsytheKrylov.ArnoldiCGContract.OrbitCorrespondence := by sorry

theorem arnoldiTermination : ForsytheKrylov.ArnoldiTerminationContract.Dichotomy := by sorry

theorem prescribedPhaseShadowing : PrescribedPhaseShadowing := by sorry

theorem nonconstantObservableInterval : NonconstantObservableInterval := by sorry

theorem matrixOneStepTrichotomy : ForsytheKrylov.HermitianCompletionContract.MatrixOneStep := by sorry

theorem signedWeightAnalytic : ForsytheKrylov.SupplementWeightAnalyticContract.SignedWeightAnalytic := by sorry

theorem wideRootIsolation : ForsytheKrylov.WideRootContract.WideRootIsolation := by sorry

theorem smallDualWeights : ForsytheKrylov.SmallDualWeightsContract.SmallDualWeights := by sorry

theorem euclideanRemainderBound : ForsytheKrylov.SupplementEuclideanRemainderContract.EuclideanRemainder := by sorry

theorem fixedGap : ForsytheKrylov.FixedGapContract.FixedGap := by sorry

theorem coreWeightProfileIntervals : CoreWeightProfileIntervals :=
  by sorry

theorem coreWeightIntervals : CoreWeightIntervals :=
  by sorry

theorem lowGradeWeightLimits : ForsytheKrylov.LowGradeWeights.ParityObservations := by sorry

theorem prescribedQuarticWeightIntervals :
    KrylovAnalysis.PrescribedWeightIntervals.SelectedQuarticWeights := by sorry

theorem quarticAnalyticCharts : QuarticAnalyticCharts :=
  by sorry

theorem quarticEquilibria : QuarticEquilibria :=
  by sorry

theorem quarticCoordinateFields : QuarticCoordinateFields := by sorry

theorem quarticScalarConjugacy : QuarticScalarConjugacy := by sorry

theorem quarticFourierHessian : QuarticFourierHessian := by sorry

end KrylovTheorems
