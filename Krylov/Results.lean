module
public import Krylov.FourierHessian
public import Krylov.BranchFieldIdentityFormula
public import Krylov.QuarticBranchChartsContract
public import Krylov.QuarticBranchCharts
public import Krylov.QuarticPulledBackField

public import Krylov.LowGradeWeights
public import Krylov.PrescribedWeightIntervals
public import Krylov.CoreWeightIntervalsContract
public import Krylov.CoreWeightIntervals

public import Krylov.ShadowObservables
public import Krylov.NormalResult
public import Krylov.HermitianResult
public import Krylov.ShadowResult
public import Krylov.AuxResult
public import Krylov.MixedResult
public import Krylov.NormalMatrixResult

public import Krylov.NormalOperatorResult
public import Krylov.NormalRealResult
public import Krylov.AdaptiveResult

public import Krylov.GradeMatrix
public import Krylov.HermitianOneResult
public import Krylov.HermitianGradeResult
public import Krylov.MixedZero
public import Krylov.MixedTransverse

public import Krylov.ApplicationsResult
public import Krylov.MixedSpectralBranch
public import Krylov.OppositeThreshold
public import Krylov.ArnoldiAffine

public import Krylov.ArnoldiWitness
public import Krylov.OppositeSpectralResult
public import Krylov.HermitianTwoResult
public import Krylov.RangeResult

public import Krylov.FurtherResult

public import Krylov.HermitianThreeResult
public import Krylov.ArnoldiInverse

public import Krylov.NormalOrbitClosure
public import Krylov.NormalAffineCycles

public import Krylov.SignedODEResult

public import Krylov.AdaptiveBoundsResult
public import Krylov.SignedEulerResult

public import Krylov.ConsequenceClassification

public import Krylov.HermitianLeastDimension

public import Krylov.NormalLowGrade
public import Krylov.ArnoldiComplexResult
public import Krylov.HermitianFullSupportResult
public import Krylov.SignedGramResult

public import Krylov.SharpComplexResult
public import Krylov.PositiveComplexRuns
public import Krylov.PositiveComplexSphere

public import Krylov.ShadowOrbitFlow
public import Krylov.ShadowFlowResult
public import Krylov.ShadowIncrementResult

public import Krylov.ShadowUniformFlow
public import Krylov.ShadowFlowStepResult
public import Krylov.ShadowFlowHessian

public import Krylov.ArnoldiCG

public import Krylov.ArnoldiTermination
public import Krylov.FlowCompletionResult
public import Krylov.HermitianCompletion
public import Krylov.SupplementWeightAnalytic
public import Krylov.WideRootIsolation
public import Krylov.SmallDualWeights
public import Krylov.SupplementEuclideanRemainder
public import Krylov.FixedGap

@[expose] public section

namespace KrylovTheorems

open Filter Set
open scoped Topology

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
      ∀ s t : ℝ, Ψ (γ s) = Ψ (γ t)) :=
  KrylovAnalysis.observableLimits hN hT hc hp hU hzU hz hΨ hu

theorem vanishingIncrements {E : Type*} [MetricSpace E] (N : ℕ) (φ : ℝ)
    (γ : ℝ → E) (K : NNReal) (z : ℕ → E) (hN : 1 ≤ N) (hγ : LipschitzWith K γ)
    (hz : Tendsto (fun k : ℕ ↦ dist (γ (Real.log (((N+k : ℕ) : ℝ) / N) + φ)) (z k))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (z (k+1)) (z k)) atTop (𝓝 0) :=
  KrylovAnalysis.logShadowIncrements γ hγ hN φ z hz

theorem normalGradeOneMore : ForsytheKrylov.NormalContract.GradeOneMore := ForsytheKrylov.Normal.gradeOneMore

theorem normalPlaneCircle : ForsytheKrylov.NormalContract.PlaneCircle := ForsytheKrylov.Normal.planeCircle

theorem logarithmicShadowing : FullShadowing := KrylovAnalysis.fullShadowing

theorem positiveWitness : ForsytheKrylov.HermitianContract.PositiveWitness := ForsytheKrylov.Hermitian.positiveWitness

theorem squareRootChange : ForsytheKrylov.HermitianContract.SquareRootChange := ForsytheKrylov.Hermitian.squareRootChange

theorem smallPositive : ForsytheKrylov.HermitianContract.SmallPositive := ForsytheKrylov.Hermitian.smallPositive

theorem gradeTermination : ForsytheKrylov.HermitianContract.GradeTermination := ForsytheKrylov.Hermitian.gradeTermination

theorem quadraticBound : ForsytheKrylov.HermitianContract.QuadraticBound := ForsytheKrylov.Hermitian.quadraticBound

theorem productMoments : ForsytheKrylov.HermitianContract.Moments := ForsytheKrylov.Hermitian.productMoments

theorem positiveEnergyLimit : ForsytheKrylov.HermitianContract.EnergyLimit := ForsytheKrylov.Hermitian.positiveEnergyLimit

theorem limitingGrade : ForsytheKrylov.HermitianContract.LimitingGrade := ForsytheKrylov.Hermitian.limitingGrade

theorem returnMaps : ReturnMaps := KrylovAnalysis.checkedReturnMaps

theorem phaseDrift : Drift := KrylovAnalysis.checkedDrift

theorem cyclic : CyclicReduction := KrylovAnalysis.checkedCyclic

theorem signedMinimum : KrylovAnalysis.MixedContract.SignedMinimum := KrylovAnalysis.signedMinimum

theorem quarticArithmetic : KrylovAnalysis.MixedContract.QuarticArithmetic := KrylovAnalysis.quarticArithmetic

theorem leastOrderCircles : ForsytheKrylov.NormalContract.LeastOrderCircles := ForsytheKrylov.NormalMatrix.leastOrderCircles

theorem residualPolynomialLimits : ForsytheKrylov.HermitianContract.ResidualPolynomialLimits := ForsytheKrylov.Hermitian.residualPolynomialLimits

theorem operatorPhases : ForsytheKrylov.NormalOperatorContract.OperatorPhases := ForsytheKrylov.NormalSpectral.operatorPhases

theorem realCircles : ForsytheKrylov.NormalRealContract.RealCircles := ForsytheKrylov.NormalReal.realCircles

theorem adaptiveWeights : AdaptiveWeights := KrylovAnalysis.Adaptive.adaptiveWeights

theorem gradeBound : ForsytheKrylov.ClassificationTarget.GradeBound := ForsytheKrylov.GradeMatrix.gradeBound

theorem positiveClassification : ForsytheKrylov.ClassificationTarget.PositiveClassification := ForsytheKrylov.GradeMatrix.positiveClassification

theorem oneStep : ForsytheKrylov.HermitianOneContract.OneStep := ForsytheKrylov.Hermitian.oneStep

theorem matrixOneStep : ∀ (n : ℕ) (A : ForsytheKrylov.ClassificationTarget.CMat n) (b : ForsytheKrylov.ClassificationTarget.CVec n) (x : ℕ → ForsytheKrylov.ClassificationTarget.CVec n), A.IsHermitian → IsUnit A.det → ForsytheKrylov.ClassificationTarget.mrRun 1 A b x → ForsytheKrylov.ClassificationTarget.good (fun k => ForsytheKrylov.ClassificationTarget.residual A b (x k)) := fun _ => ForsytheKrylov.MatrixReduction.oneStep

theorem commonZero : KrylovAnalysis.MixedContract.CommonZero := KrylovAnalysis.Mixed.commonZero

theorem transverseBranch : KrylovAnalysis.MixedContract.TransverseBranch := KrylovAnalysis.Mixed.transverseBranch

theorem signedAngles : ForsytheKrylov.HermitianGradeContract.SignedAngles := ForsytheKrylov.Hermitian.signedAngles

theorem minimalSupportParity : ForsytheKrylov.HermitianGradeContract.MinimalSupportParity := ForsytheKrylov.Hermitian.minimalSupportParity

theorem reciprocalTransport : ForsytheKrylov.HermitianGradeContract.ReciprocalTransport := ForsytheKrylov.Hermitian.reciprocalTransport

theorem cyclicThreshold : CyclicThreshold := KrylovAnalysis.cyclicThreshold

theorem richardsonEndpoints : RichardsonEndpoints := KrylovAnalysis.richardsonEndpoints

theorem fixedMetrics : FixedMetrics := KrylovAnalysis.fixedMetrics

theorem directionEquivalence : DirectionEquivalence := KrylovAnalysis.directionEquivalence

theorem signedSpectralCrossing : KrylovAnalysis.MixedContract.SpectralCrossing := KrylovAnalysis.Mixed.signedSpectralCrossing

theorem oppositeClassification : ForsytheKrylov.OppositeContract.Classification := ForsytheKrylov.Opposite.oppositeClassification

theorem affineArnoldiCross : ForsytheKrylov.ArnoldiContract.AffineCross := ForsytheKrylov.Arnoldi.affineCross

theorem symmetricArnoldi : ForsytheKrylov.ArnoldiSymmetricContract.Classification := ForsytheKrylov.Arnoldi.symmetricClassification

theorem pairedWeights : ForsytheKrylov.OppositeSpectralContract.PairedWeights := ForsytheKrylov.Opposite.pairedWeights

theorem twoStep : ForsytheKrylov.HermitianTwoContract.TwoStep := ForsytheKrylov.Hermitian.twoStep

theorem singularOne : ForsytheKrylov.RangeContract.ShortHermitian 1 := ForsytheKrylov.RangeResult.shortOne

theorem singularTwo : ForsytheKrylov.RangeContract.ShortHermitian 2 := ForsytheKrylov.RangeResult.shortTwo

theorem leastSquaresLimit : ForsytheKrylov.RangeContract.LeastSquaresLimit := ForsytheKrylov.RangeResult.leastSquaresLimit

theorem minAres : ForsytheKrylov.RangeContract.MinAres := ForsytheKrylov.RangeResult.minAres

theorem circlePhase : ForsytheKrylov.RangeContract.CirclePhase := ForsytheKrylov.RangeResult.circlePhase

theorem extremalPair : ForsytheKrylov.FurtherContract.extremalPair := ForsytheKrylov.FurtherResult.extremalPair

theorem alternatingMinimum : ForsytheKrylov.FurtherContract.AlternatingMinimum := ForsytheKrylov.FurtherResult.alternatingMinimum

theorem rectangularWitness : ForsytheKrylov.FurtherContract.RectangularWitness := ForsytheKrylov.FurtherResult.rectangularWitness

theorem metricMinima : ForsytheKrylov.FurtherContract.MetricMinima := ForsytheKrylov.FurtherResult.metricMinima

theorem hermitianDimension : ForsytheKrylov.DimensionContract.HermitianDimension := ForsytheKrylov.Hermitian.hermitianDimension

theorem singularThree : ForsytheKrylov.RangeContract.ShortHermitian 3 := ForsytheKrylov.Hermitian.singularThree

theorem shortRestarts : ForsytheKrylov.DimensionContract.ShortRestarts := ForsytheKrylov.Hermitian.shortRestarts

theorem affineArnoldiConverse : ForsytheKrylov.ArnoldiContract.AffineCrossInverse := ForsytheKrylov.Arnoldi.affineCrossInverse

theorem unitaryOrbit : ForsytheKrylov.NormalOrbitContract.UnitaryOrbit := ForsytheKrylov.NormalOrbit.unitaryOrbit

theorem leastAffineOrder : ForsytheKrylov.NormalOrbitContract.LeastAffineOrder := ForsytheKrylov.NormalOrbit.leastAffineOrder

theorem signedQuarticPeriodic : KrylovAnalysis.SignedODEContract.QuarticPeriodic := KrylovAnalysis.Mixed.quarticPeriodic

theorem adaptiveBounds : KrylovTheorems.AdaptiveBounds := KrylovAnalysis.Adaptive.adaptiveBounds

theorem signedExpansion : ForsytheKrylov.SignedEulerContract.ParametricExpansion := ForsytheKrylov.SignedEuler.parametricExpansion

theorem leastDimensionClassification : ForsytheKrylov.PositiveComplexContract.LeastDimensionClassification := ForsytheKrylov.complexLeastDimensionClassification

theorem normalLowGrade : ForsytheKrylov.NormalLowGradeContract.FirstCycle := ForsytheKrylov.NormalOrbit.firstCycle

theorem hermitianArnoldi : ForsytheKrylov.ArnoldiComplexContract.Classification := ForsytheKrylov.ArnoldiComplex.classification

theorem fullSupportExclusion : ForsytheKrylov.HermitianContract.FullSupportExclusion := ForsytheKrylov.Hermitian.fullSupportExclusion

theorem signedPhaseGram : KrylovTheorems.SignedPhaseGram := KrylovAnalysis.Signed.signedPhaseGram

theorem restartedCGClassification : ForsytheKrylov.SharpComplexContract.RestartedCGClassification := ForsytheKrylov.SharpComplex.restartedCGClassification

theorem positiveIndependentRuns : ForsytheKrylov.PositiveComplexRunsContract.IndependentRuns := ForsytheKrylov.PositiveComplexRuns.independentRuns

theorem positiveDirections : ForsytheKrylov.PositiveComplexRunsContract.DirectionCorrespondence := ForsytheKrylov.PositiveComplexSphere.directionCorrespondence

theorem orbitFlowBlocks : KrylovTheorems.OrbitFlowBlocks := KrylovAnalysis.FlowComparison.orbitFlowBlocks

theorem flowBlocks : KrylovTheorems.FlowBlocks := KrylovAnalysis.FlowComparison.flowBlocks

theorem sharpIncrements : KrylovTheorems.SharpIncrements := KrylovAnalysis.sharpIncrements

theorem uniformFlowBlocks : KrylovTheorems.UniformOrbitFlowBlocks := KrylovAnalysis.FlowComparison.uniformOrbitFlowBlocks

theorem localFlowSteps : KrylovTheorems.LocalFlowSteps := KrylovAnalysis.FlowComparison.localFlowSteps

theorem flowHessian : KrylovTheorems.FlowHessian := KrylovAnalysis.FlowComparison.flowHessian

theorem arnoldiCGCorrespondence : ForsytheKrylov.ArnoldiCGContract.OrbitCorrespondence := ForsytheKrylov.ArnoldiCG.orbitCorrespondence

theorem arnoldiTermination : ForsytheKrylov.ArnoldiTerminationContract.Dichotomy := ForsytheKrylov.ArnoldiTermination.dichotomy

theorem prescribedPhaseShadowing : PrescribedPhaseShadowing :=
  KrylovAnalysis.prescribedPhaseShadowing

theorem nonconstantObservableInterval : NonconstantObservableInterval :=
  KrylovAnalysis.nonconstantObservableInterval

theorem matrixOneStepTrichotomy : ForsytheKrylov.HermitianCompletionContract.MatrixOneStep :=
  ForsytheKrylov.HermitianCompletion.matrixOneStep

theorem signedWeightAnalytic : ForsytheKrylov.SupplementWeightAnalyticContract.SignedWeightAnalytic :=
  ForsytheKrylov.SupplementWeightAnalytic.signedWeightAnalytic

theorem wideRootIsolation : ForsytheKrylov.WideRootContract.WideRootIsolation :=
  ForsytheKrylov.WideRootIsolation.wideRootIsolation

theorem smallDualWeights : ForsytheKrylov.SmallDualWeightsContract.SmallDualWeights :=
  ForsytheKrylov.SmallDualWeights.smallDualWeights

theorem euclideanRemainderBound : ForsytheKrylov.SupplementEuclideanRemainderContract.EuclideanRemainder :=
  ForsytheKrylov.SupplementEuclideanRemainder.euclideanRemainderBound

theorem fixedGap : ForsytheKrylov.FixedGapContract.FixedGap :=
  ForsytheKrylov.FixedGap.fixedGap

theorem coreWeightProfileIntervals : CoreWeightProfileIntervals :=
  KrylovAnalysis.CoreWeightIntervals.coreWeightProfileIntervals

theorem coreWeightIntervals : CoreWeightIntervals :=
  KrylovAnalysis.CoreWeightIntervals.coreWeightIntervals

theorem lowGradeWeightLimits : ForsytheKrylov.LowGradeWeights.ParityObservations := ForsytheKrylov.LowGradeWeights.parityObservations

theorem prescribedQuarticWeightIntervals :
    KrylovAnalysis.PrescribedWeightIntervals.SelectedQuarticWeights :=
  KrylovAnalysis.PrescribedWeightIntervals.selectedQuarticWeights

theorem quarticAnalyticCharts : QuarticAnalyticCharts :=
  fun _ hq ↦ KrylovAnalysis.QuarticBranch.analyticChart hq

theorem quarticEquilibria : QuarticEquilibria :=
  fun _ hq ↦ KrylovAnalysis.QuarticBranch.weightEquilibrium hq

theorem quarticCoordinateFields : QuarticCoordinateFields :=
  KrylovAnalysis.QuarticBranch.coordinateFields

theorem quarticScalarConjugacy : QuarticScalarConjugacy := KrylovAnalysis.QuarticBranch.scalarConjugacy

theorem quarticFourierHessian : QuarticFourierHessian :=
  KrylovAnalysis.FourierHessian.prescribedFourierHessian

end KrylovTheorems
