module

public import ProofProject.SixNodePositiveRootIncrementRankTwoColon
public import ProofProject.SixNodeCompletionClusterwiseActualPrimaryCases
public import ProofProject.SixNodeCompletionRawRootColonSampling
public import ProofProject.SixNodeCleanFactorCoordinateFixedForwardSampling

@[expose] public section


/-!
# Actual-primary witnesses at positive rank-two clusters

The positive probability chart reconstructs each positive pseudo-orbit
weight exactly.  Therefore the two local root colons can be sampled without
an inverse factor chart: current roots, returned roots, and incoming normals
all become the corresponding fields of the chosen canonical block.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

private theorem positiveTangent_chart_probabilityTangentBetween
    {base v : Fin 6 → ℝ}
    (hv : ∑ i : Fin 6, v i = 1)
    (hbase : ∑ i : Fin 6, base i = 1) :
    sixNodeProbabilityAffineChart base
        (sixNodeProbabilityTangentBetween v base hv hbase) = v := by
  funext i
  have hi := congrFun
    (sixNodeTangentWeight_probabilityTangentBetween v base hv hbase) i
  simpa [sixNodeProbabilityAffineChart, sixNodeTangentWeight] using hi

/-- Exact current-root sampling in the positive probability chart. -/
theorem positiveTangent_currentRoots_probabilityTangentBetween_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1) (n : ℕ) :
    let p := sixNodeProbabilityTangentBetween
      (w n) base (hwSum n) hbaseSum
    sixNodePositiveTangentCurrentLowerRoot lam base p = rho n ∧
      sixNodePositiveTangentCurrentUpperRoot lam base p = sigma n := by
  dsimp only
  let p := sixNodeProbabilityTangentBetween
    (w n) base (hwSum n) hbaseSum
  have hchart : sixNodeProbabilityAffineChart base p = w n :=
    positiveTangent_chart_probabilityTangentBetween (hwSum n) hbaseSum
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  constructor
  · apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base p)).coeff 0 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base p)).coeff 1 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  · apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base p)).coeff 0 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base p)).coeff 1 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs

/-- Exact returned-root sampling in the positive probability chart. -/
theorem positiveTangent_returnedRoots_probabilityTangentBetween_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1) (n : ℕ) :
    let p := sixNodeProbabilityTangentBetween
      (w n) base (hwSum n) hbaseSum
    sixNodePositiveTangentReturnedLowerRoot lam base p = rhoReturn n ∧
      sixNodePositiveTangentReturnedUpperRoot lam base p = sigmaReturn n := by
  dsimp only
  let p := sixNodeProbabilityTangentBetween
    (w n) base (hwSum n) hbaseSum
  have hchart : sixNodeProbabilityAffineChart base p = w n :=
    positiveTangent_chart_probabilityTangentBetween (hwSum n) hbaseSum
  have hfactor := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hrs : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  constructor
  · apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeProbabilityAffineChart base p))).coeff 0 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeProbabilityAffineChart base p))).coeff 1 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  · apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeProbabilityAffineChart base p))).coeff 0 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeProbabilityAffineChart base p))).coeff 1 = _
      rw [hchart, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs

/-- A positive rank-two root colon supplies an actual-primary witness on
every convergent positive pseudo-orbit subsequence. -/
theorem
    nonempty_actualPrimarySubsequenceWitnessData_of_positive_pairSubmersion
    {lam base : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (hrho₀ : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hsigma₀ : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds base))
    (rankTwo : SixNodePositiveTangentMovingNormalPairSubmersionData
      lam base) :
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      Nonempty (SixNodeActualPrimarySubsequenceWitnessData
        data phi crossBound) := by
  have horder : rho₀ < sigma₀ :=
    hrho₀.2.trans (hord.2.2.1.trans hsigma₀.1)
  have hdet : (finiteMomentGram 3 lam base).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hbasePos
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbasePos
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam base i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hord.injective hbasePos hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hnextPos
  have henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hnextPos).ne'
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho₀).ne'
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma₀).ne'
  let p : ℕ → SixNodeProbabilityTangent := fun n ↦
    sixNodeProbabilityTangentBetween
      (w (phi n)) base (hwSum (phi n)) hbaseSum
  have hp : Tendsto p atTop (nhds (0 : SixNodeProbabilityTangent)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ w (phi n) - base) atTop
      (nhds (0 : Fin 6 → ℝ))
    have hsub : Tendsto (fun n ↦ w (phi n) - base) atTop
        (nhds (base - base)) := hw.sub tendsto_const_nhds
    simpa only [sub_self] using hsub
  obtain ⟨lowerA, lowerB, hlowerAContinuous, hlowerBContinuous,
      hlowerA₀, _hlowerFixed, hlowerColon⟩ :=
    exists_sixNodePositiveTangentLowerRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
      hord.injective hbasePos hbaseSum hdet henergyPos.ne' hdetNext
        henergyNext hfixed hK horder hlowerGap hupperGap rankTwo
  obtain ⟨upperA, upperB, hupperAContinuous, hupperBContinuous,
      hupperA₀, _hupperFixed, hupperColon⟩ :=
    exists_sixNodePositiveTangentUpperRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
      hord.injective hbasePos hbaseSum hdet henergyPos.ne' hdetNext
        henergyNext hfixed hK horder hlowerGap hupperGap rankTwo
  have hlowerAAt : ContinuousAt lowerA 0 :=
    hlowerAContinuous.self_of_nhds
  have hlowerBAt : ContinuousAt lowerB 0 :=
    hlowerBContinuous.self_of_nhds
  have hupperAAt : ContinuousAt upperA 0 :=
    hupperAContinuous.self_of_nhds
  have hupperBAt : ContinuousAt upperB 0 :=
    hupperBContinuous.self_of_nhds
  obtain ⟨_hrho, _hsigma, _hlowerDelta, _hupperDelta, _hlowerQ,
      _hupperQ, hlowerRegularizedSmooth, hupperRegularizedSmooth⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hord.injective hdet henergyPos.ne' hdetNext henergyNext hfixed hK
        horder hlowerGap hupperGap
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerA (p n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperA (p n)
  let lowerTransverse : ℕ → ℝ := fun n ↦ lowerB (p n)
  let upperTransverse : ℕ → ℝ := fun n ↦ upperB (p n)
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base (p n))
      atTop (nhds 0) := by
    have ht := (hlowerAAt.sub
      hlowerRegularizedSmooth.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦ lowerA (p n) -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base (p n))
      atTop (nhds (lowerA 0 -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base 0)) at ht
    rw [hlowerA₀, sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base (p n))
      atTop (nhds 0) := by
    have ht := (hupperAAt.sub
      hupperRegularizedSmooth.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦ upperA (p n) -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base (p n))
      atTop (nhds (upperA 0 -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base 0)) at ht
    rw [hupperA₀, sub_self] at ht
    simpa only [upperPrimary] using ht
  have hcurrentRoots (n : ℕ) :
      sixNodePositiveTangentCurrentLowerRoot lam base (p n) = rho (phi n) ∧
        sixNodePositiveTangentCurrentUpperRoot lam base (p n) =
          sigma (phi n) := by
    simpa only [p] using
      positiveTangent_currentRoots_probabilityTangentBetween_eq
        hord data hbaseSum hwSum (phi n)
  have hreturnedRoots (n : ℕ) :
      sixNodePositiveTangentReturnedLowerRoot lam base (p n) =
          rhoReturn (phi n) ∧
        sixNodePositiveTangentReturnedUpperRoot lam base (p n) =
          sigmaReturn (phi n) := by
    simpa only [p] using
      positiveTangent_returnedRoots_probabilityTangentBetween_eq
        hord data hbaseSum hwSum (phi n)
  have hchart (n : ℕ) :
      sixNodeProbabilityAffineChart base (p n) = w (phi n) := by
    simpa only [p] using
      positiveTangent_chart_probabilityTangentBetween
        (hwSum (phi n)) hbaseSum
  have hlowerRegularizedSample (n : ℕ) :
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam base (p n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    unfold sixNodePositiveTangentLowerRootRegularizedPrincipal
    rw [hchart n, (hcurrentRoots n).1, (hcurrentRoots n).2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam base (p n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    unfold sixNodePositiveTangentUpperRootRegularizedPrincipal
    rw [hchart n, (hcurrentRoots n).1, (hcurrentRoots n).2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).2.symm
  have hlowerTracking : Tendsto (fun n ↦
      lowerPrimary n - sixNodeLowerRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hlowerTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hlowerRegularizedSample n]
  have hupperTracking : Tendsto (fun n ↦
      upperPrimary n - sixNodeUpperRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hupperTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hupperRegularizedSample n]
  have hlowerTransverseTendsto : Tendsto lowerTransverse atTop
      (nhds (lowerB 0)) := by
    change Tendsto (lowerB ∘ p) atTop (nhds (lowerB 0))
    exact hlowerBAt.tendsto.comp hp
  have hupperTransverseTendsto : Tendsto upperTransverse atTop
      (nhds (upperB 0)) := by
    change Tendsto (upperB ∘ p) atTop (nhds (upperB 0))
    exact hupperBAt.tendsto.comp hp
  obtain ⟨Clower, hClower, hlowerBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto
      hlowerTransverseTendsto
  obtain ⟨Cupper, hCupper, hupperBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto
      hupperTransverseTendsto
  let crossBound := max Clower Cupper
  have hcrossBound : 0 ≤ crossBound :=
    hClower.trans (le_max_left Clower Cupper)
  have htransverseBound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound := by
    filter_upwards [hlowerBound, hupperBound] with n hnLower hnUpper
    exact ⟨hnLower.trans (le_max_left _ _),
      hnUpper.trans (le_max_right _ _)⟩
  have hlocalColon : ∀ᶠ n in atTop,
      sixNodePositiveTangentLowerRootGapNormalizedIncrement
            lam base (p n) =
        sixNodePositiveTangentCurrentLowerNormal lam base (p n) *
            lowerA (p n) +
          sixNodeUpperRootGapWeight lam
              (sixNodePositiveTangentCurrentUpperRoot lam base (p n)) *
            sixNodePositiveTangentCurrentUpperNormal lam base (p n) ^ 2 *
              lowerB (p n) ∧
      sixNodePositiveTangentUpperRootGapNormalizedIncrement
            lam base (p n) =
        sixNodePositiveTangentCurrentUpperNormal lam base (p n) *
            upperA (p n) +
          sixNodeLowerRootGapWeight lam
              (sixNodePositiveTangentCurrentLowerRoot lam base (p n)) *
            sixNodePositiveTangentCurrentLowerNormal lam base (p n) ^ 2 *
              upperB (p n) :=
    hp.eventually (hlowerColon.and hupperColon)
  have hcolon : ∀ᶠ n in atTop,
      rhoReturn (phi n) - rho (phi n) =
          sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 * lowerTransverse n) ∧
        sigmaReturn (phi n) - sigma (phi n) =
          sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 * upperTransverse n) := by
    filter_upwards [hlocalColon] with n hn
    have hlowerNormal := data.cleanFactorCoordinateCurrentLowerNormal_eq_incoming
      hord (phi n)
    have hupperNormal := data.cleanFactorCoordinateCurrentUpperNormal_eq_incoming
      hord (phi n)
    have hlowerGapN : sixNodeLowerRootGapWeight lam (rho (phi n)) ≠ 0 :=
      (sixNodeLowerRootGapWeight_pos (data.root0 (phi n)).2.1).ne'
    have hupperGapN : sixNodeUpperRootGapWeight lam (sigma (phi n)) ≠ 0 :=
      (sixNodeUpperRootGapWeight_pos (data.root0 (phi n)).2.2).ne'
    have hlower := hn.1
    have hupper := hn.2
    rw [sixNodePositiveTangentLowerRootGapNormalizedIncrement,
      sixNodePositiveTangentLowerRootIncrement,
      (hreturnedRoots n).1, (hcurrentRoots n).1,
      (hcurrentRoots n).2] at hlower
    rw [sixNodePositiveTangentUpperRootGapNormalizedIncrement,
      sixNodePositiveTangentUpperRootIncrement,
      (hreturnedRoots n).2, (hcurrentRoots n).2,
      (hcurrentRoots n).1] at hupper
    have hcurrentLowerNormal :
        sixNodePositiveTangentCurrentLowerNormal lam base (p n) =
          data.lowerIncomingNormal (phi n) := by
      simpa only [sixNodePositiveTangentCurrentLowerNormal, hchart n] using
        hlowerNormal
    have hcurrentUpperNormal :
        sixNodePositiveTangentCurrentUpperNormal lam base (p n) =
          data.upperIncomingNormal (phi n) := by
      simpa only [sixNodePositiveTangentCurrentUpperNormal, hchart n] using
        hupperNormal
    rw [hcurrentLowerNormal, hcurrentUpperNormal] at hlower hupper
    constructor
    · have hm := (div_eq_iff hlowerGapN).mp hlower
      simpa only [lowerPrimary, lowerTransverse, mul_comm] using hm
    · have hm := (div_eq_iff hupperGapN).mp hupper
      simpa only [upperPrimary, upperTransverse, mul_comm] using hm
  refine ⟨crossBound, hcrossBound, ⟨{
    lowerPrimary := lowerPrimary
    upperPrimary := upperPrimary
    lowerTransverse := lowerTransverse
    upperTransverse := upperTransverse
    lowerTracking := hlowerTracking
    upperTracking := hupperTracking
    transverseBound := htransverseBound
    colon := hcolon }⟩⟩

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
