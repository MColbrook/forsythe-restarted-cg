module

public import ProofProject.SixNodeCompletionLimitSigns
public import ProofProject.SixNodeCompletionRootErrorBridge
public import ProofProject.SixNodeOrbitJointBoundaryControl

@[expose] public section


/-!
# Per-block factor data and joint-chart entry for a six-node completion

The ordered completion retraction is only a summably perturbed two-block
orbit. Consequently the four canonical phases in this file are chosen
separately at every retraction time; no phase-two/next-phase-zero identity is
asserted. The labelled roots of the exact return are likewise kept distinct
from the labelled roots at the next retraction time.

The last theorem records the strongest general compact-tube statement that
the current chart API supports. A convergent sequence of clean recentered
bases has an explicit compact closure `insert limit (range base)`, and a
tangent tending to zero enters the joint charts uniformly after one shift.
Existence or convergence of those clean bases is not inferred
from fixed-sheet cubic signs alone.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- Independent canonical factor chains for every point of a weight
pseudo-orbit, with labelled roots at the current point and at its exact
two-block return.  There are intentionally no cross-time phase identities. -/
structure SixNodePseudoOrbitFactorSequenceData
    (lam : Fin 6 → ℝ) (w : ℕ → Fin 6 → ℝ)
    (rho sigma rhoReturn sigmaReturn : ℕ → ℝ) where
  block : (n : ℕ) → SixNodeCanonicalThreeStepData lam (w n)
  root0 : ∀ n, IsSixNodeInteriorRootPair lam
    (block n).phase0.secondKind (rho n) (sigma n)
  rootReturn : ∀ n, IsSixNodeInteriorRootPair lam
    (block n).phase2.secondKind (rhoReturn n) (sigmaReturn n)

namespace SixNodePseudoOrbitFactorSequenceData

/-- Incoming lower normal of one independently chosen exact-return block. -/
def lowerIncomingNormal
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  (data.block n).normal0.eval (rho n)

/-- Incoming upper normal of one independently chosen exact-return block. -/
def upperIncomingNormal
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  (data.block n).normal0.eval (sigma n)

/-- Exact-return lower normal in the phase-two coordinates of the same
block.  It is not definitionally the next pseudo-orbit incoming normal. -/
def lowerReturnedNormal
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  (data.block n).normal2.eval (rhoReturn n)

/-- Exact-return upper normal in the phase-two coordinates of the same
block. -/
def upperReturnedNormal
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  (data.block n).normal2.eval (sigmaReturn n)

/-- Joint-chart reconstruction for one pseudo-orbit block.  This uses only
the phase-zero factor identity inside that block and therefore does not
identify its returned phase with the next pseudo-orbit point. -/
theorem reconstruct_of_joint
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    (joint : SixNodeOrbitJointChartData hord.injective hSum base center)
    (n : ℕ) :
    sixNodeJointCoordinateWeight hord.injective
        (center n).property.1
        (center n).property.2.1
        (center n).property.2.2.1
        (center n).property.2.2.2
        (base n : Fin 6 → ℝ)
        (sixNodeRootValueNormalFibre lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n)
          ![data.lowerIncomingNormal n, data.upperIncomingNormal n]) =
      w n := by
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hexplicit : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  have hdegree : (sixNodeExplicitFactorNormal lam (w n)).natDegree ≤ 1 := by
    rw [hexplicit]
    exact (data.block n).chain.1.1
  have hnormal : sixNodeFactorCoordinateNormal
      (sixNodeExplicitFactorCoordinates lam (w n)) =
        (data.block n).normal0 :=
    (sixNodeFactorCoordinateNormal_explicitFactorCoordinates hdegree).trans
      hexplicit
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have h := joint.reconstruct_rootValue hord.injective hSum base center
    baseData n hrs
  rw [hnormal] at h
  simpa [lowerIncomingNormal, upperIncomingNormal] using h

end SixNodePseudoOrbitFactorSequenceData

/-- Current/return fixed-sheet signs yield, after one common shift,
independent canonical factor chains with the correctly labelled current and
exact-return roots.  The two root-coordinate pseudo-orbit errors remain
summable after the additional regularity shift.

This theorem composes the completion-limit signs with
`exists_shifted_current_return_rootSequences_with_summableErrors`; callers
do not need to make any root choices themselves. -/
theorem ThreeStepCompletionData.exists_shifted_sixNodePseudoOrbitFactorSequenceData
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    ∃ N : ℕ, ∃ rho sigma rhoReturn sigmaReturn : ℕ → ℝ,
      Nonempty (SixNodePseudoOrbitFactorSequenceData
        (orderedCompletionSpectrum hlam data hcard)
        (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
        rho sigma rhoReturn sigmaReturn) ∧
      Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  have hsigns :=
    data.eventually_ordered_sixNode_current_return_fixedSheetSigns
      hlam hblock hnonzero hcard
  have hcurrentSigns : ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns mu
        (sixNodeCanonicalCubic mu (w n)) :=
    hsigns.mono fun _ hn ↦ hn.1
  have hreturnSigns : ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns mu
        (sixNodeCanonicalCubic mu
          (threeStepWeightReturn mu (w n))) :=
    hsigns.mono fun _ hn ↦ hn.2
  obtain ⟨N₀, rho₀, sigma₀, rhoReturn₀, sigmaReturn₀,
      hwPos₀, _hreturnPos₀, _hcurrentSigns₀, _hreturnSigns₀,
      hrho₀, hsigma₀, hrhoReturn₀, hsigmaReturn₀,
      hfactor₀, hfactorReturn₀, herrRho₀, herrSigma₀⟩ :=
    data.exists_shifted_current_return_rootSequences_with_summableErrors
      hlam hblock hnonzero hcard hcurrentSigns hreturnSigns
  have hphase :=
    data.eventually_ordered_retraction_three_phase_eval_ne_zero
      hlam hblock hcard
  have hphaseTail : ∀ᶠ n in atTop,
      (∀ i : Fin 6,
        threeStepWeightEval mu (w (N₀ + n)) (mu i) ≠ 0) ∧
      (∀ i : Fin 6,
        threeStepWeightEval mu
          (threeStepWeightMap mu (w (N₀ + n))) (mu i) ≠ 0) ∧
      ∀ i : Fin 6,
        threeStepWeightEval mu
          (threeStepWeightReturn mu (w (N₀ + n))) (mu i) ≠ 0 := by
    simpa [Nat.add_comm] using
      (tendsto_add_atTop_nat N₀).eventually hphase
  obtain ⟨M, hM⟩ := eventually_atTop.mp hphaseTail
  let N := N₀ + M
  let rho : ℕ → ℝ := fun n ↦ rho₀ (M + n)
  let sigma : ℕ → ℝ := fun n ↦ sigma₀ (M + n)
  let rhoReturn : ℕ → ℝ := fun n ↦ rhoReturn₀ (M + n)
  let sigmaReturn : ℕ → ℝ := fun n ↦ sigmaReturn₀ (M + n)
  let wTail : ℕ → Fin 6 → ℝ := fun n ↦ w (N + n)
  have hsum (n : ℕ) : ∑ i : Fin 6, wTail n i = 1 := by
    exact (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) (N + n)).2
  have hregular (n : ℕ) : ∀ j : Fin 3, ∀ i : Fin 6,
      threeStepWeightEval mu
        (sixNodeCanonicalWeightOrbit mu (wTail n) (j : ℕ)) (mu i) ≠ 0 := by
    intro j i
    have hn := hM (M + n) (Nat.le_add_right M n)
    fin_cases j
    · simpa [wTail, N, Nat.add_assoc] using hn.1 i
    · simpa [wTail, N, sixNodeCanonicalWeightOrbit,
        Nat.add_assoc] using hn.2.1 i
    · simpa [wTail, N, sixNodeCanonicalWeightOrbit,
        threeStepWeightReturn, Nat.add_assoc] using hn.2.2 i
  have hcanonical (n : ℕ) :
      Nonempty (SixNodeCanonicalThreeStepData mu (wTail n)) := by
    apply nonempty_sixNodeCanonicalThreeStepData
      (orderedCompletionSpectrum_strictMono hlam data hcard).injective
    · intro i
      simpa [wTail, N, Nat.add_assoc] using hwPos₀ (M + n) i
    · exact hsum n
    · exact hregular n
  let blocks : (n : ℕ) → SixNodeCanonicalThreeStepData mu (wTail n) :=
    fun n ↦ Classical.choice (hcanonical n)
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam data hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hroot0 (n : ℕ) : IsSixNodeInteriorRootPair mu
      (blocks n).phase0.secondKind (rho n) (sigma n) := by
    have hphase0 : IsSixNodeCanonicalFactorPhase mu (wTail n)
        (blocks n).phase0 := by
      simpa [wTail] using (blocks n).phase0_canonical
    have hk : (blocks n).phase0.secondKind =
        (X - C (rho n)) * (X - C (sigma n)) := by
      calc
        (blocks n).phase0.secondKind =
            sixNodeExplicitRecoveredQuadratic mu (wTail n) :=
          (sixNodeExplicitRecoveredQuadratic_eq_secondKind
            hord.injective hphase0).symm
        _ = (X - C (rho n)) * (X - C (sigma n)) := by
          simpa [wTail, N, rho, sigma, Nat.add_assoc] using
            hfactor₀ (M + n)
    exact isSixNodeInteriorRootPair_of_factorization hord
      (by simpa [rho] using hrho₀ (M + n))
      (by simpa [sigma] using hsigma₀ (M + n)) hk
  have hrootReturn (n : ℕ) : IsSixNodeInteriorRootPair mu
      (blocks n).phase2.secondKind (rhoReturn n) (sigmaReturn n) := by
    have hphase2 : IsSixNodeCanonicalFactorPhase mu
        (threeStepWeightReturn mu (wTail n)) (blocks n).phase2 := by
      simpa [threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
        (blocks n).phase2_canonical
    have hk : (blocks n).phase2.secondKind =
        (X - C (rhoReturn n)) * (X - C (sigmaReturn n)) := by
      calc
        (blocks n).phase2.secondKind =
            sixNodeExplicitRecoveredQuadratic mu
              (threeStepWeightReturn mu (wTail n)) :=
          (sixNodeExplicitRecoveredQuadratic_eq_secondKind
            hord.injective hphase2).symm
        _ = (X - C (rhoReturn n)) * (X - C (sigmaReturn n)) := by
          simpa [wTail, N, rhoReturn, sigmaReturn, Nat.add_assoc] using
            hfactorReturn₀ (M + n)
    exact isSixNodeInteriorRootPair_of_factorization hord
      (by simpa [rhoReturn] using hrhoReturn₀ (M + n))
      (by simpa [sigmaReturn] using hsigmaReturn₀ (M + n)) hk
  let factorData : SixNodePseudoOrbitFactorSequenceData
      mu wTail rho sigma rhoReturn sigmaReturn := {
    block := blocks
    root0 := hroot0
    rootReturn := hrootReturn }
  have herrRho : Summable (fun n ↦
      |rho (n + 1) - rhoReturn n|) := by
    have hs := (summable_nat_add_iff M).2 herrRho₀
    simpa [rho, rhoReturn, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hs
  have herrSigma : Summable (fun n ↦
      |sigma (n + 1) - sigmaReturn n|) := by
    have hs := (summable_nat_add_iff M).2 herrSigma₀
    simpa [sigma, sigmaReturn, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hs
  refine ⟨N, rho, sigma, rhoReturn, sigmaReturn, ⟨factorData⟩,
    herrRho, herrSigma⟩

/-- A convergent clean-base sequence and a recentering tangent tending to
zero enter a finite family of ordinary joint charts after one shift.  The
compact family used here is explicit: `insert baseLimit (range base)`.

This theorem is generic in the probability-weight sequence;
it applies to the shifted ordered completion retraction as soon as clean
recentered bases with the two displayed convergence properties have been
constructed. -/
theorem exists_shifted_sixNodeOrbitJointChartData_of_tendsto_cleanBase
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {v : ℕ → Fin 6 → ℝ}
    (hSum : ∀ n, ∑ i : Fin 6, v n i = 1)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam v base)
    {baseLimit : SixNodeCleanFixedSheetWeight lam}
    (hbase : Tendsto base atTop (nhds baseLimit))
    (htangent : Tendsto
      (fun n ↦ SixNodeOrbitJointBaseData.tangent hSum base n)
      atTop (nhds 0)) :
    ∃ N : ℕ, ∃ center : ℕ → SixNodeCleanFixedSheetWeight lam,
      SixNodeOrbitJointBaseData lam
          (fun n ↦ v (N + n)) (fun n ↦ base (N + n)) ∧
        SixNodeOrbitJointChartData hlam
          (fun n ↦ hSum (N + n))
          (fun n ↦ base (N + n)) center := by
  let K : Set (SixNodeCleanFixedSheetWeight lam) :=
    insert baseLimit (Set.range base)
  have hK : IsCompact K := by
    exact hbase.isCompact_insert_range
  have hbaseK (n : ℕ) : base n ∈ K := by
    exact Set.mem_insert_iff.mpr (Or.inr ⟨n, rfl⟩)
  obtain ⟨epsilon, hepsilon, hsource⟩ :=
    exists_uniform_sixNodeJointFactorChart_source_radius_of_compact
      hlam hK
  have hsmall : ∀ᶠ n in atTop,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon := by
    have hball := htangent.eventually
      (Metric.ball_mem_nhds (0 : SixNodeProbabilityTangent) hepsilon)
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let vTail : ℕ → Fin 6 → ℝ := fun n ↦ v (N + n)
  let baseTail : ℕ → SixNodeCleanFixedSheetWeight lam :=
    fun n ↦ base (N + n)
  let hSumTail : ∀ n, ∑ i : Fin 6, vTail n i = 1 :=
    fun n ↦ hSum (N + n)
  have hbaseDataTail : SixNodeOrbitJointBaseData lam vTail baseTail := by
    intro n
    exact baseData (N + n)
  have hsmallTail : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSumTail baseTail n‖ < epsilon := by
    intro n
    simpa only [SixNodeOrbitJointBaseData.tangent, vTail, baseTail] using
      hN (N + n) (Nat.le_add_right N n)
  have hbaseTailK (n : ℕ) : baseTail n ∈ K := hbaseK (N + n)
  have hcenterExists (n : ℕ) : ∃ c ∈ K,
      ∀ z : SixNodeProbabilityTangent, ‖z‖ < epsilon →
        (((baseTail n : SixNodeCleanFixedSheetWeight lam) :
            Fin 6 → ℝ), z) ∈
          (sixNodeCleanFixedSheetJointFactorChart hlam c).source :=
    hsource (baseTail n) (hbaseTailK n)
  choose center hcenterK hcenter using hcenterExists
  have hjoint : SixNodeOrbitJointChartData
      hlam hSumTail baseTail center := by
    intro n
    exact hcenter n
      (SixNodeOrbitJointBaseData.tangent hSumTail baseTail n)
      (hsmallTail n)
  refine ⟨N, center, ?_, ?_⟩
  · simpa only [vTail, baseTail] using hbaseDataTail
  · simpa only [baseTail, hSumTail] using hjoint

end

end ProofProject
