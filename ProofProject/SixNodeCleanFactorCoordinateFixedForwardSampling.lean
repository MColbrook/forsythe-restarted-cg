module

public import ProofProject.SixNodeCleanFactorCoordinateRegularSquare
public import ProofProject.SixNodeCompletionFixedForwardCompactness

@[expose] public section


/-!
# Sampling the clean full-coordinate fixed-forward germ

The full factor-coordinate inequality is transported back to an arbitrary
positive pseudo-orbit subsequence converging to its clean fixed centre. The
local inverse is used only through its source neighbourhood; all
incoming and returned normals are then identified with the fields already
stored by `SixNodePseudoOrbitFactorSequenceData`.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

set_option maxHeartbeats 5000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem cleanFactorCoordinateCurrentLowerNormal_eq_incoming
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeExplicitFactorCoordinates lam (w n)) =
      data.lowerIncomingNormal n := by
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hroot : sixNodeLowerRootOfCoefficients
      (sixNodeExplicitFactorCoordinates lam (w n)).2.1 = rho n := by
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam (w n)).coeff 0 = _
      rw [hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam (w n)).coeff 1 = _
      rw [hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  have hdegree : (sixNodeExplicitFactorNormal lam (w n)).natDegree ≤ 1 := by
    rw [hnormal]
    exact (data.block n).chain.1.1
  have hcoordinateNormal :
      sixNodeFactorCoordinateNormal
          (sixNodeExplicitFactorCoordinates lam (w n)) =
        (data.block n).normal0 :=
    (sixNodeFactorCoordinateNormal_explicitFactorCoordinates hdegree).trans
      hnormal
  unfold sixNodeCleanFactorCoordinateCurrentLowerNormal
  rw [hroot]
  symm
  rw [lowerIncomingNormal, ← hcoordinateNormal]
  simp [sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients_eval,
    sixNodeAffineCoefficientEval_apply]

theorem cleanFactorCoordinateCurrentUpperNormal_eq_incoming
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeExplicitFactorCoordinates lam (w n)) =
      data.upperIncomingNormal n := by
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hroot : sixNodeUpperRootOfCoefficients
      (sixNodeExplicitFactorCoordinates lam (w n)).2.1 = sigma n := by
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam (w n)).coeff 0 = _
      rw [hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam (w n)).coeff 1 = _
      rw [hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  have hdegree : (sixNodeExplicitFactorNormal lam (w n)).natDegree ≤ 1 := by
    rw [hnormal]
    exact (data.block n).chain.1.1
  have hcoordinateNormal :
      sixNodeFactorCoordinateNormal
          (sixNodeExplicitFactorCoordinates lam (w n)) =
        (data.block n).normal0 :=
    (sixNodeFactorCoordinateNormal_explicitFactorCoordinates hdegree).trans
      hnormal
  unfold sixNodeCleanFactorCoordinateCurrentUpperNormal
  rw [hroot]
  symm
  rw [upperIncomingNormal, ← hcoordinateNormal]
  simp [sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients_eval,
    sixNodeAffineCoefficientEval_apply]

end SixNodePseudoOrbitFactorSequenceData

namespace SixNodeClusterSubsequenceFixedForwardData

/-- Every positive coprime completion cluster supplies the exact
subsequence-local fixed-multiplier data used by the compactness reducer. -/
theorem nonempty_of_positiveCoprime
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {lowerRoot upperRoot : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C lowerRoot) *
        (Polynomial.X - Polynomial.C upperRoot))
    (hlowerRoot : lowerRoot ∈ Ioo (lam 1) (lam 2))
    (hupperRoot : upperRoot ∈ Ioo (lam 3) (lam 4))
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  let a := sixNodeExplicitFactorCoordinates lam base
  let W := sixNodeActualCoordinateWeight
    hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
  have heval : ∀ i, threeStepWeightEval lam base (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hord.injective hbasePos hbaseFixed
  have hcoord : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam) base :=
    contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hord.injective hbasePos heval
  obtain ⟨hlowerGerm, hupperGerm⟩ :=
    eventually_sixNodeCleanFactorCoordinateReturnedNormals_fixedMultiplier
      hord hbasePos hbaseSum hbaseFixed hbaseCoprime hK
        hlowerRoot hupperRoot hm
  refine ⟨⟨?_⟩⟩
  intro phi _hphi hw
  let x : ℕ → SixNodeFactorCoordinateSpace := fun n ↦
    sixNodeExplicitFactorCoordinates lam (w (phi n))
  have hx : Tendsto x atTop (nhds a) := by
    exact hcoord.continuousAt.tendsto.comp hw
  have hlowerTail := hx.eventually hlowerGerm
  have hupperTail := hx.eventually hupperGerm
  let tangent : ℕ → SixNodeProbabilityTangent := fun n ↦
    sixNodeProbabilityTangentBetween
      (w (phi n)) base (hwSum (phi n)) hbaseSum
  have htangent : Tendsto tangent atTop (nhds 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ w (phi n) - base) atTop
      (nhds (0 : Fin 6 → ℝ))
    have hsub : Tendsto (fun n ↦ w (phi n) - base) atTop
        (nhds (base - base)) := hw.sub tendsto_const_nhds
    simpa only [sub_self] using hsub
  let chart := sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
  have hzeroSource : (0 : SixNodeProbabilityTangent) ∈ chart.source := by
    simpa only [chart] using
      zero_mem_sixNodeLocalFactorCoordinateHomeomorph_source
        hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
  have hsource : chart.source ∈ nhds (0 : SixNodeProbabilityTangent) :=
    chart.open_source.mem_nhds hzeroSource
  have hoverlap := htangent.eventually hsource
  constructor
  · filter_upwards [hlowerTail, hoverlap] with n hn hoverlapN
    have hreconstruct : W (x n) = w (phi n) := by
      exact sixNodeActualCoordinateWeight_eq_of_recenter_source
        hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
          (hwSum (phi n)) (x n) rfl hoverlapN
    have hcurrent := data.cleanFactorCoordinateCurrentLowerNormal_eq_incoming
      hord (phi n)
    have hreturned :
        sixNodeCleanFactorCoordinateReturnedLowerNormal
            hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime (x n) =
          data.lowerReturnedNormal (phi n) := by
      calc
        sixNodeCleanFactorCoordinateReturnedLowerNormal
            hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime (x n) =
            sixNodeActualWeightMovingLowerRootNormalReturn lam (W (x n)) := rfl
        _ = sixNodeActualWeightMovingLowerRootNormalReturn lam (w (phi n)) := by
          rw [hreconstruct]
        _ = data.lowerReturnedNormal (phi n) :=
          data.actualWeightMovingLowerRootNormalReturn_eq_returned
            hord (phi n)
    simpa only [x, hcurrent, hreturned] using hn
  · filter_upwards [hupperTail, hoverlap] with n hn hoverlapN
    have hreconstruct : W (x n) = w (phi n) := by
      exact sixNodeActualCoordinateWeight_eq_of_recenter_source
        hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
          (hwSum (phi n)) (x n) rfl hoverlapN
    have hcurrent := data.cleanFactorCoordinateCurrentUpperNormal_eq_incoming
      hord (phi n)
    have hreturned :
        sixNodeCleanFactorCoordinateReturnedUpperNormal
            hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime (x n) =
          data.upperReturnedNormal (phi n) := by
      calc
        sixNodeCleanFactorCoordinateReturnedUpperNormal
            hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime (x n) =
            sixNodeActualWeightMovingUpperRootNormalReturn lam (W (x n)) := rfl
        _ = sixNodeActualWeightMovingUpperRootNormalReturn lam (w (phi n)) := by
          rw [hreconstruct]
        _ = data.upperReturnedNormal (phi n) :=
          data.actualWeightMovingUpperRootNormalReturn_eq_returned
            hord (phi n)
    simpa only [x, hcurrent, hreturned] using hn

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
