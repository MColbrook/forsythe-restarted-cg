module

public import ProofProject.SixNodePositiveLinearGcdRegularSquare
public import ProofProject.SixNodeCleanFactorCoordinateFixedForwardSampling

@[expose] public section


/-!
# Sampling a positive probability-tangent fixed-forward germ

A local fixed-multiplier inequality in the affine probability chart can be
sampled directly along every normalized pseudo-orbit subsequence converging
to the chart centre.  No inverse factor chart or coprimality hypothesis is
needed for this elementary transport.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology BigOperators

namespace SixNodeClusterSubsequenceFixedForwardData

/-- Direct sampling of lower and upper fixed-forward germs stated in the
positive probability-tangent chart. -/
theorem nonempty_of_positiveTangentFixedForwardGerms
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {m : ℝ}
    (hlower : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      0 ≤ sixNodePositiveTangentCurrentLowerNormal lam base z →
        m * sixNodePositiveTangentCurrentLowerNormal lam base z ≤
          sixNodePositiveTangentReturnedLowerNormal lam base z)
    (hupper : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      0 ≤ sixNodePositiveTangentCurrentUpperNormal lam base z →
        m * sixNodePositiveTangentCurrentUpperNormal lam base z ≤
          sixNodePositiveTangentReturnedUpperNormal lam base z) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  refine ⟨⟨?_⟩⟩
  intro phi _hphi hw
  let tangent : ℕ → SixNodeProbabilityTangent := fun n ↦
    sixNodeProbabilityTangentBetween
      (w (phi n)) base (hwSum (phi n)) hbaseSum
  have htangent : Tendsto tangent atTop
      (nhds (0 : SixNodeProbabilityTangent)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ w (phi n) - base) atTop
      (nhds (0 : Fin 6 → ℝ))
    have hsub : Tendsto (fun n ↦ w (phi n) - base) atTop
        (nhds (base - base)) := hw.sub tendsto_const_nhds
    simpa only [sub_self] using hsub
  have hlowerTail := htangent.eventually hlower
  have hupperTail := htangent.eventually hupper
  constructor
  · filter_upwards [hlowerTail] with n hn
    have hchart : sixNodeProbabilityAffineChart base (tangent n) =
        w (phi n) := by
      funext i
      have hi := congrFun
        (sixNodeTangentWeight_probabilityTangentBetween
          (w (phi n)) base (hwSum (phi n)) hbaseSum) i
      simpa [tangent, sixNodeProbabilityAffineChart,
        sixNodeTangentWeight] using hi
    have hcurrent := data.cleanFactorCoordinateCurrentLowerNormal_eq_incoming
      hord (phi n)
    have hreturned := data.actualWeightMovingLowerRootNormalReturn_eq_returned
      hord (phi n)
    simpa only [sixNodePositiveTangentCurrentLowerNormal,
      sixNodePositiveTangentReturnedLowerNormal, hchart, hcurrent,
      hreturned] using hn
  · filter_upwards [hupperTail] with n hn
    have hchart : sixNodeProbabilityAffineChart base (tangent n) =
        w (phi n) := by
      funext i
      have hi := congrFun
        (sixNodeTangentWeight_probabilityTangentBetween
          (w (phi n)) base (hwSum (phi n)) hbaseSum) i
      simpa [tangent, sixNodeProbabilityAffineChart,
        sixNodeTangentWeight] using hi
    have hcurrent := data.cleanFactorCoordinateCurrentUpperNormal_eq_incoming
      hord (phi n)
    have hreturned := data.actualWeightMovingUpperRootNormalReturn_eq_returned
      hord (phi n)
    simpa only [sixNodePositiveTangentCurrentUpperNormal,
      sixNodePositiveTangentReturnedUpperNormal, hchart, hcurrent,
      hreturned] using hn

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
