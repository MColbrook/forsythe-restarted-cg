module

public import ProofProject.SpectralAnalyticExternalRootGerm

@[expose] public section


/-!
# The elevated state germ before tangent/Hopf persistence

The root-continuation layer already supplies the equality and opposite-sheet
roots at one common finite elevation distance. This module gives the next
state-level facts needed by the Hopf crossing: the continued recovery root remains away
from both elevated phase polynomials and from both continued external roots.
It also identifies the analytic core/removed split at the base parameter with
the exact positive scalar successor, so no root permutation is hidden at the
state-to-tangent boundary.

-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 1000000

/-! ## Recovery denominators -/

/-- Evaluation of the elevated incoming polynomial at the continued recovery
root. -/
def spectralElevatedRecoveryEvalP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance q : ℝ) : ℝ :=
  (oneStepElevatedP distance (source.P q)).eval
    (source.germ.recovery q)

/-- Evaluation of the elevated partner polynomial at the continued recovery
root. -/
def spectralElevatedRecoveryEvalQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance q : ℝ) : ℝ :=
  (oneStepElevatedQ distance (source.Q q)).eval
    (source.germ.recovery q)

theorem spectralElevatedRecoveryEvalP_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance : ℝ) :
    AnalyticAt ℝ (spectralElevatedRecoveryEvalP source distance)
      source.parameter := by
  have hgraph : AnalyticAt ℝ
      (fun q ↦ (q, source.germ.recovery q)) source.parameter :=
    analyticAt_id.prod source.recovery_analyticAt
  change AnalyticAt ℝ
    (spectralElevatedEvalP source distance ∘
      fun q ↦ (q, source.germ.recovery q)) source.parameter
  exact (spectralElevatedEvalP_analyticAt source distance
    (source.germ.recovery source.parameter)).comp
      (f := fun q ↦ (q, source.germ.recovery q)) hgraph

theorem spectralElevatedRecoveryEvalQ_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance : ℝ) :
    AnalyticAt ℝ (spectralElevatedRecoveryEvalQ source distance)
      source.parameter := by
  have hgraph : AnalyticAt ℝ
      (fun q ↦ (q, source.germ.recovery q)) source.parameter :=
    analyticAt_id.prod source.recovery_analyticAt
  change AnalyticAt ℝ
    (spectralElevatedEvalQ source distance ∘
      fun q ↦ (q, source.germ.recovery q)) source.parameter
  exact (spectralElevatedEvalQ_analyticAt source distance
    (source.germ.recovery source.parameter)).comp
      (f := fun q ↦ (q, source.germ.recovery q)) hgraph

theorem SpectralAnalyticQFullRootGerm.recoveryEvalP_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQFullRootGerm source) :
    spectralElevatedRecoveryEvalP source roots.scalar.distance
      source.parameter ≠ 0 := by
  unfold spectralElevatedRecoveryEvalP oneStepElevatedP
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  apply mul_ne_zero
  · exact sub_ne_zero.mpr (ne_of_lt roots.recovery_lt_distance)
  · exact source.P_recovery_ne

theorem SpectralAnalyticQFullRootGerm.recoveryEvalQ_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQFullRootGerm source) :
    spectralElevatedRecoveryEvalQ source roots.scalar.distance
      source.parameter ≠ 0 := by
  unfold spectralElevatedRecoveryEvalQ oneStepElevatedQ
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    exact ne_of_lt (roots.recovery_lt_distance.trans
      (lt_add_one roots.scalar.distance))
  · exact source.Q_recovery_ne

theorem SpectralAnalyticQFullRootGerm.recoveryEvalP_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQFullRootGerm source) :
    ∀ᶠ q in nhds source.parameter,
      spectralElevatedRecoveryEvalP source roots.scalar.distance q ≠
        0 :=
  (spectralElevatedRecoveryEvalP_analyticAt
    source roots.scalar.distance).continuousAt.eventually_ne
      roots.recoveryEvalP_ne_zero

theorem SpectralAnalyticQFullRootGerm.recoveryEvalQ_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQFullRootGerm source) :
    ∀ᶠ q in nhds source.parameter,
      spectralElevatedRecoveryEvalQ source roots.scalar.distance q ≠
        0 :=
  (spectralElevatedRecoveryEvalQ_analyticAt
    source roots.scalar.distance).continuousAt.eventually_ne
      roots.recoveryEvalQ_ne_zero

/-! ## Root-label compatibility and external separation -/

/-- The analytic core labels at the base parameter are the core
labels of the exact positive scalar successor. -/
theorem SpectralAnalyticQRootGerm.coreRoot_at_parameter
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQRootGerm source) :
    roots.coreRoot source.parameter =
      roots.scalar.target.factor.coreRoot (by
        have hr := source.restart_ge_four
        omega) := by
  funext i
  unfold SpectralAnalyticQRootGerm.coreRoot
    ScalarEqualityFactorConfiguration.coreRoot
  rw [roots.root_at_parameter]

/-- The analytic complementary labels at the base parameter are the complementary labels of the exact positive scalar successor. -/
theorem SpectralAnalyticQRootGerm.removedRoot_at_parameter
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQRootGerm source) :
    roots.removedRoot source.parameter = fun i ↦
      let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
        have hr := source.restart_ge_four
        omega
      roots.scalar.target.factor.root
        (Fin.cast split (Fin.natAdd ((r + 1) + 2) i)) := by
  funext i
  unfold SpectralAnalyticQRootGerm.removedRoot
  rw [roots.root_at_parameter]

/-- The continued opposite-sheet nodes remain separated from the continued
recovery root locally in the family parameter. -/
theorem SpectralAnalyticQFullRootGerm.external_recovery_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQFullRootGerm source) :
    ∀ᶠ q in nhds source.parameter, ∀ g,
      roots.externalRoot q g ≠ source.germ.recovery q := by
  rw [Filter.eventually_all]
  intro g
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) g
  have hexternal : AnalyticAt ℝ (fun q ↦ roots.externalRoot q g)
      source.parameter := by
    change AnalyticAt ℝ (proj ∘ roots.externalRoot) source.parameter
    exact (proj.analyticAt (roots.externalRoot source.parameter)).comp
      roots.externalRoot_analyticAt
  have hdiff := (hexternal.sub source.recovery_analyticAt).continuousAt
  have hbase : roots.externalRoot source.parameter g -
      source.germ.recovery source.parameter ≠ 0 :=
    sub_ne_zero.mpr (roots.external_recovery_ne_at_parameter g)
  filter_upwards [hdiff.eventually_ne hbase] with q hq
  exact sub_ne_zero.mp hq

/-- Every elevated core root remains separated from the continued recovery
root locally.  At the base point this follows from the strictly positive
phase weight of the exact scalar successor; analyticity then preserves the
separation. -/
theorem SpectralAnalyticQFullRootGerm.core_recovery_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (roots : SpectralAnalyticQFullRootGerm source) :
    ∀ᶠ q in nhds source.parameter, ∀ i,
      roots.coreRoot q i ≠ source.germ.recovery q := by
  rw [Filter.eventually_all]
  intro i
  have hbaseTarget :
      roots.scalar.target.factor.coreRoot (by
          have hr := source.restart_ge_four
          omega) i ≠ roots.scalar.target.recovery := by
    intro heq
    have hpos := roots.scalar.target.phaseP_pos i
    simp only [ScalarEqualityFactorConfiguration.phaseWeightP] at hpos
    rw [heq] at hpos
    norm_num at hpos
  have hbase : roots.coreRoot source.parameter i ≠
      source.germ.recovery source.parameter := by
    rw [roots.coreRoot_at_parameter]
    have hrec : roots.scalar.target.recovery =
        source.germ.recovery source.parameter := by
      exact roots.scalar.target_recovery_eq
    rw [← hrec]
    exact hbaseTarget
  have hcore := roots.coreRoot_analyticAt i
  have hdiff := (hcore.sub source.recovery_analyticAt).continuousAt
  filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hbase)] with q hq
  exact sub_ne_zero.mp hq

/-! ## The completed state boundary -/

/-- All root, recovery, and positive-amplitude data required before the
generic tangent construction. The remaining theorem is now the
construction and convergence of the elevated tangent columns, not recovery
denominator or root-label bookkeeping. -/
structure SpectralElevatedStateBoundary {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  roots : SpectralAnalyticQFullRootGerm source
  recoveryEvalP_ne_eventually : ∀ᶠ q in nhds source.parameter,
    spectralElevatedRecoveryEvalP source roots.scalar.distance q ≠ 0
  recoveryEvalQ_ne_eventually : ∀ᶠ q in nhds source.parameter,
    spectralElevatedRecoveryEvalQ source roots.scalar.distance q ≠ 0
  external_recovery_ne_eventually : ∀ᶠ q in nhds source.parameter,
    ∀ g, roots.externalRoot q g ≠ source.germ.recovery q
  core_recovery_ne_eventually : ∀ᶠ q in nhds source.parameter,
    ∀ i, roots.coreRoot q i ≠ source.germ.recovery q
  amplitude_pos : ∀ g, 0 < source.germ.amplitude source.parameter g

/-- Every configuration has the complete elevated state
boundary at one explicit finite distance. -/
theorem SpectralElevatableHopfConfiguration.exists_elevatedStateBoundary
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralElevatedStateBoundary source) := by
  rcases source.exists_analyticQFullRootGerm with ⟨roots⟩
  exact ⟨
    { roots := roots
      recoveryEvalP_ne_eventually := roots.recoveryEvalP_ne_eventually
      recoveryEvalQ_ne_eventually := roots.recoveryEvalQ_ne_eventually
      external_recovery_ne_eventually :=
        roots.external_recovery_ne_eventually
      core_recovery_ne_eventually := roots.core_recovery_ne_eventually
      amplitude_pos := source.amplitude_pos }⟩

end

end ProofProject
