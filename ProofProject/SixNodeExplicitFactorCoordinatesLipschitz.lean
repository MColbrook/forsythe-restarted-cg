module

public import ProofProject.CompactLipschitz
public import ProofProject.ThreeStepCompletionRegularity
public import ProofProject.SixNodeSmoothRecoveredCoordinates

@[expose] public section


/-!
# Compact Lipschitz control of the full six-node factor coordinates

The affine-normal part of `sixNodeExplicitFactorCoordinates` uses both the
current cubic and the cubic after one weight-map step.  Thus a plain regular
compact for the current weight does not control all denominators.  A
transition compact does: it supplies determinant and energy margins at the
current weight and at its one-step image.  This module turns that observation
into a uniform Lipschitz estimate and then transfers summable pseudo-orbit
defects to the full explicit coordinate vector.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- On any compact subset of the positive regular chart, the full explicit
factor-coordinate map has one Lipschitz constant. -/
theorem exists_real_lipschitz_bound_sixNodeExplicitFactorCoordinates_on_compact_positive_regular
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {K : Set (Fin 6 → ℝ)} (hK : IsCompact K)
    (hpos : ∀ w ∈ K, ∀ i, 0 < w i)
    (heval : ∀ w ∈ K, ∀ i,
      threeStepWeightEval lam w (lam i) ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ K, ∀ v ∈ K,
        dist (sixNodeExplicitFactorCoordinates lam w)
            (sixNodeExplicitFactorCoordinates lam v) ≤
          L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt hK
  intro w hw
  exact (contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
    hlam (hpos w hw) (heval w hw)).of_le (by simp)

/-- Transition-compact determinant and energy margins give smoothness of the
full explicit coordinate map, without requiring strict positivity at the
simplex boundary. -/
theorem contDiffAt_sixNodeExplicitFactorCoordinates_of_mem_transitionCompact
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w : Fin 6 → ℝ}
    (hw : w ∈ threeStepWeightTransitionCompact lam delta energy) :
    ContDiffAt ℝ ⊤ (sixNodeExplicitFactorCoordinates lam) w := by
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    threeStepWeightRegularCompact_det_ne hdelta hw.1
  have hH : threeStepWeightEnergy lam w ≠ 0 :=
    threeStepWeightRegularCompact_energy_ne henergy hw.1
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 :=
    threeStepWeightRegularCompact_det_ne hdelta hw.2
  have hEnergy : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ threeStepWeightEnergy lam v) w :=
    contDiffAt_threeStepWeightEnergy lam hdet
  have hK : ContDiffAt ℝ ⊤
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet hH j
  have hU : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalCoefficients lam) w := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet hH hdetNext j
  change ContDiffAt ℝ ⊤
    (fun v : Fin 6 → ℝ ↦
      (threeStepWeightEnergy lam v,
        sixNodeExplicitRecoveredQuadraticCoefficients lam v,
        sixNodeExplicitFactorNormalCoefficients lam v)) w
  exact hEnergy.prodMk (hK.prodMk hU)

/-- The full explicit factor coordinates are uniformly Lipschitz on a
determinant- and energy-safe transition compact. -/
theorem exists_real_lipschitz_bound_sixNodeExplicitFactorCoordinates_transitionCompact
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightTransitionCompact lam delta energy,
        ∀ v ∈ threeStepWeightTransitionCompact lam delta energy,
          dist (sixNodeExplicitFactorCoordinates lam w)
              (sixNodeExplicitFactorCoordinates lam v) ≤
            L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightTransitionCompact
      lam hdelta henergy)
  intro w hw
  exact
    (contDiffAt_sixNodeExplicitFactorCoordinates_of_mem_transitionCompact
      lam hlam hdelta henergy hw).of_le (by simp)

/-- Eventual membership of two sequences in one transition compact transfers
a summable weight discrepancy to a summable full-coordinate discrepancy. -/
theorem summable_dist_sixNodeExplicitFactorCoordinates_of_eventually_transitionCompact
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w v : ℕ → Fin 6 → ℝ}
    (hw : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact lam delta energy)
    (hv : ∀ᶠ n in atTop,
      v n ∈ threeStepWeightTransitionCompact lam delta energy)
    (hWV : Summable (fun n ↦ dist (w n) (v n))) :
    Summable (fun n ↦
      dist (sixNodeExplicitFactorCoordinates lam (w n))
        (sixNodeExplicitFactorCoordinates lam (v n))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.and hv)
  obtain ⟨L, _hL, hLip⟩ :=
    exists_real_lipschitz_bound_sixNodeExplicitFactorCoordinates_transitionCompact
      lam hlam hdelta henergy
  have hshiftWeight : Summable (fun n ↦
      dist (w (N + n)) (v (N + n))) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff N).2 hWV
  have hshiftCoordinates : Summable (fun n ↦
      dist (sixNodeExplicitFactorCoordinates lam (w (N + n)))
        (sixNodeExplicitFactorCoordinates lam (v (N + n)))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ dist_nonneg) (fun n ↦ ?_)
      (hshiftWeight.mul_left L)
    have hn := hN (N + n) (Nat.le_add_right N n)
    exact hLip _ hn.1 _ hn.2
  apply (summable_nat_add_iff N).1
  simpa [Nat.add_comm] using hshiftCoordinates

/-- The pseudo-orbit form used for completion dynamics: summable discrepancy
between the next retracted point and the current exact return remains
summable after applying all five explicit factor coordinates. -/
theorem summable_dist_sixNodeExplicitFactorCoordinates_pseudoorbit_of_eventually_transitionCompact
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w : ℕ → Fin 6 → ℝ}
    (hnext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightTransitionCompact lam delta energy)
    (hreturn : ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightTransitionCompact lam delta energy)
    (hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn lam (w n)))) :
    Summable (fun n ↦
      dist (sixNodeExplicitFactorCoordinates lam (w (n + 1)))
        (sixNodeExplicitFactorCoordinates lam
          (threeStepWeightReturn lam (w n)))) := by
  exact
    summable_dist_sixNodeExplicitFactorCoordinates_of_eventually_transitionCompact
      lam hlam hdelta henergy hnext hreturn hdefect

end

end ProofProject
