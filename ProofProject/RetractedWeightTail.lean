module

public import ProofProject.FourNodePseudoOrbit

@[expose] public section


/-!
# A single regular tail for a geometrically retracted weight orbit

This module gives the topological bookkeeping in the restart-two proof.
An exact probability-weight orbit that eventually lies in the strong compact
regular set, and whose mass off a fixed face is geometrically small, has one
shifted tail on which

* the actual weights are regular,
* their normalized face retractions are regular,
* the returns of those retractions are regular, and
* the retracted sequence is a geometric pseudo-orbit.

The result uses only determinant and energy margins. In particular it does
not require the coordinates on the limiting face to stay uniformly positive.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000

theorem retractedWeight_mem_stdSimplex_of_outside_le_half
    {S : Finset ι} {w : ι → ℝ}
    (hw : w ∈ stdSimplex ℝ ι)
    (hhalf : weightOutsideMass S w ≤ 1 / 2) :
    faceRetraction S w ∈ stdSimplex ℝ ι := by
  exact faceRetraction_mem_stdSimplex hw (by
    simpa [weightOutsideMass] using hhalf)

theorem twoStepWeightReturn_mem_stdSimplex_of_transition
    {lam w : ι → ℝ} {delta energy : ℝ}
    (henergy : 0 < energy)
    (hw : w ∈ twoStepTransitionCompact lam delta energy) :
    twoStepWeightReturn lam w ∈ stdSimplex ℝ ι := by
  have hTwNonneg : ∀ i, 0 ≤ twoStepWeightMap lam w i :=
    twoStepWeightMap_nonneg hw.1.1.1.1
  exact ⟨twoStepWeightMap_nonneg hTwNonneg,
    twoStepWeightMap_sum
      (twoStepRegularCompact_energy_ne henergy hw.2)⟩

/-- Shift an exact weight orbit once so that actual weights, retractions, and
retracted returns all occupy one weak compact transition set.  The same
geometric ratio is retained after the shift; its leading constant need not be
enlarged because `0 ≤ theta < 1`. -/
theorem exists_retracted_geometric_regular_tail
    {lam : ι → ℝ} {S : Finset ι} {w : ℕ → ι → ℝ}
    {delta energy C theta : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hC : 0 ≤ C) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hprob : ∀ n, w n ∈ stdSimplex ℝ ι)
    (hreturn : ∀ n, w (n + 1) = twoStepWeightReturn lam (w n))
    (hout : ∀ n, weightOutsideMass S (w n) ≤ C * theta ^ n)
    (hstrong : ∀ᶠ n in atTop,
      w n ∈ twoStepTransitionCompact lam (2 * delta) (2 * energy)) :
    ∃ N : ℕ, ∃ D : ℝ,
      0 ≤ D ∧
      let wTail : ℕ → ι → ℝ := fun n ↦ w (N + n)
      let vTail : ℕ → ι → ℝ := fun n ↦ faceRetraction S (wTail n)
      (∀ n, wTail n ∈ twoStepTransitionCompact lam delta energy) ∧
      (∀ n, vTail n ∈ twoStepTransitionCompact lam delta energy) ∧
      (∀ n, twoStepWeightReturn lam (vTail n) ∈
        twoStepTransitionCompact lam delta energy) ∧
      (∀ n, dist (vTail n) (wTail n) ≤ 2 * C * theta ^ n) ∧
      (∀ n, dist (vTail (n + 1))
          (twoStepWeightReturn lam (vTail n)) ≤ D * theta ^ n) := by
  obtain ⟨r, hr, hstable⟩ :=
    exists_transitionCompact_stability_radius lam hdelta henergy
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_twoStepWeightReturn_transitionCompact
      lam hdelta henergy
  have hpow : Tendsto (fun n : ℕ ↦ theta ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one htheta0 htheta1
  have henv : Tendsto (fun n : ℕ ↦ C * theta ^ n) atTop (nhds 0) :=
    by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C) atTop (nhds C)).mul hpow)
  have hretEnv : Tendsto (fun n : ℕ ↦ 2 * (C * theta ^ n)) atTop (nhds 0) :=
    by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (nhds 2)).mul henv)
  have hmapEnv : Tendsto
      (fun n : ℕ ↦ L * (2 * (C * theta ^ n))) atTop (nhds 0) :=
    by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ L) atTop (nhds L)).mul hretEnv)
  have hhalfEventually : ∀ᶠ n in atTop, C * theta ^ n < 1 / 2 :=
    henv.eventually (eventually_lt_nhds (by norm_num))
  have hretEventually : ∀ᶠ n in atTop, 2 * (C * theta ^ n) < r :=
    hretEnv.eventually (eventually_lt_nhds hr)
  have hmapEventually : ∀ᶠ n in atTop,
      L * (2 * (C * theta ^ n)) < r :=
    hmapEnv.eventually (eventually_lt_nhds hr)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hstrong.and (hhalfEventually.and (hretEventually.and hmapEventually)))
  have hstrongTail (n : ℕ) :
      w (N + n) ∈ twoStepTransitionCompact lam (2 * delta) (2 * energy) :=
    (hN (N + n) (Nat.le_add_right N n)).1
  have hweakTail (n : ℕ) :
      w (N + n) ∈ twoStepTransitionCompact lam delta energy := by
    apply twoStepTransitionCompact_mono
      (show delta ≤ 2 * delta by linarith)
      (show energy ≤ 2 * energy by linarith)
      (hstrongTail n)
  have hshiftOut (n : ℕ) :
      weightOutsideMass S (w (N + n)) ≤ C * theta ^ n := by
    calc
      weightOutsideMass S (w (N + n)) ≤ C * theta ^ (N + n) := hout (N + n)
      _ = C * (theta ^ N * theta ^ n) := by rw [pow_add]
      _ ≤ C * (1 * theta ^ n) := by
        gcongr
        exact pow_le_one₀ htheta0 htheta1.le
      _ = C * theta ^ n := by ring
  have hhalfTail (n : ℕ) :
      weightOutsideMass S (w (N + n)) ≤ 1 / 2 := by
    exact (hout (N + n)).trans
      ((hN (N + n) (Nat.le_add_right N n)).2.1).le
  have hretDist (n : ℕ) :
      dist (faceRetraction S (w (N + n))) (w (N + n)) ≤
        2 * (C * theta ^ (N + n)) := by
    calc
      dist (faceRetraction S (w (N + n))) (w (N + n)) ≤
          2 * weightOutsideMass S (w (N + n)) := by
        apply faceRetraction_dist_le_twice_outsideMass
          (hprob (N + n)).1 (hprob (N + n)).2
        simpa [weightOutsideMass] using hhalfTail n
      _ ≤ 2 * (C * theta ^ (N + n)) :=
        mul_le_mul_of_nonneg_left (hout (N + n)) (by norm_num)
  have hretClose (n : ℕ) :
      dist (faceRetraction S (w (N + n))) (w (N + n)) < r :=
    (hretDist n).trans_lt
      ((hN (N + n) (Nat.le_add_right N n)).2.2.1)
  have hretTail (n : ℕ) :
      dist (faceRetraction S (w (N + n))) (w (N + n)) ≤
        2 * C * theta ^ n := by
    calc
      dist (faceRetraction S (w (N + n))) (w (N + n)) ≤
          2 * weightOutsideMass S (w (N + n)) := by
        apply faceRetraction_dist_le_twice_outsideMass
          (hprob (N + n)).1 (hprob (N + n)).2
        simpa [weightOutsideMass] using hhalfTail n
      _ ≤ 2 * (C * theta ^ n) :=
        mul_le_mul_of_nonneg_left (hshiftOut n) (by norm_num)
      _ = 2 * C * theta ^ n := by ring
  have hvSimplex (n : ℕ) :
      faceRetraction S (w (N + n)) ∈ stdSimplex ℝ ι :=
    retractedWeight_mem_stdSimplex_of_outside_le_half
      (hprob (N + n)) (hhalfTail n)
  have hvCompact (n : ℕ) :
      faceRetraction S (w (N + n)) ∈
        twoStepTransitionCompact lam delta energy :=
    hstable _ (hstrongTail n) _ (hvSimplex n) (hretClose n)
  have hGvClose (n : ℕ) :
      dist (twoStepWeightReturn lam (faceRetraction S (w (N + n))))
          (w (N + n + 1)) < r := by
    have hLipBound := hLip (w (N + n)) (hweakTail n)
      (faceRetraction S (w (N + n))) (hvCompact n)
    have hdistSymm :
        dist (w (N + n)) (faceRetraction S (w (N + n))) ≤
          2 * (C * theta ^ (N + n)) := by
      simpa only [dist_comm] using hretDist n
    calc
      dist (twoStepWeightReturn lam (faceRetraction S (w (N + n))))
          (w (N + n + 1)) =
          dist (twoStepWeightReturn lam (w (N + n)))
            (twoStepWeightReturn lam (faceRetraction S (w (N + n)))) := by
        rw [hreturn (N + n)]
        exact dist_comm _ _
      _ ≤ L * dist (w (N + n)) (faceRetraction S (w (N + n))) := hLipBound
      _ ≤ L * (2 * (C * theta ^ (N + n))) :=
        mul_le_mul_of_nonneg_left hdistSymm hL
      _ < r := (hN (N + n) (Nat.le_add_right N n)).2.2.2
  have hGvCompact (n : ℕ) :
      twoStepWeightReturn lam (faceRetraction S (w (N + n))) ∈
        twoStepTransitionCompact lam delta energy := by
    have hcenter : w (N + n + 1) ∈
        twoStepTransitionCompact lam (2 * delta) (2 * energy) := by
      simpa [Nat.add_assoc] using hstrongTail (n + 1)
    exact hstable _ hcenter _
      (twoStepWeightReturn_mem_stdSimplex_of_transition henergy (hvCompact n))
      (hGvClose n)
  have hreturnTail (n : ℕ) :
      w (N + (n + 1)) = twoStepWeightReturn lam (w (N + n)) := by
    simpa [Nat.add_assoc] using hreturn (N + n)
  obtain ⟨D, hD, hpseudo⟩ :=
    retracted_weight_pseudoorbit_geometric hdelta henergy hC htheta0
      (fun n ↦ hprob (N + n)) hreturnTail hshiftOut hhalfTail
      hweakTail hvCompact
  exact ⟨N, D, hD, hweakTail, hvCompact, hGvCompact, hretTail, hpseudo⟩

end

end ProofProject
