module

public import ProofProject.FiveNodeCompletionTransverseActualFirstJet
public import ProofProject.FiveNodeCompletionTransverseRecurrence

@[expose] public section


/-!
# Finite-coordinate closure of the five-node transverse recurrence

This module isolates the shortest non-Taylor route from the actual
finite-external return to the sign conclusion in the five-node estimates. Turning on the
external squared masses one coordinate at a time absorbs all stable modes
against the nonempty neutral family. Thus the only intrinsic input left is
the zero-external (unforced) decrement.

The theorem is stated directly for the collision-safe continued coordinate,
so the exact returned-core transport and completion convergence are consumed
here rather than left to a caller.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-coordinate barrier on the actual completion tail.

The three analytic hypotheses have the smallest useful scope:

* `hunforced` is the pure five-node decrement;
* `hsmooth` gives one-dimensional integration on the actual external box;
* `hneutralSlope` and `hallSlope` are the uniform first-derivative bounds on
 that box.

All orbit algebra, stable-mode absorption, exact transport to `q (n+1)`, and
the final `q_n → 0` order argument are discharged internally. -/
theorem eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_finiteBarrier
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {ell r alpha k0 L : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hpivotIcc : ∀ {v : Fin 5 → ℝ},
      MapClusterPt v atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard v ∈ Icc ell r)
    (hside : r < alpha ∨ alpha < ell)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (hunforced : ∀ᶠ n in atTop,
      fiveNodeContinuedTransverseQ
          (orderedCompletionSpectrum hlam data hcard) alpha
          (fiveNodeExternalReturnedCoreRescaled
            (orderedCompletionSpectrum hlam data hcard) lam
            (orderedCompletionRetraction hlam data hcard n) data.energy 0) ≤
        fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard alpha n)
    (hsmooth : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0 (fiveNodeCompletionActualExternalMass data n k)) →
        ContDiffAt ℝ 1
          (fun E ↦ fiveNodeContinuedTransverseQ
            (orderedCompletionSpectrum hlam data hcard) alpha
            (fiveNodeExternalReturnedCoreRescaled
              (orderedCompletionSpectrum hlam data hcard) lam
              (orderedCompletionRetraction hlam data hcard n)
              data.energy E)) Z)
    (hneutralSlope : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0 (fiveNodeCompletionActualExternalMass data n k)) →
        ∀ k ∈ threeStepCompletionNeutralIndices data,
          (fderiv ℝ
            (fun E ↦ fiveNodeContinuedTransverseQ
              (orderedCompletionSpectrum hlam data hcard) alpha
              (fiveNodeExternalReturnedCoreRescaled
                (orderedCompletionSpectrum hlam data hcard) lam
                (orderedCompletionRetraction hlam data hcard n)
                data.energy E)) Z) (Pi.single k 1) ≤ -k0)
    (hallSlope : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0 (fiveNodeCompletionActualExternalMass data n k)) →
        ∀ k : ι,
          (fderiv ℝ
            (fun E ↦ fiveNodeContinuedTransverseQ
              (orderedCompletionSpectrum hlam data hcard) alpha
              (fiveNodeExternalReturnedCoreRescaled
                (orderedCompletionSpectrum hlam data hcard) lam
                (orderedCompletionRetraction hlam data hcard n)
                data.energy E)) Z) (Pi.single k 1) ≤ L) :
    ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let E : ℕ → ι → ℝ := fiveNodeCompletionActualExternalMass data
  let q : ℕ → ℝ :=
    fiveNodeCompletionActualContinuedTransverseQ hlam data hcard alpha
  let returned : ℕ → (ι → ℝ) → ℝ := fun n Z ↦
    fiveNodeContinuedTransverseQ mu alpha
      (fiveNodeExternalReturnedCoreRescaled
        mu lam (w n) data.energy Z)
  have hE (n : ℕ) (k : ι) : 0 ≤ E n k := by
    dsimp [E, fiveNodeCompletionActualExternalMass,
      fiveNodeCompletionExternalMass]
    split <;> simp [spectralWeight, sq_nonneg]
  have habsorb : ∀ᶠ n in atTop,
      L * (∑ k, if k ∈ threeStepCompletionNeutralIndices data then
          0 else E n k) ≤
        k0 * (∑ k, if k ∈ threeStepCompletionNeutralIndices data then
          E n k else 0) := by
    filter_upwards
      [data.eventually_stableMass_coefficient_absorbed
        hblock hnonzero hneutral hk0 hL] with n hn
    rw [show (∑ k, if k ∈ threeStepCompletionNeutralIndices data then
          0 else E n k) =
        threeStepCompletionStableMass data (y (2 * n)) by
      simpa [E, fiveNodeCompletionActualExternalMass] using
        sum_fiveNodeCompletionExternalMass_unselected_eq_stableMass
          hblock hnonzero data n]
    rw [show (∑ k, if k ∈ threeStepCompletionNeutralIndices data then
          E n k else 0) =
        threeStepCompletionNeutralMass data (y (2 * n)) by
      simpa [E, fiveNodeCompletionActualExternalMass] using
        sum_fiveNodeCompletionExternalMass_selected_eq_neutralMass data n]
    exact hn
  have hdec : ∀ᶠ n in atTop, q (n + 1) ≤ q n := by
    filter_upwards [hunforced, hsmooth, hneutralSlope, hallSlope, habsorb]
      with n hnUnforced hnSmooth hnNeutral hnAll hnAbsorb
    have hreturned : returned n (E n) ≤ q n := by
      let gap : (ι → ℝ) → ℝ := fun Z ↦ q n - returned n Z
      have hgap : 0 ≤ gap (E n) := by
        have hgap' : 0 ≤ (1 : ℝ) * gap (E n) := by
          apply finiteCoordinate_oriented_nonneg_of_contDiffAt_fderiv_bounds
            (f := gap) (E := E n) (threeStepCompletionNeutralIndices data)
            (orientation := 1) (k0 := k0) (L := L)
          · exact hE n
          · dsimp only [gap]
            simpa [q, returned, mu, w] using sub_nonneg.mpr hnUnforced
          · intro Z hZ
            exact contDiffAt_const.sub (by
              simpa [returned, mu, w, E,
                fiveNodeCompletionActualExternalMass] using hnSmooth Z hZ)
          · intro Z hZ k hk
            have hs := hnNeutral Z (by
              simpa [E] using hZ) k hk
            dsimp only [gap]
            rw [fderiv_const_sub]
            simp only [neg_apply]
            linarith
          · intro Z hZ k _hk
            have hs := hnAll Z (by simpa [E] using hZ) k
            dsimp only [gap]
            rw [fderiv_const_sub]
            simp only [neg_apply]
            linarith
          · exact hnAbsorb
        simpa using hgap'
      simpa [gap] using sub_nonneg.mp hgap
    rw [show q (n + 1) = returned n (E n) by
      simpa [q, returned, E, mu, w] using
        (fiveNodeCompletion_continuedTransverseQ_externalReturn_eq_next
          hlam hblock hnonzero data hcard alpha n).symm]
    exact hreturned
  have hq : Tendsto q atTop (nhds 0) := by
    simpa [q] using
      fiveNodeCompletionActualContinuedTransverseQ_tendsto_zero_of_clusterIcc
        hlam hblock hnonzero data hcard hfactor hpivotIcc hside
  simpa [q] using
    eventually_nonneg_of_tendsto_zero_of_eventually_succ_le q hq hdec

end

end ProofProject
