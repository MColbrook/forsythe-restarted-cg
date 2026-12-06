module

public import ProofProject.FourNodePseudoOrbit
public import ProofProject.ThreeStepWeightMap

@[expose] public section


/-!
# Pseudo-orbits obtained by retracting restart-three weights to a face

This module isolates the metric estimate needed to pass from an exact
restart-three squared-weight orbit to its normalized face retraction.  No
particular regular compact set is built here: the caller supplies just the
Lipschitz estimate for the return map along the pairs consisting of an
actual weight and its retraction.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 800000

/-- Pointwise defect estimate for the face retraction of an exact
restart-three return orbit.  The two terms on the right are respectively
the retraction error at the next time and the current retraction error
transported by the return map. -/
theorem threeStep_retracted_pseudoorbit_pointwise
    {lam : ι → ℝ} {S : Finset ι} {w : ℕ → ι → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hprob : ∀ n, w n ∈ stdSimplex ℝ ι)
    (hreturn : ∀ n, w (n + 1) = threeStepWeightReturn lam (w n))
    (hhalf : ∀ n, weightOutsideMass S (w n) ≤ 1 / 2)
    (hLip : ∀ n,
      dist (threeStepWeightReturn lam (w n))
          (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
        L * dist (w n) (faceRetraction S (w n))) :
    ∀ n,
      dist (faceRetraction S (w (n + 1)))
          (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
        2 * weightOutsideMass S (w (n + 1)) +
          2 * L * weightOutsideMass S (w n) := by
  intro n
  have hret (k : ℕ) :
      dist (faceRetraction S (w k)) (w k) ≤
        2 * weightOutsideMass S (w k) := by
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob k).1 (hprob k).2 (by
        simpa [weightOutsideMass] using hhalf k)
  have hmap :
      dist (threeStepWeightReturn lam (w n))
          (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
        L * (2 * weightOutsideMass S (w n)) := by
    exact (hLip n).trans
      (mul_le_mul_of_nonneg_left (by
        simpa only [dist_comm] using hret n) hL)
  have hmapActual :
      dist (w (n + 1))
          (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
        L * (2 * weightOutsideMass S (w n)) := by
    rw [hreturn n]
    exact hmap
  calc
    dist (faceRetraction S (w (n + 1)))
        (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
      dist (faceRetraction S (w (n + 1))) (w (n + 1)) +
        dist (w (n + 1))
          (threeStepWeightReturn lam (faceRetraction S (w n))) :=
      dist_triangle _ _ _
    _ ≤ 2 * weightOutsideMass S (w (n + 1)) +
        L * (2 * weightOutsideMass S (w n)) :=
      add_le_add (hret (n + 1)) hmapActual
    _ = 2 * weightOutsideMass S (w (n + 1)) +
        2 * L * weightOutsideMass S (w n) := by ring

/-- If the mass outside the chosen face has one geometric envelope, then
the normalized face retractions form a geometric pseudo-orbit of the
restart-three return map.  The Lipschitz hypothesis is local
to the actual/retracted pairs, so a caller may obtain it either pointwise or
from any convenient compact regular set. -/
theorem threeStep_retracted_pseudoorbit_geometric
    {lam : ι → ℝ} {S : Finset ι} {w : ℕ → ι → ℝ}
    {C theta L : ℝ}
    (hC : 0 ≤ C) (htheta : 0 ≤ theta) (hL : 0 ≤ L)
    (hprob : ∀ n, w n ∈ stdSimplex ℝ ι)
    (hreturn : ∀ n, w (n + 1) = threeStepWeightReturn lam (w n))
    (hout : ∀ n, weightOutsideMass S (w n) ≤ C * theta ^ n)
    (hhalf : ∀ n, weightOutsideMass S (w n) ≤ 1 / 2)
    (hLip : ∀ n,
      dist (threeStepWeightReturn lam (w n))
          (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
        L * dist (w n) (faceRetraction S (w n))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      dist (faceRetraction S (w (n + 1)))
          (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
        D * theta ^ n := by
  let D := 2 * C * (theta + L)
  refine ⟨D, mul_nonneg (mul_nonneg (by norm_num) hC)
      (add_nonneg htheta hL), ?_⟩
  intro n
  have hpseudo := threeStep_retracted_pseudoorbit_pointwise
    hL hprob hreturn hhalf hLip n
  calc
    dist (faceRetraction S (w (n + 1)))
        (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
      2 * weightOutsideMass S (w (n + 1)) +
        2 * L * weightOutsideMass S (w n) := hpseudo
    _ ≤ 2 * (C * theta ^ (n + 1)) +
        2 * L * (C * theta ^ n) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hout (n + 1)) (by norm_num))
        (mul_le_mul_of_nonneg_left (hout n)
          (mul_nonneg (by norm_num) hL))
    _ = D * theta ^ n := by
      rw [pow_succ]
      simp only [D]
      ring

/-- A summable exterior mass gives a summable pseudo-orbit defect.  This is
the form used when the exterior decay is obtained directly from the global
variance budget rather than upgraded to a geometric envelope. -/
theorem threeStep_retracted_pseudoorbit_summable
    {lam : ι → ℝ} {S : Finset ι} {w : ℕ → ι → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hprob : ∀ n, w n ∈ stdSimplex ℝ ι)
    (hreturn : ∀ n, w (n + 1) = threeStepWeightReturn lam (w n))
    (hout : Summable (fun n ↦ weightOutsideMass S (w n)))
    (hhalf : ∀ n, weightOutsideMass S (w n) ≤ 1 / 2)
    (hLip : ∀ n,
      dist (threeStepWeightReturn lam (w n))
          (threeStepWeightReturn lam (faceRetraction S (w n))) ≤
        L * dist (w n) (faceRetraction S (w n))) :
    Summable (fun n ↦
      dist (faceRetraction S (w (n + 1)))
        (threeStepWeightReturn lam (faceRetraction S (w n)))) := by
  have houtTail :
      Summable (fun n ↦ weightOutsideMass S (w (n + 1))) :=
    (summable_nat_add_iff 1).2 hout
  have hbound : Summable (fun n ↦
      2 * weightOutsideMass S (w (n + 1)) +
        2 * L * weightOutsideMass S (w n)) :=
    (Summable.mul_left 2 houtTail).add
      (Summable.mul_left (2 * L) hout)
  exact hbound.of_nonneg_of_le
    (fun _ ↦ dist_nonneg)
    (threeStep_retracted_pseudoorbit_pointwise
      hL hprob hreturn hhalf hLip)

/-- Convergence of normalized face weights transfers to the original
probability weights when the discarded mass tends to zero. -/
theorem tendsto_of_faceRetraction_tendsto_of_outsideMass_tendsto_zero
    {S : Finset ι} {w : ℕ → ι → ℝ} {v : ι → ℝ}
    (hprob : ∀ n, w n ∈ stdSimplex ℝ ι)
    (hhalf : ∀ n, weightOutsideMass S (w n) ≤ 1 / 2)
    (hout : Tendsto (fun n ↦ weightOutsideMass S (w n)) atTop (nhds 0))
    (hret : Tendsto (fun n ↦ faceRetraction S (w n)) atTop (nhds v)) :
    Tendsto w atTop (nhds v) := by
  have hscaled : Tendsto
      (fun n ↦ 2 * weightOutsideMass S (w n)) atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (nhds 2)).mul
        hout
  have hdist : Tendsto
      (fun n ↦ dist (faceRetraction S (w n)) (w n)) atTop (nhds 0) := by
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hscaled
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by
        simpa [weightOutsideMass] using hhalf n)
  exact hret.congr_dist hdist

end

end ProofProject
