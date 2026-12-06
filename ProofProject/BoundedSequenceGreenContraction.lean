module

public import ProofProject.WeightedSequenceContraction

@[expose] public section


/-!
# Green-operator contractions on bounded sequence balls

This module is the nonlinear functional-analytic core of the simplified
constant-Jacobian shadow argument.  A pointwise forcing is only assumed to be
bounded and Lipschitz on the state ball actually used.  It is extended by zero
outside that ball, passed through a bounded linear Green operator, and Banach's
theorem is applied on the ball.  No global estimate on the nonlinear forcing
is required.
-/

namespace ProofProject

noncomputable section

open Set
open scoped BoundedContinuousFunction

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "BSeq" => BoundedContinuousFunction ℕ

/-- Pointwise superposition on a bounded-sequence ball, extended by zero off
the ball.  The extension is only a totalization device: all retained estimates
and all fixed points lie in the specified ball. -/
def boundedSequenceSuperpositionOnBall
    (radius bound : ℝ) (f : ℕ → E → F)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    (x : BSeq E) : BSeq F :=
  if hx : ‖x‖ ≤ radius then
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ f n (x n)) bound
      (fun n ↦ hbound n (x n) ((x.norm_coe_le_norm n).trans hx))
  else 0

@[simp]
theorem boundedSequenceSuperpositionOnBall_apply_of_norm_le
    (radius bound : ℝ) (f : ℕ → E → F)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    {x : BSeq E} (hx : ‖x‖ ≤ radius) (n : ℕ) :
    boundedSequenceSuperpositionOnBall radius bound f hbound x n =
      f n (x n) := by
  simp [boundedSequenceSuperpositionOnBall, hx]

/-- Uniform pointwise boundedness becomes the corresponding sup-norm bound
on every sequence in the state ball. -/
theorem norm_boundedSequenceSuperpositionOnBall_le
    (radius bound : ℝ) (hbound_nonneg : 0 ≤ bound)
    (f : ℕ → E → F)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    {x : BSeq E} (hx : ‖x‖ ≤ radius) :
    ‖boundedSequenceSuperpositionOnBall radius bound f hbound x‖ ≤ bound := by
  apply (BoundedContinuousFunction.norm_le hbound_nonneg).2
  intro n
  rw [boundedSequenceSuperpositionOnBall_apply_of_norm_le
    radius bound f hbound hx n]
  exact hbound n (x n) ((x.norm_coe_le_norm n).trans hx)

/-- A uniform pointwise Lipschitz estimate on the state ball lifts to the
sup-norm sequence space. -/
theorem dist_boundedSequenceSuperpositionOnBall_le
    (radius bound : ℝ) (f : ℕ → E → F)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    (L : NNReal)
    (hL : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (f n x) (f n y) ≤ L * dist x y)
    {x y : BSeq E} (hx : ‖x‖ ≤ radius) (hy : ‖y‖ ≤ radius) :
    dist (boundedSequenceSuperpositionOnBall radius bound f hbound x)
        (boundedSequenceSuperpositionOnBall radius bound f hbound y) ≤
      L * dist x y := by
  apply (BoundedContinuousFunction.dist_le
    (mul_nonneg L.2 (dist_nonneg : 0 ≤ dist x y))).2
  intro n
  rw [boundedSequenceSuperpositionOnBall_apply_of_norm_le
      radius bound f hbound hx n,
    boundedSequenceSuperpositionOnBall_apply_of_norm_le
      radius bound f hbound hy n]
  exact (hL n (x n) (y n)
      ((x.norm_coe_le_norm n).trans hx)
      ((y.norm_coe_le_norm n).trans hy)).trans <| by
    exact mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.dist_coe_le_dist (f := x) (g := y) n) L.2

/-- The Green Picard map: form the scaled pointwise forcing and solve its
constant linear recurrence with the supplied Green operator. -/
def boundedSequenceGreenPicardMap
    (green : BSeq F →L[ℝ] BSeq E)
    (radius bound : ℝ) (f : ℕ → E → F)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound) :
    BSeq E → BSeq E :=
  fun x ↦ green (boundedSequenceSuperpositionOnBall radius bound f hbound x)

/-- A bounded Green operator and a locally Lipschitz pointwise forcing give a
fixed point in the chosen sequence ball whenever the two sharp scalar
smallness inequalities hold. -/
theorem exists_boundedSequenceGreenPicard_fixedPoint
    [CompleteSpace E]
    (green : BSeq F →L[ℝ] BSeq E)
    (radius bound : ℝ) (hradius : 0 ≤ radius) (hbound_nonneg : 0 ≤ bound)
    (f : ℕ → E → F)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    (L : NNReal)
    (hL : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (f n x) (f n y) ≤ L * dist x y)
    (hself : ‖green‖ * bound ≤ radius)
    (hcontract : ‖green‖₊ * L < 1) :
    ∃ x : BSeq E,
      x ∈ Metric.closedBall 0 radius ∧
        boundedSequenceGreenPicardMap green radius bound f hbound x = x := by
  let Phi := boundedSequenceGreenPicardMap green radius bound f hbound
  have hmap : MapsTo Phi (Metric.closedBall 0 radius)
      (Metric.closedBall 0 radius) := by
    intro x hx
    have hxnorm : ‖x‖ ≤ radius := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hsource := norm_boundedSequenceSuperpositionOnBall_le
      radius bound hbound_nonneg f hbound hxnorm
    have hgreen :
        ‖green (boundedSequenceSuperpositionOnBall radius bound f hbound x)‖ ≤
          ‖green‖ *
            ‖boundedSequenceSuperpositionOnBall radius bound f hbound x‖ :=
      green.le_opNorm _
    have hnorm : ‖Phi x‖ ≤ radius := by
      calc
        ‖Phi x‖ ≤ ‖green‖ *
            ‖boundedSequenceSuperpositionOnBall radius bound f hbound x‖ := hgreen
        _ ≤ ‖green‖ * bound := by gcongr
        _ ≤ radius := hself
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  have hrestricted : ContractingWith (‖green‖₊ * L)
      (hmap.restrict Phi (Metric.closedBall 0 radius)
        (Metric.closedBall 0 radius)) := by
    refine ⟨hcontract, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxnorm : ‖(x : BSeq E)‖ ≤ radius := by
      exact mem_closedBall_zero_iff.mp x.2
    have hynorm : ‖(y : BSeq E)‖ ≤ radius := by
      exact mem_closedBall_zero_iff.mp y.2
    have hsource := dist_boundedSequenceSuperpositionOnBall_le
      radius bound f hbound L hL hxnorm hynorm
    change dist (Phi (x : BSeq E)) (Phi (y : BSeq E)) ≤
      (‖green‖₊ * L : NNReal) * dist x y
    calc
      dist (Phi x) (Phi y) ≤ ‖green‖ *
          dist (boundedSequenceSuperpositionOnBall radius bound f hbound x)
            (boundedSequenceSuperpositionOnBall radius bound f hbound y) :=
        green.dist_le_opNorm _ _
      _ ≤ ‖green‖ * (L * dist (x : BSeq E) (y : BSeq E)) := by
        exact mul_le_mul_of_nonneg_left hsource (norm_nonneg green)
      _ = (‖green‖₊ * L : NNReal) * dist x y := by
        simp only [coe_nnnorm, NNReal.coe_mul, Subtype.dist_eq]
        ring
  exact exists_fixedPoint_mem_closedBall_of_contracting
    hradius hmap hrestricted

/-- Abstract shadow interface. If the Green identity says that
unscaling one Picard iterate solves a prescribed nonautonomous recurrence,
then the fixed point supplies an exact solution of that recurrence which
tends to zero. All analytic estimates remain isolated in `hbound`, `hL`,
and the two scalar smallness inequalities. -/
theorem exists_tendsto_zero_orbit_of_boundedSequenceGreenPicard
    [CompleteSpace E]
    (green : BSeq F →L[ℝ] BSeq E)
    (radius bound : ℝ) (hradius : 0 ≤ radius) (hbound_nonneg : 0 ≤ bound)
    (f : ℕ → E → F)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    (L : NNReal)
    (hL : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (f n x) (f n y) ≤ L * dist x y)
    (hself : ‖green‖ * bound ≤ radius)
    (hcontract : ‖green‖₊ * L < 1)
    (weight : ℕ → ℝ) (hweight : Filter.Tendsto weight Filter.atTop Filter.atTop)
    (step : ℕ → E → E)
    (hgreenRecurrence : ∀ (x : BSeq E), ‖x‖ ≤ radius → ∀ n,
      (weight (n + 1))⁻¹ •
          green (boundedSequenceSuperpositionOnBall
            radius bound f hbound x) (n + 1) =
        step n ((weight n)⁻¹ • x n)) :
    ∃ error : ℕ → E,
      Filter.Tendsto error Filter.atTop (nhds 0) ∧
        ∀ n, error (n + 1) = step n (error n) := by
  obtain ⟨x, hx, hfix⟩ := exists_boundedSequenceGreenPicard_fixedPoint
    green radius bound hradius hbound_nonneg f hbound L hL hself hcontract
  have hxnorm : ‖x‖ ≤ radius := mem_closedBall_zero_iff.mp hx
  let error : ℕ → E := fun n ↦ (weight n)⁻¹ • x n
  refine ⟨error, boundedSequence_inv_smul_tendsto_zero x hweight, ?_⟩
  intro n
  have hrec := hgreenRecurrence x hxnorm n
  have hfixed : green (boundedSequenceSuperpositionOnBall
      radius bound f hbound x) = x := by
    simpa only [boundedSequenceGreenPicardMap] using hfix
  rw [hfixed] at hrec
  exact hrec

end

end ProofProject
