module

public import ProofProject.AnalyticCoordinateHadamard
public import ProofProject.SmoothLocalSquareCancellation

@[expose] public section


/-!
# Analytic Hadamard division with first-jet control

The coefficientwise analytic Hadamard quotient has the expected value on
the zero section: it is the derivative in the distinguished coordinate.
Consequently, simultaneous vanishing of the value and that derivative gives
analytic divisibility by the square of the coordinate.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A local analytic Hadamard quotient restricts on the zero section to the
corresponding directional derivative. -/
theorem eventually_hadamard_quotient_zero_eq_fderiv
    {f q : P × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hq : AnalyticAt ℝ q 0)
    (hdiv : ∀ᶠ x in nhds (0 : P × ℝ),
      f x - f (coordinateZeroProjection x) = x.2 * q x) :
    ∀ᶠ p in nhds (0 : P),
      q (p, 0) = fderiv ℝ f (p, 0) (0, 1) := by
  let model : P × ℝ → ℝ := fun x ↦ x.2 * q x
  let defect : P × ℝ → ℝ := fun x ↦
    f x - f (coordinateZeroProjection x)
  have heq : defect =ᶠ[nhds (0 : P × ℝ)] model := by
    filter_upwards [hdiv] with x hx
    exact hx
  have hderivEq : fderiv ℝ defect =ᶠ[nhds (0 : P × ℝ)]
      fderiv ℝ model := heq.fderiv
  have hfDiff : ∀ᶠ x in nhds (0 : P × ℝ),
      DifferentiableAt ℝ f x :=
    (hf.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt)
  have hqDiff : ∀ᶠ x in nhds (0 : P × ℝ),
      DifferentiableAt ℝ q x :=
    (hq.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt)
  let insert : P → P × ℝ := fun p ↦ (p, 0)
  have hinsertT : Tendsto insert (nhds (0 : P)) (nhds (0 : P × ℝ)) := by
    have h : ContinuousAt insert 0 := by
      dsimp only [insert]
      fun_prop
    have hzero : insert 0 = (0 : P × ℝ) := by
      ext <;> simp [insert]
    rw [← hzero]
    exact h.tendsto
  have hprojFD (x : P × ℝ) : HasFDerivAt coordinateZeroProjection
      coordinateZeroProjection x :=
    (coordinateZeroProjection (P := P)).hasFDerivAt
  filter_upwards [hinsertT.eventually hderivEq,
      hinsertT.eventually hfDiff, hinsertT.eventually hqDiff] with p hEq hfP hqP
  have hfProj : DifferentiableAt ℝ f (coordinateZeroProjection (insert p)) := by
    simpa only [insert, coordinateZeroProjection_apply] using hfP
  have hdefect : fderiv ℝ defect (insert p) (0, 1) =
      fderiv ℝ f (insert p) (0, 1) := by
    have hsub := hfP.hasFDerivAt.sub
      (hfProj.hasFDerivAt.comp (insert p) (hprojFD (insert p)))
    change HasFDerivAt defect _ (insert p) at hsub
    rw [hsub.fderiv]
    have hzero : (((0 : P), (0 : ℝ)) : P × ℝ) = 0 := by
      ext <;> simp
    change fderiv ℝ f (insert p) (0, 1) -
      fderiv ℝ f (coordinateZeroProjection (insert p)) (0, 0) = _
    rw [hzero, map_zero, sub_zero]
  have hmodel : fderiv ℝ model (insert p) (0, 1) = q (insert p) := by
    have hsnd : HasFDerivAt (fun x : P × ℝ ↦ x.2)
        (ContinuousLinearMap.snd ℝ P ℝ) (insert p) := hasFDerivAt_snd
    have hmul := hsnd.mul hqP.hasFDerivAt
    change HasFDerivAt model _ (insert p) at hmul
    rw [hmul.fderiv]
    simp [insert]
  have hpoint := congrArg (fun L : (P × ℝ →L[ℝ] ℝ) ↦ L (0, 1)) hEq
  rw [hdefect, hmodel] at hpoint
  exact hpoint.symm

/-- Analytic square division in one distinguished coordinate. -/
theorem exists_analyticAt_sq_factor_last
    {f : P × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hface : ∀ᶠ p in nhds (0 : P), f (p, 0) = 0)
    (hlinear : ∀ᶠ p in nhds (0 : P),
      fderiv ℝ f (p, 0) (0, 1) = 0) :
    ∃ q : P × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds (0 : P × ℝ), f x = x.2 ^ 2 * q x := by
  obtain ⟨q₁, hq₁, hdiv₁⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero hf hface
  have hq₁face : ∀ᶠ p in nhds (0 : P), q₁ (p, 0) = 0 := by
    have hvalue := eventually_hadamard_quotient_zero_eq_fderiv hf hq₁ (by
      filter_upwards [hdiv₁, (show ∀ᶠ x : P × ℝ in nhds 0,
          f (coordinateZeroProjection x) = 0 by
        have hfst : Tendsto (fun x : P × ℝ ↦ x.1) (nhds 0) (nhds 0) := by
          have h : ContinuousAt (fun x : P × ℝ ↦ x.1) 0 := by
            fun_prop
          convert h.tendsto using 1 <;> simp
        simpa only [coordinateZeroProjection_apply] using hfst.eventually hface)]
        with x hx hz
      rw [hz, sub_zero]
      exact hx)
    filter_upwards [hvalue, hlinear] with p hp hz
    rw [hp, hz]
  obtain ⟨q₂, hq₂, hdiv₂⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero hq₁ hq₁face
  refine ⟨q₂, hq₂, ?_⟩
  filter_upwards [hdiv₁, hdiv₂] with x hx₁ hx₂
  rw [hx₁, hx₂]
  ring

end

end ProofProject
