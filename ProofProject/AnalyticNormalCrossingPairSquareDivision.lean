module

public import ProofProject.AnalyticCrossingSquareDivision

@[expose] public section


/-!
# Analytic pair-square division at a normal crossing

The primary coordinate is the last scalar coordinate, while the opposite
normal is the product of the preceding two scalar coordinates.  Branchwise
zero first jets give an analytic ordinary-square decomposition in those two
normal generators.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Analytic normal-crossing pair-square division from the six restrictions
of the first jet to the two crossing branches. -/
theorem
    exists_analyticAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets
    {f : ((P × ℝ) × ℝ) × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hvalueLast : ∀ᶠ pu : P × ℝ in nhds 0,
      f ((pu, 0), 0) = 0)
    (hlinearLast : ∀ᶠ pu : P × ℝ in nhds 0,
      fderiv ℝ (fun q : (P × ℝ) × ℝ ↦ f (q, 0))
        (pu, 0) (0, 1) = 0)
    (hvalueMiddle : ∀ᶠ pv : P × ℝ in nhds 0,
      f (((pv.1, 0), pv.2), 0) = 0)
    (hlinearMiddle : ∀ᶠ pv : P × ℝ in nhds 0,
      fderiv ℝ (fun q : (P × ℝ) × ℝ ↦ f (q, 0))
        ((pv.1, 0), pv.2) (((0 : P), 1), 0) = 0)
    (hprimaryLast : ∀ᶠ pu : P × ℝ in nhds 0,
      fderiv ℝ f ((pu, 0), 0) (0, 1) = 0)
    (hprimaryMiddle : ∀ᶠ pv : P × ℝ in nhds 0,
      fderiv ℝ f (((pv.1, 0), pv.2), 0) (0, 1) = 0) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧
      AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
        f x = x.2 ^ 2 * quad x +
          x.2 * (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let Face := (P × ℝ) × ℝ
  let face : Face → ℝ := fun q ↦ f (q, 0)
  have hinsertFace : AnalyticAt ℝ (fun q : Face ↦ (q, (0 : ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hface : AnalyticAt ℝ face 0 := by
    exact AnalyticAt.comp (f := fun q : Face ↦ (q, (0 : ℝ)))
      (g := f) hf hinsertFace
  obtain ⟨faceSquare, hfaceSquare, hfaceFactor⟩ :=
    exists_analyticAt_crossing_sq_factor_of_axis_jets
      (P := P) hface hvalueLast hlinearLast hvalueMiddle hlinearMiddle

  let primaryDirection : Face × ℝ := (0, 1)
  let evalPrimary : (Face × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ primaryDirection
  let primary : Face → ℝ := fun q ↦
    fderiv ℝ f (q, 0) primaryDirection
  have hprimary : AnalyticAt ℝ primary 0 := by
    have hdf : AnalyticAt ℝ (fderiv ℝ f) 0 := hf.fderiv
    have hcomp : AnalyticAt ℝ
        (fun q : Face ↦ fderiv ℝ f (q, 0)) 0 :=
      AnalyticAt.comp (f := fun q : Face ↦ (q, (0 : ℝ)))
        (g := fderiv ℝ f) hdf hinsertFace
    exact (evalPrimary.analyticAt _).comp hcomp
  have hprimaryLast' : ∀ᶠ pu : P × ℝ in nhds 0,
      primary (pu, 0) = 0 := by
    simpa only [primary, primaryDirection] using hprimaryLast
  have hprimaryMiddle' : ∀ᶠ pv : P × ℝ in nhds 0,
      primary ((pv.1, 0), pv.2) = 0 := by
    simpa only [primary, primaryDirection] using hprimaryMiddle
  obtain ⟨faceCross, hfaceCross, hprimaryFactor⟩ :=
    exists_analyticAt_crossing_factor_of_axis_values
      (P := P) hprimary hprimaryLast' hprimaryMiddle'

  obtain ⟨firstQuotient, hfirstQuotient, hfirstDivision⟩ :=
    exists_analyticAt_coordinate_hadamard_quotient hf
  have hfirstFace :=
    eventually_hadamard_quotient_zero_eq_fderiv
      hf hfirstQuotient hfirstDivision
  let liftedCross : Face × ℝ → ℝ := fun x ↦ faceCross x.1
  let remainder : Face × ℝ → ℝ := fun x ↦
    firstQuotient x - (x.1.1.2 * x.1.2) * liftedCross x
  have hliftedCross : AnalyticAt ℝ liftedCross 0 := by
    exact AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
      (g := faceCross) hfaceCross analyticAt_fst
  have hremainder : AnalyticAt ℝ remainder 0 := by
    have hmiddle : AnalyticAt ℝ
        (fun x : Face × ℝ ↦ x.1.1.2) 0 := by
      have hinner : AnalyticAt ℝ
          (fun x : Face × ℝ ↦ x.1.1) 0 :=
        AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
          (g := fun q : Face ↦ q.1) analyticAt_fst analyticAt_fst
      exact AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1.1)
        (g := fun p : P × ℝ ↦ p.2) analyticAt_snd hinner
    have hlast : AnalyticAt ℝ
        (fun x : Face × ℝ ↦ x.1.2) 0 :=
      AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
        (g := fun q : Face ↦ q.2) analyticAt_snd analyticAt_fst
    exact hfirstQuotient.sub ((hmiddle.mul hlast).mul hliftedCross)
  have hremainderFace : ∀ᶠ q : Face in nhds 0,
      remainder (q, 0) = 0 := by
    filter_upwards [hfirstFace, hprimaryFactor] with q hq hfactor
    change firstQuotient (q, 0) -
      (q.1.2 * q.2) * faceCross q = 0
    rw [hq]
    change primary q - (q.1.2 * q.2) * faceCross q = 0
    rw [hfactor]
    ring
  obtain ⟨quad, hquad, hquadFactor⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hremainder hremainderFace
  let cross : Face × ℝ → ℝ := liftedCross
  let opposite : Face × ℝ → ℝ := fun x ↦ faceSquare x.1
  have hcross : AnalyticAt ℝ cross 0 := hliftedCross
  have hopposite : AnalyticAt ℝ opposite 0 := by
    exact AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
      (g := faceSquare) hfaceSquare analyticAt_fst
  have hfstT : Tendsto (fun x : Face × ℝ ↦ x.1)
      (nhds (0 : Face × ℝ)) (nhds (0 : Face)) :=
    continuousAt_fst.tendsto
  refine ⟨quad, cross, opposite, hquad, hcross, hopposite, ?_⟩
  filter_upwards [hfirstDivision, hquadFactor,
      hfstT.eventually hfaceFactor] with x hfirst hquadEq hfaceEq
  have hfaceProjection : coordinateZeroProjection x = (x.1, 0) := rfl
  rw [hfaceProjection] at hfirst
  change f (x.1, 0) =
    (x.1.1.2 * x.1.2) ^ 2 * opposite x at hfaceEq
  rw [hfaceEq] at hfirst
  change remainder x = x.2 * quad x at hquadEq
  have hquotient : firstQuotient x =
      (x.1.1.2 * x.1.2) * cross x + x.2 * quad x := by
    change firstQuotient x -
      (x.1.1.2 * x.1.2) * cross x = x.2 * quad x at hquadEq
    linarith
  change f x = x.2 ^ 2 * quad x +
    x.2 * (x.1.1.2 * x.1.2) * cross x +
    (x.1.1.2 * x.1.2) ^ 2 * opposite x
  rw [hquotient] at hfirst
  linarith [hfirst]

end

end ProofProject
