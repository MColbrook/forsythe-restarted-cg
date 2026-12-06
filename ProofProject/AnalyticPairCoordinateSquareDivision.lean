module

public import ProofProject.AnalyticHadamardJetDivision

@[expose] public section


/-!
# Analytic ordinary-square division in two coordinate normals

For coordinates `((p,s),z)`, an analytic scalar germ whose value and full
first jet vanish along the corner `s = z = 0` belongs to `(s,z)^2` in the
real-analytic local ring.  This is the analytic counterpart of
`PairCoordinateSquareDivision`.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Exact analytic two-normal quadratic decomposition in the last two real
coordinates. -/
theorem exists_analyticAt_pair_sq_decomposition_last_two
    {f : (P × ℝ) × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hcorner : ∀ᶠ p in nhds (0 : P), f ((p, 0), 0) = 0)
    (hlinearS : ∀ᶠ p in nhds (0 : P),
      fderiv ℝ (fun ps : P × ℝ ↦ f (ps, 0)) (p, 0) (0, 1) = 0)
    (hlinearZ : ∀ᶠ p in nhds (0 : P),
      fderiv ℝ f ((p, 0), 0) (0, 1) = 0) :
    ∃ quad cross opposite : (P × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧
      AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : (P × ℝ) × ℝ),
        f x = x.2 ^ 2 * quad x +
          x.2 * x.1.2 * cross x + x.1.2 ^ 2 * opposite x := by
  let face : P × ℝ → ℝ := fun ps ↦ f (ps, 0)
  have hinsert : AnalyticAt ℝ (fun ps : P × ℝ ↦ (ps, (0 : ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hface : AnalyticAt ℝ face 0 := by
    exact AnalyticAt.comp
      (f := fun ps : P × ℝ ↦ (ps, (0 : ℝ))) (g := f) hf hinsert
  obtain ⟨opposite₀, hopposite₀, hfaceSquare⟩ :=
    exists_analyticAt_sq_factor_last hface hcorner hlinearS

  obtain ⟨firstQuotient, hfirstQuotient, hfirstDivision⟩ :=
    exists_analyticAt_coordinate_hadamard_quotient hf
  have hfirstFace :=
    eventually_hadamard_quotient_zero_eq_fderiv
      hf hfirstQuotient hfirstDivision
  have hcornerT : Tendsto (fun p : P ↦ (p, (0 : ℝ)))
      (nhds 0) (nhds (0 : P × ℝ)) := by
    have hc : ContinuousAt (fun p : P ↦ (p, (0 : ℝ))) 0 := by
      fun_prop
    have hzero : (((0 : P), (0 : ℝ)) : P × ℝ) = 0 := by
      ext <;> simp
    rw [← hzero]
    exact hc.tendsto
  have hfirstFaceCorner := hcornerT.eventually hfirstFace
  have hfirstCorner : ∀ᶠ p in nhds (0 : P),
      firstQuotient ((p, 0), 0) = 0 := by
    filter_upwards [hfirstFaceCorner, hlinearZ] with p hp hz
    rw [hp, hz]

  let firstFace : P × ℝ → ℝ := fun ps ↦ firstQuotient (ps, 0)
  have hfirstFaceA : AnalyticAt ℝ firstFace 0 := by
    exact AnalyticAt.comp
      (f := fun ps : P × ℝ ↦ (ps, (0 : ℝ)))
      (g := firstQuotient) hfirstQuotient hinsert
  obtain ⟨cross₀, hcross₀, hcrossFactor⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hfirstFaceA hfirstCorner

  let liftedCross : (P × ℝ) × ℝ → ℝ := fun x ↦ cross₀ x.1
  have hliftedCross : AnalyticAt ℝ liftedCross 0 := by
    exact AnalyticAt.comp
      (f := fun x : (P × ℝ) × ℝ ↦ x.1) (g := cross₀)
      hcross₀ analyticAt_fst
  let remainder : (P × ℝ) × ℝ → ℝ := fun x ↦
    firstQuotient x - x.1.2 * liftedCross x
  have hmiddle : AnalyticAt ℝ
      (fun x : (P × ℝ) × ℝ ↦ x.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  have hremainder : AnalyticAt ℝ remainder 0 :=
    hfirstQuotient.sub (hmiddle.mul hliftedCross)
  have hremainderFace : ∀ᶠ ps in nhds (0 : P × ℝ),
      remainder (ps, 0) = 0 := by
    filter_upwards [hcrossFactor] with ps hps
    change firstQuotient (ps, 0) - ps.2 * cross₀ ps = 0
    dsimp only [firstFace] at hps
    rw [hps]
    ring
  obtain ⟨quad, hquad, hquadFactor⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hremainder hremainderFace

  let cross : (P × ℝ) × ℝ → ℝ := liftedCross
  let opposite : (P × ℝ) × ℝ → ℝ := fun x ↦ opposite₀ x.1
  have hcross : AnalyticAt ℝ cross 0 := hliftedCross
  have hopposite : AnalyticAt ℝ opposite 0 := by
    exact AnalyticAt.comp
      (f := fun x : (P × ℝ) × ℝ ↦ x.1) (g := opposite₀)
      hopposite₀ analyticAt_fst
  have hfstT : Tendsto (fun x : (P × ℝ) × ℝ ↦ x.1)
      (nhds 0) (nhds 0) := continuousAt_fst.tendsto
  refine ⟨quad, cross, opposite, hquad, hcross, hopposite, ?_⟩
  filter_upwards [hfirstDivision, hquadFactor,
      hfstT.eventually hfaceSquare] with x hdiv hquadEq hfaceEq
  have hfaceProjection : coordinateZeroProjection x = (x.1, 0) := rfl
  rw [hfaceProjection] at hdiv
  change f (x.1, 0) = x.1.2 ^ 2 * opposite x at hfaceEq
  change remainder x = x.2 * quad x at hquadEq
  have hquotient : firstQuotient x =
      x.1.2 * cross x + x.2 * quad x := by
    change firstQuotient x - x.1.2 * cross x = x.2 * quad x at hquadEq
    linarith
  rw [hfaceEq, hquotient] at hdiv
  change f x = x.2 ^ 2 * quad x +
    x.2 * x.1.2 * cross x + x.1.2 ^ 2 * opposite x
  linarith

end

end ProofProject
