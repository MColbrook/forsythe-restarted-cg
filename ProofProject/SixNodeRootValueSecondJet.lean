module

public import ProofProject.SixNodeRootValueBarrier
public import ProofProject.SixNodeActualCurvatureResponseBridge

@[expose] public section


namespace ProofProject

noncomputable section

theorem iteratedDeriv_continuousLinearMap_comp_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun s ↦ L (f s)) x =
      L (iteratedDeriv 2 f x) := by
  change iteratedDeriv 2 (L ∘ f) x = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf (by norm_num),
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

theorem half_iteratedFDeriv_two_affine_comp
    {E Z W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E → W) (a : E) (L : Z →L[ℝ] E)
    (p : Z →L[ℝ] ℝ) (e : W →L[ℝ] ℝ)
    (hF : ContDiffAt ℝ 2 F a) (v : Z) :
    (2 : ℝ)⁻¹ •
        iteratedFDeriv ℝ 2
          (fun z ↦ p z + e (F (a + L z))) 0 (fun _ ↦ v) =
      (2 : ℝ)⁻¹ •
        e (fderiv ℝ (fderiv ℝ F) a (L v) (L v)) := by
  let g : Z → ℝ := fun z ↦ p z + e (F (a + L z))
  have haff : ContDiffAt ℝ 2 (fun z : Z ↦ a + L z) 0 := by
    fun_prop
  have hcomp : ContDiffAt ℝ 2 (fun z : Z ↦ F (a + L z)) 0 := by
    have hF' : ContDiffAt ℝ 2 F (a + L (0 : Z)) := by
      simpa using hF
    exact hF'.comp 0 haff
  have hg : ContDiffAt ℝ 2 g 0 := by
    dsimp [g]
    exact p.contDiff.contDiffAt.add
      (e.contDiff.contDiffAt.comp 0 hcomp)
  have hghess :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hg (v := v)
  have hFhess :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hF (v := L v)
  rw [iteratedFDeriv_two_apply]
  rw [hghess]
  have hline :
      (fun s : ℝ ↦ g (sixNodeCoordinateLine 0 v s)) =
        (fun s : ℝ ↦ s * p v) +
          (fun s : ℝ ↦ e (F (sixNodeCoordinateLine a (L v) s))) := by
    funext s
    simp [g, sixNodeCoordinateLine]
  rw [hline]
  have hlin : ContDiffAt ℝ 2 (fun s : ℝ ↦ s * p v) 0 := by
    fun_prop
  have hFline : ContDiffAt ℝ 2
      (fun s : ℝ ↦ F (sixNodeCoordinateLine a (L v) s)) 0 := by
    have hF' : ContDiffAt ℝ 2 F
        (sixNodeCoordinateLine a (L v) 0) := by
      simpa [sixNodeCoordinateLine] using hF
    exact hF'.comp 0 (contDiffAt_sixNodeCoordinateLine_two a (L v))
  have heline : ContDiffAt ℝ 2
      (fun s : ℝ ↦ e (F (sixNodeCoordinateLine a (L v) s))) 0 := by
    exact e.contDiff.contDiffAt.comp 0 hFline
  rw [iteratedDeriv_add hlin heline]
  have hlinzero : iteratedDeriv 2 (fun s : ℝ ↦ s * p v) 0 = 0 := by
    rw [show (fun s : ℝ ↦ s * p v) = fun s : ℝ ↦ s • p v by
      funext s
      simp [smul_eq_mul]]
    calc
      iteratedDeriv 2 (fun s : ℝ ↦ s • p v) 0 =
          iteratedDeriv 2 (fun s : ℝ ↦ s) 0 • p v :=
        iteratedDeriv_smul_const (n := 2) (x := (0 : ℝ))
          contDiffAt_id (p v)
      _ = 0 := by
        change iteratedDeriv 2 id 0 • p v = 0
        rw [iteratedDeriv_id]
        simp
  rw [hlinzero, zero_add]
  rw [iteratedDeriv_continuousLinearMap_comp_two e hFline]
  rw [← hFhess]

theorem sixNodeActualLowerRootNormalReturn_halfSecond_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (v : Fin 2 → ℝ) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 (fun _ ↦ v) =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma v)
          (sixNodeAffineFromRootValues rho sigma v)).eval rho := by
  have hF : ContDiffAt ℝ 2
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) :=
    (contDiffAt_sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime).of_le (by norm_num)
  have h := half_iteratedFDeriv_two_affine_comp
    (sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime)
    (sixNodeExplicitFactorCoordinates lam w)
    (sixNodeRootValueCoordinateDirection rho sigma)
    (sixNodeRootValueProjection 0)
    (sixNodeAffineCoefficientEval rho)
    hF v
  rw [show (fun z : Fin 2 → ℝ ↦
      sixNodeRootValueProjection 0 z +
        sixNodeAffineCoefficientEval rho
          (sixNodeActualFactorNormalIncrement
            hlam hw hsum hfixed hcoprime
              (sixNodeExplicitFactorCoordinates lam w +
                sixNodeRootValueCoordinateDirection rho sigma z))) =
      sixNodeActualLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma by
    funext z
    rfl] at h
  rw [h]
  rw [sixNodeRootValueCoordinateDirection_apply]
  rw [sixNodeActualRootCurvatureB_eval]
  simp only [sixNodeAffineCoefficientEval_apply, smul_eq_mul]

theorem sixNodeActualUpperRootNormalReturn_halfSecond_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (v : Fin 2 → ℝ) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 (fun _ ↦ v) =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma v)
          (sixNodeAffineFromRootValues rho sigma v)).eval sigma := by
  have hF : ContDiffAt ℝ 2
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) :=
    (contDiffAt_sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime).of_le (by norm_num)
  have h := half_iteratedFDeriv_two_affine_comp
    (sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime)
    (sixNodeExplicitFactorCoordinates lam w)
    (sixNodeRootValueCoordinateDirection rho sigma)
    (sixNodeRootValueProjection 1)
    (sixNodeAffineCoefficientEval sigma)
    hF v
  rw [show (fun z : Fin 2 → ℝ ↦
      sixNodeRootValueProjection 1 z +
        sixNodeAffineCoefficientEval sigma
          (sixNodeActualFactorNormalIncrement
            hlam hw hsum hfixed hcoprime
              (sixNodeExplicitFactorCoordinates lam w +
                sixNodeRootValueCoordinateDirection rho sigma z))) =
      sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma by
    funext z
    rfl] at h
  rw [h]
  rw [sixNodeRootValueCoordinateDirection_apply]
  rw [sixNodeActualRootCurvatureB_eval]
  simp only [sixNodeAffineCoefficientEval_apply, smul_eq_mul]

end

end ProofProject
