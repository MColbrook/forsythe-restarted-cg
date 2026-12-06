module

public import RestartedCG.JointStateDerivativeJetsStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

private theorem applyBound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (D : ℝ) (h : ‖T‖ ≤ D) (x : E) : ‖T x‖ ≤ D*‖x‖ :=
  (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 10000000 in
theorem jointStateDerivativeJets : JointStateDerivativeJets := by
  intro Z _ _ G E I
  let Q := Z →L[ℝ] Z
  letI : Norm (E →L[ℝ] E →L[ℝ] E →L[ℝ] Z) :=
    @ContinuousLinearMap.hasOpNorm ℝ ℝ E (E →L[ℝ] E →L[ℝ] Z)
      _ _ _ _ _ _ (RingHom.id ℝ)
  let P : (E →L[ℝ] Z) →L[ℝ] Q := (ContinuousLinearMap.compL ℝ Z E Z).flip I
  let R : (E →L[ℝ] E →L[ℝ] Z) →L[ℝ] (E →L[ℝ] Q) :=
    ContinuousLinearMap.compL ℝ E (E →L[ℝ] Z) Q P
  let J : E → Q := fun x ↦ P (fderiv ℝ G x)
  let J₁ : E → E →L[ℝ] Q := fun x ↦ R (fderiv ℝ (fderiv ℝ G) x)
  let J₂ : E → E →L[ℝ] E →L[ℝ] Q := fun x ↦ R.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x)
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖((0 : ℝ),v)‖ ≤ 1*‖v‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have hP : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    change ‖A.comp I‖ ≤ 1*‖A‖
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simpa only [one_mul,mul_one] using
      (mul_le_mul_of_nonneg_left hI (norm_nonneg A)))
  have hR (A : E →L[ℝ] E →L[ℝ] Z) : ‖R A‖ ≤ ‖A‖ := by
    change ‖P.comp A‖ ≤ ‖A‖
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg A))
  refine ⟨J,J₁,J₂,fun _ ↦ rfl,?_⟩
  intro x D hD hG hNorm
  have hF₁ : ContDiffAt ℝ 2 (fderiv ℝ G) x := hG.fderiv_right (by norm_num)
  have hF₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ G)) x := hF₁.fderiv_right (by norm_num)
  have hB₁ : ‖fderiv ℝ G x‖ ≤ D := by
    rw [← norm_iteratedFDeriv_one G]
    exact hNorm 1 (by norm_num) (by norm_num)
  have hB₂ : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ D := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ G),norm_iteratedFDeriv_fderiv]
    exact hNorm 2 (by norm_num) (by norm_num)
  have hB₃ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x‖ ≤ D := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ G)) x‖ :=
        (norm_iteratedFDeriv_one (fderiv ℝ (fderiv ℝ G))).symm
      _ = ‖iteratedFDeriv ℝ 2 (fderiv ℝ G) x‖ := norm_iteratedFDeriv_fderiv
      _ = ‖iteratedFDeriv ℝ 3 G x‖ := norm_iteratedFDeriv_fderiv
      _ ≤ D := hNorm 3 (by norm_num) (by norm_num)
  have hJ : HasFDerivAt J (J₁ x) x :=
    P.hasFDerivAt.comp x ((hF₁.differentiableAt (by norm_num)).hasFDerivAt)
  have hJ₁ : HasFDerivAt J₁ (J₂ x) x := by
    have hPconst : HasFDerivAt (fun _ : E ↦ P) (0 : E →L[ℝ] ((E →L[ℝ] Z) →L[ℝ] Q)) x :=
      hasFDerivAt_const (𝕜 := ℝ) P x
    have h₂ := (hF₂.differentiableAt (by norm_num)).hasFDerivAt
    change HasFDerivAt (fun y ↦ P.comp (fderiv ℝ (fderiv ℝ G) y))
      (R.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x)) x
    simpa only [ContinuousLinearMap.comp_zero,add_zero,R] using hPconst.clm_comp h₂
  refine ⟨hJ,hJ₁,?_,?_,?_⟩
  · exact (P.le_opNorm _).trans (by simpa only [one_mul] using
      (mul_le_mul hP hB₁ (norm_nonneg _) zero_le_one))
  · exact (hR _).trans hB₂
  · intro v
    let F := E →L[ℝ] Z
    let H := E →L[ℝ] F
    letI : NormedAddCommGroup F := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ F := ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup H := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ H := ContinuousLinearMap.toNormedSpace
    let T : E →L[ℝ] H := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x
    change ‖R (T v)‖ ≤ D * ‖v‖
    have hEval : ‖T v‖ ≤ D*‖v‖ := applyBound (E := E) (F := H) T D hB₃ v
    exact (hR (T v)).trans hEval

end ForsytheCG
