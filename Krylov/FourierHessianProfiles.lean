module
public import RestartedCG.PrescribedHopfNewtonForField
public import ProofProject.ContinuousCurveVolterra

@[expose] public section
noncomputable section

namespace KrylovAnalysis.FourierHessian
open MeasureTheory Set ForsytheCG ProofProject
open scoped Topology

abbrev K := PrescribedPeriodCircle × UnitTime
abbrev Inputs (Z : Type) := (ℝ × ℝ) × (Z × ℝ)
abbrev Variables (X : Type) := (X × ℝ × ℝ) × ℝ

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

def raySlice (v : C(K,Z)) (θ : PrescribedPeriodCircle) (s : ℝ) :=
  v (θ,unitTimeProj s)

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
theorem sliceContinuous (v : C(K,Z)) (θ : PrescribedPeriodCircle) :
    Continuous (raySlice v θ) :=
  v.continuous.comp (continuous_const.prodMk continuous_unitTimeProj)

/-- Integration along the auxiliary unit interval in the amplitude-divided
periodic equation, as a bounded linear operator in the supremum norms. -/
def rayIntegral : C(K,Z) →L[ℝ] C(PrescribedPeriodCircle,Z) := by
  let T : C(K,Z) →ₗ[ℝ] C(PrescribedPeriodCircle,Z) :=
    { toFun := fun v ↦ ⟨fun θ ↦ ∫ s in (0:ℝ)..1, raySlice v θ s,
        continuousUnitIntervalProfile Z (raySlice v)
          ((v.continuous.comp (continuous_fst.prodMk
            (continuous_unitTimeProj.comp continuous_snd))).continuousOn)⟩
      map_add' := by
        intro v w
        ext θ
        exact intervalIntegral.integral_add
          ((sliceContinuous v θ).intervalIntegrable ..) ((sliceContinuous w θ).intervalIntegrable ..)
      map_smul' := by
        intro c v
        ext θ
        exact intervalIntegral.integral_smul c (raySlice v θ) }
  apply T.mkContinuous 1
  intro v
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg v)).mpr
  intro θ
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖v‖) (a := 0) (b := 1)
    (f := raySlice v θ) (fun s _ ↦ v.norm_coe_le_norm (θ,unitTimeProj s))
  change ‖∫ s in (0:ℝ)..1, raySlice v θ s‖ ≤ ‖v‖
  simpa only [sub_zero,abs_one,mul_one] using h

omit [CompleteSpace Z] in
theorem rayIntegral_apply (v : C(K,Z)) (θ : PrescribedPeriodCircle) :
    rayIntegral v θ = ∫ s in (0:ℝ)..1, v (θ,unitTimeProj s) := rfl

private def linearInputs (evaluation : X →L[ℝ] C(PrescribedPeriodCircle,Z)) :
    Variables X →L[ℝ] C(K,Inputs Z) := by
  let T : Variables X →ₗ[ℝ] C(K,Inputs Z) :=
    { toFun := fun x ↦ ⟨fun k ↦ ((x.1.2.1,x.2),(evaluation x.1.1 k.1,0)),
        continuous_const.prodMk (((evaluation x.1.1).continuous.comp continuous_fst).prodMk continuous_const)⟩
      map_add' := by intro x y; ext k <;> simp
      map_smul' := by intro c x; ext k <;> simp }
  apply T.mkContinuous (max 1 ‖evaluation‖)
  intro x
  apply (ContinuousMap.norm_le _ (mul_nonneg (le_max_of_le_left zero_le_one) (norm_nonneg x))).mpr
  intro k
  have hm : ‖x.1.2.1‖ ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have he : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have hh : ‖x.1.1‖ ≤ ‖x‖ := (le_max_left _ _).trans (le_max_left _ _)
  have hx : ‖x‖ ≤ max 1 ‖evaluation‖ * ‖x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have hφ : ‖evaluation x.1.1 k.1‖ ≤ max 1 ‖evaluation‖ * ‖x‖ :=
    ((evaluation x.1.1).norm_coe_le_norm k.1).trans ((evaluation.le_opNorm _).trans
      (mul_le_mul (le_max_right _ _) hh (norm_nonneg _) (le_max_of_le_left zero_le_one)))
  exact max_le (max_le (hm.trans hx) (he.trans hx))
    (max_le hφ (by change ‖(0:ℝ)‖ ≤ _; rw [norm_zero]; exact (norm_nonneg x).trans hx))

/-- Ray data separate the affine oscillatory mode from the linear Sobolev
evaluation. The fourth coordinate is the integration variable. -/
def inputs (mode : C(PrescribedPeriodCircle,Z)) (evaluation : X →L[ℝ] C(PrescribedPeriodCircle,Z))
    (x : Variables X) : C(K,Inputs Z) :=
  ⟨fun k ↦ ((x.1.2.1,x.2),(mode k.1 + evaluation x.1.1 k.1,k.2.1)),
   continuous_const.prodMk (((mode.continuous.add (evaluation x.1.1).continuous).comp
     continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩

omit [CompleteSpace Z] in
theorem inputsSmooth (mode : C(PrescribedPeriodCircle,Z))
    (evaluation : X →L[ℝ] C(PrescribedPeriodCircle,Z)) :
    ContDiff ℝ 2 (inputs mode evaluation) := by
  let v : C(K,Inputs Z) := ⟨fun k ↦ ((0,0),(mode k.1,k.2.1)),
    continuous_const.prodMk ((mode.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have he : inputs mode evaluation = fun x ↦ v + linearInputs evaluation x := by
    funext x
    apply ContinuousMap.ext
    intro k
    change ((x.1.2.1,x.2),(mode k.1 + evaluation x.1.1 k.1,k.2.1)) =
      ((0,0),(mode k.1,k.2.1)) + ((x.1.2.1,x.2),(evaluation x.1.1 k.1,0))
    simp
  rw [he]
  exact contDiff_const.add (linearInputs evaluation).contDiff

end KrylovAnalysis.FourierHessian
