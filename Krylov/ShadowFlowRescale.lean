module
public import Krylov.ShadowFlowProfiles

/-! The time derivative of the endpoint from the normalized Picard equation. -/
@[expose] public section
noncomputable section
open Set Filter Function intervalIntegral ProofProject
open scoped Topology unitInterval
namespace KrylovAnalysis.FlowComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def scaleTime (b : UnitTime) : C(UnitTime,UnitTime) where
  toFun u := ⟨u.1*b.1,mul_nonneg u.2.1 b.2.1,
    (mul_le_of_le_one_right u.2.1 b.2.2).trans u.2.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _

theorem profile_rescale {f : E → E} {h : ℝ} {x : E} {y : C(UnitTime,E)}
    (hy : Profile f h x y) (b : UnitTime) :
    Profile f (h*b.1) x (y.comp (scaleTime b)) := by
  intro t
  let z := y.comp (scaleTime b)
  have same (u : ℝ) (hu : u ∈ Icc 0 t.1) :
      extendUnitCurve z u = extendUnitCurve y (u*b.1) := by
    let a : UnitTime := ⟨u,hu.1,hu.2.trans t.2.2⟩
    rw [restrict_extend z u a.2,restrict_extend y (u*b.1) ((scaleTime b a).2)]
    rfl
  have integrals : (∫ u in (0:ℝ)..t.1,f (extendUnitCurve z u)) =
      ∫ u in (0:ℝ)..t.1,f (extendUnitCurve y (u*b.1)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact congrArg f (same u (by simpa [uIcc_of_le t.2.1] using hu))
  change y (scaleTime b t)=x+(h*b.1) • ∫ u in (0:ℝ)..t.1,f (extendUnitCurve z u)
  rw [hy,integrals,mul_smul,intervalIntegral.smul_integral_comp_mul_right (f:=fun u => f (extendUnitCurve y u)) (a:=0) (b:=t.1) b.1,zero_mul]
  rfl

theorem endpoint_at_fraction {f : E → E} (fd : ContDiff ℝ 2 f) {h : ℝ} {x : E}
    {y : C(UnitTime,E)} (hy : Profile f h x y) (b : UnitTime) :
    endpoint f (h*b.1,x) = y b := by
  rw [endpoint_of_profile fd (profile_rescale hy b)]
  change y (scaleTime b 1)=y b
  apply congrArg y
  exact Subtype.ext (one_mul _)

theorem endpoint_time_deriv {f : E → E} (fd : ContDiff ℝ 2 f) (h : ℝ) (x : E)
    (diff : DifferentiableAt ℝ (fun t => endpoint f (t,x)) h)
    (profiles : ∀ᶠ t in 𝓝 h, existsProfile f (t,x)) :
    HasDerivAt (fun t => endpoint f (t,x)) (f (endpoint f (h,x))) h := by
  obtain ⟨H,b,hH,hb,⟨y,hy⟩⟩ :
      ∃ (H : ℝ) (b : UnitTime), H≠0 ∧ H*b.1=h ∧ existsProfile f (H,x) := by
    by_cases hh : h=0
    · subst h
      obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp profiles
      refine ⟨δ/2,0,by positivity,by simp,ball ?_⟩
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hδ] using half_lt_self hδ
    · exact ⟨h,1,hh,by simp,profiles.self_of_nhds⟩
  let g := fun t => endpoint f (t,x)
  have dg : HasDerivAt g (deriv g h) (H*b.1) := hb.symm ▸ diff.hasDerivAt
  have curveEq : EqOn (fun u => g (H*u)) (extendUnitCurve y) (Icc 0 1) := by
    intro u hu
    exact (endpoint_at_fraction fd hy ⟨u,hu⟩).trans (restrict_extend y u hu).symm
  have dc : HasDerivAt (fun u => g (H*u)) (H • deriv g h) b.1 := by
    simpa [Function.comp_def] using dg.scomp b.1 ((hasDerivAt_id _).const_mul H)
  have dd := (dc.hasDerivWithinAt.congr curveEq.symm (curveEq b.2).symm).derivWithin (uniqueDiffOn_Icc_zero_one _ b.2)
  have de := (profile_deriv fd.continuous hy b).derivWithin (uniqueDiffOn_Icc_zero_one _ b.2)
  have same : deriv g h = f (y b) := by
    have hs := congrArg (fun u : E => H⁻¹ • u) (dd.symm.trans de)
    simpa only [smul_smul,inv_mul_cancel₀ hH,one_smul] using hs
  have end_eq : g h = y b := hb ▸ endpoint_at_fraction fd hy b
  change HasDerivAt g (f (g h)) h
  rw [end_eq,←same]
  exact diff.hasDerivAt

end KrylovAnalysis.FlowComparison
