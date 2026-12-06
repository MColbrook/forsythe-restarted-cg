module
public import ProofProject.ShortStepFlow
public import ProofProject.ShortStepPicardSolution
public import Mathlib
@[expose] public section
noncomputable section
namespace KrylovAnalysis.FlowComparison
open Set Filter ContinuousMap intervalIntegral ProofProject
open scoped Topology unitInterval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Profile (f : E → E) (h : ℝ) (x : E) (y : C(UnitTime,E)) : Prop :=
  ∀ t : UnitTime, y t=x+h • ∫ u in (0:ℝ)..t.1,f (extendUnitCurve y u)

def existsProfile (f : E → E) (w : ℝ×E) := ∃ y,Profile f w.1 w.2 y

def endpoint (f : E → E) (w : ℝ×E) : E := by
  classical
  exact if ex : existsProfile f w then ex.choose (1 : UnitTime) else w.2

theorem restrict_extend (y : C(UnitTime,E)) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    extendUnitCurve y u=y ⟨u,hu⟩ := by
  change y (unitTimeProj u)=_
  exact congrArg y (Set.projIcc_of_mem zero_le_one hu)

theorem profile_deriv {f : E → E} (fc : Continuous f) {h x y} (p : Profile f h x y) (t : UnitTime) :
    HasDerivWithinAt (extendUnitCurve y) (h • f (y t)) (Icc (0:ℝ) 1) t.1 := by
  let F := fun u : ℝ => x+h • ∫ v in (0:ℝ)..u,f (extendUnitCurve y v)
  have id : EqOn (extendUnitCurve y) F (Icc (0:ℝ) 1) := fun u hu => (restrict_extend y u hu).trans (p ⟨u,hu⟩)
  have der : HasDerivAt F (h • f (y t)) t.1 := by
    simpa only [F,Function.comp_def,Pi.smul_apply,restrict_extend y t.1 t.2] using
      (((fc.comp (continuous_extendUnitCurve y)).integral_hasStrictDerivAt 0 t.1).hasDerivAt.const_smul h).const_add x
  exact der.hasDerivWithinAt.congr id (id t.2)

theorem profile_zero {f : E → E} {h x y} (p : Profile f h x y) : y (0 : UnitTime)=x := by simpa using p 0

theorem profile_unique {f : E → E} (fd : ContDiff ℝ 2 f) {h x y z} (p : Profile f h x y) (q : Profile f h x z) : y=z := by
  let F := fun u : E => h • f u
  have Fd : ContDiff ℝ 2 F := contDiff_const.smul fd
  let I := Icc (0:ℝ) 1
  let A := range y ∪ range z
  have compactA : IsCompact A := (isCompact_range y.continuous).union (isCompact_range z.continuous)
  obtain ⟨R,hR⟩ := compactA.isBounded.subset_closedBall (0:E)
  have box := isCompact_closedBall (0:E) R
  obtain ⟨M,bound⟩ := box.bddAbove_image (Fd.continuous_fderiv (by norm_num)).norm.continuousOn
  let K := M.toNNReal
  have lip : LipschitzOnWith K F (Metric.closedBall (0:E) R) := by
    apply (convex_closedBall (0:E) R).lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => Fd.differentiable (by norm_num) x)
    intro x hx
    exact_mod_cast (le_trans (bound ⟨x,hx,rfl⟩) (Real.le_coe_toNNReal M))
  have side {y} (hy : Profile f h x y) (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      HasDerivWithinAt (extendUnitCurve y) (F (extendUnitCurve y t)) (Ici t) t := by
    let b : UnitTime := ⟨t,ht.1,ht.2.le⟩
    have dd := profile_deriv fd.continuous hy b
    rw [restrict_extend y t b.2]
    exact dd.mono_of_mem_nhdsWithin (Filter.inter_mem
      (Filter.mem_of_superset self_mem_nhdsWithin fun u hu => le_trans ht.1 hu)
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.2)))
  have eq := ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Metric.closedBall (0:E) R)
    (v:=fun _ => F) (fun _ _ => lip) (continuous_extendUnitCurve y).continuousOn (side p)
    (fun t ht => hR (Or.inl ⟨⟨t,ht.1,ht.2.le⟩,(restrict_extend y t ⟨ht.1,ht.2.le⟩).symm⟩))
    (continuous_extendUnitCurve z).continuousOn (side q)
    (fun t ht => hR (Or.inr ⟨⟨t,ht.1,ht.2.le⟩,(restrict_extend z t ⟨ht.1,ht.2.le⟩).symm⟩))
    (by simpa [restrict_extend,profile_zero p,profile_zero q] using (profile_zero p).trans (profile_zero q).symm)
  ext t
  exact (restrict_extend y t t.2).symm.trans ((eq t.2).trans (restrict_extend z t t.2))

theorem endpoint_of_profile {f : E → E} (fd : ContDiff ℝ 2 f) {h x y} (hy : Profile f h x y) :
    endpoint f (h,x)=y 1 := by
  classical
  have ex : existsProfile f (h,x) := ⟨y,hy⟩
  rw [endpoint,dif_pos ex,profile_unique fd ex.choose_spec hy]

end KrylovAnalysis.FlowComparison
