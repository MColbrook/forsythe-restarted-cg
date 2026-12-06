module
public import Krylov.ShadowFlowImplicit
public import Krylov.ShadowFlowCutoff
public import Krylov.ShadowFlowRescale
public import Krylov.ShadowFlowReference
public import Krylov.ShadowFlowResult
public import Krylov.ShadowOrbitFlowContract
@[expose] public section
noncomputable section
namespace KrylovAnalysis.FlowComparison
open Set Filter ProofProject
open scoped Topology unitInterval

theorem orbitFlowBlocks : KrylovTheorems.OrbitFlowBlocks := by
  intro E _ _ _ U G γ F T α uo gd tp ap per ode est φ
  have gc : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (ode t).2.continuousAt)
  have compact := per.compact_of_continuous tp.ne' gc
  obtain ⟨W,wo,kw,wu,f,fd,fg⟩ := smooth_cutoff compact uo (fun _ ⟨t,eq⟩ => eq ▸ (ode t).1) G gd
  have fode (t : ℝ) : HasDerivAt γ (f (γ t)) t := (fg (kw ⟨t,rfl⟩)).symm ▸ (ode t).2
  let Ω := {v : ℝ×E | existsProfile f v}
  have germ (w : ℝ×E) (h : w∈Ω) := profile_germ fd w h.choose h.choose_spec
  have oo : IsOpen Ω := isOpen_iff_mem_nhds.mpr (fun w hw => (germ w hw).2)
  have sm : ContDiffOn ℝ 2 (endpoint f) Ω := fun w hw => (germ w hw).1.contDiffWithinAt
  let V := Ω ∩ endpoint f ⁻¹' W
  have vo : IsOpen V := sm.continuousOn.isOpen_inter_preimage oo wo
  have val (t : ℝ) : endpoint f (t,γ φ)=γ (φ+t) := reference_endpoint f fd γ fode φ t
  have tube : Icc 0 (T+1) ×ˢ ({γ φ} : Set E) ⊆ V := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain ⟨y,pr,_⟩ := referenceProfile f fd.continuous γ fode φ t
    exact ⟨⟨y,pr⟩,by change endpoint f (t,γ φ)∈W; rw [val]; exact kw ⟨_,rfl⟩⟩
  obtain ⟨_,O,_,openO,il,io,contain⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton vo tube
  obtain ⟨r,rp,br⟩ := Metric.mem_nhds_iff.mp (openO.mem_nhds (io (mem_singleton (γ φ))))
  let Φ := fun t x => endpoint f (t,x)
  have inc : Icc 0 (T+1) ×ˢ Metric.closedBall (γ φ) (r/2) ⊆ V := fun v hv =>
    contain ⟨il hv.1,br (Metric.closedBall_subset_ball (half_lt_self rp) hv.2)⟩
  have smo : ContDiffOn ℝ 2 (Function.uncurry Φ) V := sm.mono inter_subset_left
  have time (v : ℝ×E) (hv : v∈V) : Φ v.1 v.2∈U ∧ HasDerivAt (fun t => Φ t v.2) (G (Φ v.1 v.2)) v.1 := by
    have comp : ContDiffAt ℝ 2 (fun t => (t,v.2)) v.1 := contDiffAt_id.prodMk contDiffAt_const
    have de := ((germ v hv.1).1.comp (f:=fun t => (t,v.2)) v.1 comp).differentiableAt (by norm_num)
    refine ⟨wu hv.2,?_⟩
    rw [←fg hv.2]
    exact endpoint_time_deriv fd v.1 v.2 de (comp.continuousAt.tendsto.eventually (oo.mem_nhds hv.1))
  have initial (x : E) : Φ 0 x=x :=
    endpoint_of_profile fd (y:=ContinuousMap.const UnitTime x) (by intro t; simp)
  refine ⟨r/2,half_pos rp,V,Φ,vo,inc,smo,time,initial,val,?_⟩
  obtain ⟨C,N,hC,hN,bounds⟩ := flowBlocks E U G F (γ φ) (r/2) T α V Φ uo gd (half_pos rp) tp ap vo inc
    (fun v hv => (time v hv).1) smo (fun v hv => (time v hv).2)
    (fun _ _ => Filter.Eventually.of_forall initial) est
  exact ⟨C,hC,N,hN,bounds⟩

#print axioms orbitFlowBlocks

end KrylovAnalysis.FlowComparison
