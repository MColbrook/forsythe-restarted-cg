module
public import Krylov.ShadowFlowImplicit
public import Krylov.ShadowFlowCutoff
public import Krylov.ShadowFlowRescale
public import Krylov.ShadowFlowReference
public import Krylov.ShadowFlowResult
public import Krylov.ShadowUniformFlowContract
@[expose] public section
noncomputable section
namespace KrylovAnalysis.FlowComparison
open Set Filter ProofProject
open scoped Topology unitInterval

theorem uniformOrbitFlowBlocks : KrylovTheorems.UniformOrbitFlowBlocks := by
  intro E _ _ _ U G γ F T α uo gd tp ap per ode est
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
  have val (φ t : ℝ) : endpoint f (t,γ φ)=γ (φ+t) := reference_endpoint f fd γ fode φ t
  have tube : Icc 0 (T+1) ×ˢ range γ ⊆ V := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    obtain ⟨φ,rfl⟩ := hx
    obtain ⟨y,pr,_⟩ := referenceProfile f fd.continuous γ fode φ t
    exact ⟨⟨y,pr⟩,by change endpoint f (t,γ φ)∈W; rw [val]; exact kw ⟨_,rfl⟩⟩
  obtain ⟨_,O,_,openO,il,io,contain⟩ := generalized_tube_lemma isCompact_Icc compact vo tube
  obtain ⟨r,rp,br⟩ := compact.exists_cthickening_subset_open openO io
  let K := Metric.cthickening r (range γ)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening compact.isBounded.cthickening
  have balls (φ : ℝ) : Metric.closedBall (γ φ) r ⊆ K := Metric.closedBall_subset_cthickening (mem_range_self φ) r
  let Φ := fun t x => endpoint f (t,x)
  have inc : Icc 0 (T+1) ×ˢ K ⊆ V := fun v hv => contain ⟨il hv.1,br hv.2⟩
  have smo : ContDiffOn ℝ 2 (Function.uncurry Φ) V := sm.mono inter_subset_left
  have time (v : ℝ×E) (hv : v∈V) : Φ v.1 v.2∈U ∧ HasDerivAt (fun t => Φ t v.2) (G (Φ v.1 v.2)) v.1 := by
    have comp : ContDiffAt ℝ 2 (fun t => (t,v.2)) v.1 := contDiffAt_id.prodMk contDiffAt_const
    have de := ((germ v hv.1).1.comp (f:=fun t => (t,v.2)) v.1 comp).differentiableAt (by norm_num)
    refine ⟨wu hv.2,?_⟩
    rw [←fg hv.2]
    exact endpoint_time_deriv fd v.1 v.2 de (comp.continuousAt.tendsto.eventually (oo.mem_nhds hv.1))
  have initial (x : E) : Φ 0 x=x :=
    endpoint_of_profile fd (y:=ContinuousMap.const UnitTime x) (by intro t; simp)
  obtain ⟨ρ,M,hρ,hM,tubeBound⟩ := smoothTube uo gd hK (show 0≤T+1 by linarith)
    vo inc (fun v hv => (time v hv).1) smo (fun v hv => (time v hv).2)
    (fun _ _ => Filter.Eventually.of_forall initial)
  let β := min α 1
  have hβ : 0<β := lt_min ap zero_lt_one
  obtain ⟨A,hA,n₀,hn₀,hF⟩ := est
  -- The same order reduction is used in ShadowResult.fullShadowing.
  have hcons : Consistency U G F β := by
    refine ⟨A,hA,n₀,hn₀,fun n hn ↦ ⟨(hF n hn).1,fun x hx ↦ ?_⟩⟩
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn₀.trans hn
    have hnpos : (0:ℝ)<n := zero_lt_one.trans_le hn1
    have hp : (n:ℝ)^β≤(n:ℝ)^α := Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left _ _)
    have bound : A/(n:ℝ)^(1+α)≤A*(((n:ℝ)⁻¹^β)*(n:ℝ)⁻¹) := by
      rw [Real.rpow_add hnpos,Real.rpow_one,div_eq_mul_inv,mul_inv_rev,Real.inv_rpow hnpos.le]
      gcongr
    exact ⟨((hF n hn).2 x hx).1.trans bound,((hF n hn).2 x hx).2.trans bound⟩
  obtain ⟨C,N,hC,hN,bounds⟩ := flowBlock U G F Φ K T β ρ M uo tp hβ (min_le_right _ _)
    hρ hM tubeBound hcons
  refine ⟨r,rp,V,Φ,vo,(fun φ v hv => inc ⟨hv.1,balls φ hv.2⟩),smo,time,initial,val,
    C,hC,N,hN,?_⟩
  exact fun N hN j φ x hx => bounds N hN j x (balls φ hx)

#print axioms uniformOrbitFlowBlocks

end KrylovAnalysis.FlowComparison
