module
public import Krylov.ShadowHessianContract
public import Krylov.ShadowLiftedFlow

@[expose] public section
noncomputable section
namespace KrylovAnalysis.FlowComparison
open Set Filter Metric Function
open scoped Topology

theorem flowHessian : KrylovTheorems.FlowHessian := by
  intro E _ _ _ U G Φ V p r H hr hH hU hG hV sub dom smooth ode initial
  let F := uncurry Φ
  let K := closedBall p r
  let D : Set (ℝ × E) := Icc 0 H ×ˢ K
  let J := fun z : ℝ × E => (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let W := fun z : ℝ × E => (fderiv ℝ G (F z)).comp (J z)
  have jc (z : ℝ × E) (hz : z∈V) : J z = fderiv ℝ (Φ z.1) z.2 := by
    have df : HasFDerivAt F (fderiv ℝ F z) (z.1,z.2) :=
      ((smooth.contDiffAt (hV.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    exact (df.comp _ (hasFDerivAt_prodMk_right z.1 z.2)).fderiv.symm
  have wc (z : ℝ × E) (hz : z∈V) : ContDiffAt ℝ 1 W z := by
    have fc : ContDiffAt ℝ 2 F z := smooth.contDiffAt (hV.mem_nhds hz)
    have g := hG.contDiffAt (hU.mem_nhds (dom z hz))
    have dg : ContDiffAt ℝ 2 (fderiv ℝ G) (F z) := g.fderiv_right (by norm_num)
    have df : ContDiffAt ℝ 1 (fderiv ℝ F) z := fc.fderiv_right (by norm_num)
    exact ((dg.of_le (by norm_num)).comp z (fc.of_le (by norm_num))).clm_comp
      (df.clm_comp contDiffAt_const)
  have dc : IsCompact D := isCompact_Icc.prod (isCompact_closedBall p r)
  obtain ⟨b,hb⟩ := dc.exists_bound_of_continuousOn (f:=fderiv ℝ W)
    (fun z hz => ((wc z (sub hz)).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt)
  let C := max 1 b
  have cp : 0<C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cv : Convex ℝ D := (convex_Icc _ _).prod (convex_closedBall p r)
  have lw (u : ℝ) (hu : u∈Icc 0 H) (x y : E) (hx : x∈K) (hy : y∈K) :
      ‖W (u,x)-W (u,y)‖ ≤ C*‖x-y‖ := by
    have m := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f:=W) (f':=fderiv ℝ W)
      (fun z hz => ((wc z (sub hz)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => (hb z hz).trans (le_max_right _ _ : b≤C))
      (show (u,y)∈D from ⟨hu,hy⟩) (show (u,x)∈D from ⟨hu,hx⟩)
    simpa [Prod.norm_def] using m
  let P := fun t x => fderiv ℝ (Φ t) x
  have dP (t : ℝ) (x : E) (tz : (t,x)∈V) : HasDerivAt (fun u => P u x) (W (t,x)) t := by
    have h := lift_deriv hV smooth
      (fun z hz => (hG.contDiffAt (hU.mem_nhds (dom z hz))).differentiableAt (by norm_num))
      ode t x tz
    have j := jc (t,x) tz
    dsimp only [W]
    rw [j]
    exact h.snd
  have init (x) (hx : x∈K) : P 0 x=1 := congrArg Prod.snd (lift_initial (initial x hx))
  have spatial (t : ℝ) (ht : t∈Icc 0 H) (x y : E) (hx : x∈K) (hy : y∈K) :
      ‖P t x-P t y‖ ≤ C*t*‖x-y‖ := by
    let Vx := fun u => P u x-P u y
    have dv (u) (hu : u∈Icc 0 H) : HasDerivAt Vx (W (u,x)-W (u,y)) u :=
      (dP u x (sub ⟨hu,hx⟩)).sub (dP u y (sub ⟨hu,hy⟩))
    have m := (convex_Icc (0:ℝ) H).norm_image_sub_le_of_norm_hasFDerivWithin_le (f:=Vx)
      (f':=fun u => ContinuousLinearMap.toSpanSingleton ℝ (W (u,x)-W (u,y)))
      (fun u hu => (dv u hu).hasFDerivAt.hasFDerivWithinAt)
      (fun u hu => by simpa only [ContinuousLinearMap.norm_toSpanSingleton] using lw u hu x y hx hy)
      (left_mem_Icc.mpr hH.le) ht
    simpa only [Vx,init x hx,init y hy,sub_self,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1,
      mul_right_comm C ‖x-y‖ t] using m
  refine ⟨C,cp,?_⟩
  intro t ht x hx
  have xb : x∈ball p r := lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
  have xn : K ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds xb) ball_subset_closedBall
  have smoothAt : ContDiffAt ℝ 2 (Φ t) x :=
    (smooth.contDiffAt (hV.mem_nhds (sub ⟨ht,ball_subset_closedBall xb⟩))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨(smoothAt.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num),
    norm_fderiv_le_of_lip' ℝ (mul_nonneg cp.le ht.1) ?_⟩
  filter_upwards [xn] with y hy
  exact spatial t ht y x hy (ball_subset_closedBall xb)

#print axioms flowHessian
end KrylovAnalysis.FlowComparison
