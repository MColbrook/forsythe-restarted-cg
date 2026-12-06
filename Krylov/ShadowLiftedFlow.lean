module
public import Krylov.ShadowFlowData

/-! The variational equation for a jointly C² local flow. Equality of the
two mixed second derivatives gives the derivative of the flow Jacobian. -/
@[expose] public section
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Topology
namespace KrylovAnalysis.FlowComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem spatial_partial {Φ : ℝ → E → E} (u : ℝ × E)
    (h : DifferentiableAt ℝ (uncurry Φ) u) :
    fderiv ℝ (Φ u.1) u.2 = (fderiv ℝ (uncurry Φ) u).comp (.inr ℝ ℝ E) := by
  let i : E → ℝ × E := fun y => (u.1,y)
  have hi : HasFDerivAt i (.inr ℝ ℝ E) u.2 := hasFDerivAt_prodMk_right ..
  have hF : HasFDerivAt (uncurry Φ) (fderiv ℝ (uncurry Φ) u) (i u.2) := h.hasFDerivAt
  exact (hF.comp _ hi).fderiv

theorem lift_continuous {Φ : ℝ → E → E} {V : Set (ℝ × E)} (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ 2 (uncurry Φ) V) : ContinuousOn (uncurry (curve Φ)) V := by
  intro v hv
  let R : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (.inr ℝ ℝ E)
  have h := hΦ.contDiffAt (hV.mem_nhds hv)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (uncurry Φ)) v := h.fderiv_right (by norm_num)
  apply ContinuousAt.continuousWithinAt
  apply (h.continuousAt.prodMk (R.continuous.continuousAt.comp hD.continuousAt)).congr
  filter_upwards [hV.mem_nhds hv] with v hv
  exact Prod.ext rfl (spatial_partial v ((hΦ.contDiffAt (hV.mem_nhds hv)).differentiableAt (by norm_num))).symm

theorem lift_deriv {Φ : ℝ → E → E} {G : E → E} {V : Set (ℝ × E)}
    (hV : IsOpen V) (hΦ : ContDiffOn ℝ 2 (uncurry Φ) V)
    (hG : ∀ v ∈ V,DifferentiableAt ℝ G (Φ v.1 v.2))
    (ode : ∀ v ∈ V,HasDerivAt (fun t => Φ t v.2) (G (Φ v.1 v.2)) v.1)
    (t : ℝ) (x : E) (h : (t,x) ∈ V) :
    HasDerivAt (fun a => curve Φ a x) (field G (curve Φ t x)) t := by
  let F := uncurry Φ
  let v := (t,x)
  let e : ℝ × E := (1,0)
  let D := fderiv ℝ F
  let H := fderiv ℝ D v
  let ev : ((ℝ × E) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
  let R : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (.inr ℝ ℝ E)
  have hF : ContDiffAt ℝ 2 F v := hΦ.contDiffAt (hV.mem_nhds h)
  have hF' : HasFDerivAt F (D v) v := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hD' : HasFDerivAt D H v :=
    ((hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have time_eq : (fun w => ev (D w)) =ᶠ[𝓝 v] (G ∘ F) := by
    filter_upwards [hV.mem_nhds h] with w hw
    have df := ((hΦ.contDiffAt (hV.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    let j : ℝ → ℝ × E := fun a => (a,w.2)
    have hj : HasFDerivAt j (.inl ℝ ℝ E) w.1 := hasFDerivAt_prodMk_left ..
    have hFj : HasFDerivAt F (D w) (j w.1) := df
    exact ((hFj.comp w.1 hj).hasDerivAt).unique (ode w hw)
  have hdiff : ev.comp H = (fderiv ℝ G (F v)).comp (D v) := by
    apply (ev.hasFDerivAt.comp v hD').unique
    exact (((hG v h).hasFDerivAt.comp v hF').congr_of_eventuallyEq time_eq)
  have hJ : R (H e) = (fderiv ℝ G (Φ t x)).comp (fderiv ℝ (Φ t) x) := by
    rw [spatial_partial v hF'.differentiableAt]
    ext w
    change H e (0,w) = (fderiv ℝ G (F v)) (D v (0,w))
    exact (hF.isSymmSndFDerivAt (by norm_num) e (0,w)).trans
      (congrArg (fun L : (ℝ × E) →L[ℝ] E => L (0,w)) hdiff)
  have hJac : HasDerivAt (fun a => fderiv ℝ (Φ a) x) (R (H e)) t := by
    have ht := ((R.hasFDerivAt.comp v hD').comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt
    apply ht.congr_of_eventuallyEq
    have near : ∀ᶠ a in 𝓝 t, (a,x) ∈ V :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hV.mem_nhds h)
    filter_upwards [near] with a ha
    exact spatial_partial (a,x) ((hΦ.contDiffAt (hV.mem_nhds ha)).differentiableAt (by norm_num))
  exact (ode v h).prodMk (hJ ▸ hJac)

theorem lift_initial {Φ : ℝ → E → E} {x : E} (h : Φ 0 =ᶠ[𝓝 x] id) :
    curve Φ 0 x = (x,1) := by
  exact Prod.ext h.eq_of_nhds (h.fderiv_eq.trans (fderiv_fun_id))

end KrylovAnalysis.FlowComparison
