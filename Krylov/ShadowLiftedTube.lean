module
public import Krylov.ShadowFlowData

/-! A compact union of lifted trajectories has uniform spatial, temporal
and Euler remainder estimates. The Taylor argument follows the authors'
RestartedCG.PeriodicOrbitTube, applied on a finite time interval. -/
@[expose] public section
noncomputable section
open Set Metric
namespace KrylovAnalysis.FlowComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem time_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f df : ℝ → F} {M H : ℝ} (der : ∀ t∈Icc 0 H,HasDerivAt f (df t) t)
    (bd : ∀ t∈Icc 0 H,‖df t‖≤M) {s t : ℝ} (hs : s∈Icc 0 H) (ht : t∈Icc 0 H) :
    ‖f s-f t‖ ≤ M*|s-t| := by
  rw [←Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) H).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f:=f) (f':=fun u => ContinuousLinearMap.toSpanSingleton ℝ (df u))
    (fun u hu => (der u hu).hasFDerivAt.hasFDerivWithinAt)
    (fun u hu => by simpa only [ContinuousLinearMap.norm_toSpanSingleton] using bd u hu) ht hs

theorem compactTube (U : Set E) (G : E → E) (Φ : ℝ → E → E) (K : Set E) (H : ℝ)
    (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U) (hK : IsCompact K)
    (himage : ∀ x∈K,∀ t∈Icc 0 H,Φ t x∈U)
    (joint : ContinuousOn (Function.uncurry (curve Φ)) (Icc 0 H ×ˢ K))
    (ode : ∀ x∈K,∀ t∈Icc 0 H,HasDerivAt (fun t => curve Φ t x) (field G (curve Φ t x)) t)
    (initial : ∀ x∈K,curve Φ 0 x=(x,1)) : ∃ r M,0<r ∧ 1≤M ∧ Tube U G Φ K H r M := by
  let C := Function.uncurry (curve Φ) '' (Icc 0 H ×ˢ K)
  let W : Set (Jet E) := Prod.fst ⁻¹' U
  have hc : IsCompact C := (isCompact_Icc.prod hK).image_of_continuousOn joint
  have hw : IsOpen W := hU.preimage continuous_fst
  have sub : C ⊆ W := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact himage x hx t ht
  obtain ⟨r,hr,hsub⟩ := hc.exists_cthickening_subset_open hw sub
  let Z := cthickening r C
  have hz : IsCompact Z := isCompact_of_isClosed_isBounded isClosed_cthickening hc.isBounded.cthickening
  have ball (x) (hx : x∈K) (t) (ht : t∈Icc 0 H) : closedBall (curve Φ t x) r ⊆ Z :=
    closedBall_subset_cthickening (show curve Φ t x ∈ C from ⟨(t,x),⟨ht,hx⟩,rfl⟩) r
  have center (x) (hx : x∈K) (t) (ht : t∈Icc 0 H) : curve Φ t x ∈ Z :=
    ball x hx t ht (mem_closedBall_self hr.le)
  have smooth (z : Jet E) (h : z∈W) : ContDiffAt ℝ 1 (field G) z := by
    have gx := hG.contDiffAt (hU.mem_nhds h)
    have dg : ContDiffAt ℝ 2 (fderiv ℝ G) z.1 := gx.fderiv_right (by norm_num)
    exact ((gx.of_le (by norm_num)).comp z contDiffAt_fst).prodMk
      (((dg.of_le (by norm_num)).comp z contDiffAt_fst).clm_comp contDiffAt_snd)
  obtain ⟨a,ha⟩ := hz.exists_bound_of_continuousOn (continuous_snd.continuousOn :
    ContinuousOn (fun z : Jet E => z.2) Z)
  obtain ⟨b,hb⟩ := hz.exists_bound_of_continuousOn (show ContinuousOn (field G) Z from
    fun z zm => (smooth z (hsub zm)).continuousAt.continuousWithinAt)
  obtain ⟨c,hc'⟩ := hz.exists_bound_of_continuousOn (f:=fderiv ℝ (field G)) (show ContinuousOn (fderiv ℝ (field G)) Z from
    fun z zm => ((smooth z (hsub zm)).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt)
  let M := max 1 (max a (max b (max c (c*b))))
  have aM : a≤M := le_trans (le_max_left _ _) (le_max_right _ _)
  have bM : b≤M := le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have cM : c≤M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have cbM : c*b≤M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have diff (z : Jet E) (zm : z∈Z) := ((smooth z (hsub zm)).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨r,M,hr,le_max_left _ _,initial,fun x hx t ht z h => hsub (ball x hx t ht h),
    fun x hx t ht z h => (ha z (ball x hx t ht h)).trans aM,?_,?_,?_⟩
  · intro x hx t ht z zc
    exact (convex_closedBall (curve Φ t x) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f:=field G) (f':=fderiv ℝ (field G))
      (fun y hy => (diff _ (ball x hx t ht hy)).hasFDerivWithinAt)
      (fun y hy => (hc' y (ball x hx t ht hy)).trans cM) (mem_closedBall_self hr.le) zc
  · intro x hx t ht u hu
    exact time_bound (ode x hx) (fun k hk => (hb _ (center x hx k hk)).trans bM) ht hu
  · intro x hx t ht h hp he
    let v := fun u => field G (curve Φ u x)
    have dv (u) (hu : u∈Icc 0 H) := (diff _ (center x hx u hu)).comp_hasDerivAt u (ode x hx u hu)
    have vb (u) (hu : u∈Icc 0 H) :
        ‖fderiv ℝ (field G) (curve Φ u x) (v u)‖ ≤ M := by
      have zc := center x hx u hu
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (hc' _ zc) (hb _ zc) (norm_nonneg _) ((norm_nonneg _).trans (hc' _ zc))).trans cbM)
    have tl {s u} (hs : s∈Icc 0 H) (hu : u∈Icc 0 H) : ‖v s-v u‖≤M*|s-u| := time_bound dv vb hs hu
    have seg : segment ℝ t (t+h) ⊆ Icc 0 H := (convex_Icc _ _).segment_subset ht ⟨by linarith [ht.1],he⟩
    have db (u) (hu : u∈segment ℝ t (t+h)) :
        ‖ContinuousLinearMap.toSpanSingleton ℝ (v u)-ContinuousLinearMap.toSpanSingleton ℝ (v t)‖ ≤ M*h := by
      have eq : ContinuousLinearMap.toSpanSingleton ℝ (v u)-ContinuousLinearMap.toSpanSingleton ℝ (v t) =
          ContinuousLinearMap.toSpanSingleton ℝ (v u-v t) := by
        apply ContinuousLinearMap.ext
        intro w
        simp [ContinuousLinearMap.toSpanSingleton_apply,smul_sub]
      rw [eq,ContinuousLinearMap.norm_toSpanSingleton]
      apply (tl (seg hu) ht).trans
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _ : 1≤M))
      simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg hp] using norm_sub_le_of_mem_segment hu
    have mv := (convex_segment t (t+h)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f:=fun u => curve Φ u x) (f':=fun u => ContinuousLinearMap.toSpanSingleton ℝ (v u))
      (φ:=ContinuousLinearMap.toSpanSingleton ℝ (v t))
      (fun u hu => (ode x hx u (seg hu)).hasFDerivAt.hasFDerivWithinAt) db
      (left_mem_segment ℝ t (t+h)) (right_mem_segment ℝ t (t+h))
    simpa only [v,ContinuousLinearMap.toSpanSingleton_apply,add_sub_cancel_left,Real.norm_eq_abs,
      abs_of_nonneg hp,pow_two,mul_assoc,sub_add_eq_sub_sub] using mv

#print axioms compactTube
end KrylovAnalysis.FlowComparison
