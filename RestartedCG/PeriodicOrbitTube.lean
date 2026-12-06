module

public import RestartedCG.PeriodicOrbitTubeStatement

@[expose] public section


namespace ForsytheCG

open Set Metric

private theorem timeLipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f df : ℝ → E} {M : ℝ} (hf : ∀ t, HasDerivAt f (df t) t)
    (hM : ∀ t, ‖df t‖ ≤ M) (s t : ℝ) : ‖f s - f t‖ ≤ M * |s - t| := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f)
    (f' := fun u ↦ ContinuousLinearMap.toSpanSingleton ℝ (df u))
    (fun u _ ↦ (hf u).hasFDerivAt.hasFDerivWithinAt)
    (fun u _ ↦ by simpa only [ContinuousLinearMap.norm_toSpanSingleton] using hM u)
    (mem_univ t) (mem_univ s)

theorem periodicOrbitTubeBounds : PeriodicOrbitTubeBounds := by
  intro E _ _ _ U G γ T hU hG hT hPer hODE
  have hγCont : Continuous γ :=
    continuous_iff_continuousAt.2 fun t ↦ (hODE t).2.continuousAt
  have hK : IsCompact (range γ) := hPer.compact_of_continuous hT.ne' hγCont
  have hKU : range γ ⊆ U := forall_mem_range.2 fun t ↦ (hODE t).1
  obtain ⟨r, hr, hTube⟩ := hK.exists_cthickening_subset_open hU hKU
  let Z := cthickening r (range γ)
  have hZ : IsCompact Z :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hZU : Z ⊆ U := hTube
  have hBall (t : ℝ) : closedBall (γ t) r ⊆ Z :=
    closedBall_subset_cthickening (mem_range_self t) r
  have hGAt (x : E) (hx : x ∈ U) : ContDiffAt ℝ 3 G x :=
    hG.contDiffAt (hU.mem_nhds hx)
  have hDAt (x : E) (hx : x ∈ U) : ContDiffAt ℝ 2 (fderiv ℝ G) x :=
    (hGAt x hx).fderiv_right (by norm_num)
  have hDDAt (x : E) (hx : x ∈ U) : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ G)) x :=
    (hDAt x hx).fderiv_right (by norm_num)
  obtain ⟨a, ha⟩ := hZ.exists_bound_of_continuousOn (hG.continuousOn.mono hZU)
  obtain ⟨b, hb⟩ := hZ.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ G) Z from
      fun x hx ↦ (hDAt x (hZU hx)).continuousAt.continuousWithinAt)
  obtain ⟨c, hc⟩ := hZ.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ (fderiv ℝ G)) Z from
      fun x hx ↦ (hDDAt x (hZU hx)).continuousAt.continuousWithinAt)
  let M := max 1 (max a (max b c))
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hGa (t : ℝ) (x : E) (hx : x ∈ closedBall (γ t) r) : ‖G x‖ ≤ M :=
    (ha x (hBall t hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hGb (t : ℝ) (x : E) (hx : x ∈ closedBall (γ t) r) : ‖fderiv ℝ G x‖ ≤ M :=
    (hb x (hBall t hx)).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hGc (t : ℝ) (x : E) (hx : x ∈ closedBall (γ t) r) :
      ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ M :=
    (hc x (hBall t hx)).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hMem (t : ℝ) : γ t ∈ closedBall (γ t) r := mem_closedBall_self hr.le
  have hDiff (x : E) (hx : x ∈ U) : HasFDerivAt G (fderiv ℝ G x) x :=
    ((hGAt x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hDiffD (x : E) (hx : x ∈ U) :
      HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x :=
    ((hDAt x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hState (t : ℝ) (x y : E) (hx : x ∈ closedBall (γ t) r)
      (hy : y ∈ closedBall (γ t) r) : ‖G x - G y‖ ≤ M * ‖x - y‖ :=
    (convex_closedBall (γ t) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := G) (f' := fderiv ℝ G)
      (fun z hz ↦ (hDiff z (hZU (hBall t hz))).hasFDerivWithinAt)
      (hGb t) hy hx
  have hJac (t : ℝ) (x y : E) (hx : x ∈ closedBall (γ t) r)
      (hy : y ∈ closedBall (γ t) r) : ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M * ‖x - y‖ :=
    (convex_closedBall (γ t) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ G) (f' := fderiv ℝ (fderiv ℝ G))
      (fun z hz ↦ (hDiffD z (hZU (hBall t hz))).hasFDerivWithinAt)
      (hGc t) hy hx
  have hV (t : ℝ) : HasDerivAt (fun u ↦ G (γ u))
      (fderiv ℝ G (γ t) (G (γ t))) t :=
    (hDiff (γ t) (hODE t).1).comp_hasDerivAt t (hODE t).2
  have hVD (t : ℝ) : HasDerivAt (fun u ↦ fderiv ℝ G (γ u))
      (fderiv ℝ (fderiv ℝ G) (γ t) (G (γ t))) t :=
    (hDiffD (γ t) (hODE t).1).comp_hasDerivAt t (hODE t).2
  have hVel (s t : ℝ) : ‖G (γ s) - G (γ t)‖ ≤ M ^ 2 * |s - t| :=
    timeLipschitz hV (fun u ↦ by
      rw [pow_two]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hGb u _ (hMem u)) (hGa u _ (hMem u)) (norm_nonneg _) hM0)) s t
  have hVar (s t : ℝ) : ‖fderiv ℝ G (γ s) - fderiv ℝ G (γ t)‖ ≤ M ^ 2 * |s - t| :=
    timeLipschitz hVD (fun u ↦ by
      rw [pow_two]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hGc u _ (hMem u)) (hGa u _ (hMem u)) (norm_nonneg _) hM0)) s t
  refine ⟨r, M, hr, hM, ⟨fun t ↦ (hBall t).trans hZU, hGa, hGb, hGc,
    hState, hJac, timeLipschitz (fun t ↦ (hODE t).2) (fun t ↦ hGa t _ (hMem t)),
    hVel, hVar, ?_⟩⟩
  intro t h
  have hDerivBound : ∀ s ∈ segment ℝ t (t + h),
      ‖ContinuousLinearMap.toSpanSingleton ℝ (G (γ s)) -
          ContinuousLinearMap.toSpanSingleton ℝ (G (γ t))‖ ≤ (M ^ 2) * |h| := by
    intro s hs
    have heq :
        ContinuousLinearMap.toSpanSingleton ℝ (G (γ s)) -
          ContinuousLinearMap.toSpanSingleton ℝ (G (γ t)) =
          ContinuousLinearMap.toSpanSingleton ℝ (G (γ s) - G (γ t)) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
    rw [heq, ContinuousLinearMap.norm_toSpanSingleton]
    refine (hVel s t).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using (norm_sub_le_of_mem_segment hs)
  have hMV := (convex_segment t (t + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := γ) (f' := fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (G (γ s)))
    (φ := ContinuousLinearMap.toSpanSingleton ℝ (G (γ t)))
    (fun s _ ↦ (hODE s).2.hasFDerivAt.hasFDerivWithinAt) hDerivBound
    (left_mem_segment ℝ t (t + h)) (right_mem_segment ℝ t (t + h))
  have hMV' : ‖γ (t + h) - γ t - h • G (γ t)‖ ≤ (M ^ 2) * (|h| * |h|) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, add_sub_cancel_left, Real.norm_eq_abs,
      mul_assoc] using hMV
  have hAbs : |h| * |h| = h ^ 2 := (pow_two |h|).symm.trans (sq_abs h)
  rwa [hAbs] at hMV'

end ForsytheCG
