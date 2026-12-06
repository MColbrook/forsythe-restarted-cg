module

public import RestartedCG.LinearODEFiniteIntervalStatement
public import RestartedCG.TimeDependentLinearPicard

@[expose] public section


namespace ForsytheCG

open Set MeasureTheory intervalIntegral ProofProject

private theorem extendUnitCurve_at {E : Type*} [TopologicalSpace E]
    (x : C(UnitTime, E)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    extendUnitCurve x s = x ⟨s, hs⟩ := by
  simp [extendUnitCurve, unitTimeProj, Set.projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) hs]

theorem linearODEFiniteInterval : LinearODEFiniteInterval := by
  intro E _ _ _ A S x₀ hA hS
  have hScaleCont : Continuous (fun t : UnitTime ↦ S * t.1) :=
    continuous_const.mul continuous_subtype_val
  have hACont : Continuous (fun t : UnitTime ↦ A (S * t.1)) := hA.comp hScaleCont
  have hCoeffCont : Continuous (fun t : UnitTime ↦ S • A (S * t.1)) :=
    hACont.const_smul S
  let a : C(UnitTime, E →L[ℝ] E) := ⟨fun t ↦ S • A (S * t.1), hCoeffCont⟩
  obtain ⟨c, hPic, hUnique⟩ := timeDependentLinearPicard E a x₀
  let f (c₀ : C(UnitTime, E)) (s : ℝ) :=
    (extendUnitCurve a s) (extendUnitCurve c₀ s)
  have hContF (c₀ : C(UnitTime, E)) : Continuous (f c₀) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((continuous_extendUnitCurve a).prodMk (continuous_extendUnitCurve c₀))
  let v (s : ℝ) := x₀ + ∫ u in (0 : ℝ)..s, f c u
  let x (t : ℝ) := v (t / S)
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : v s = c ⟨s, hs⟩ :=
    (hPic ⟨s, hs⟩).symm
  have hvDer (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt v (S • A (S * s) (v s)) s := by
    have hd := ((hContF c).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add x₀
    change HasDerivAt v (f c s) s at hd
    unfold f at hd
    rw [extendUnitCurve_at a hs, extendUnitCurve_at c hs, ← hv s hs] at hd
    exact hd
  have hArg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : t / S ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hS.le, (div_le_one hS).2 ht.2⟩
  have hScale (t : ℝ) : S * (t / S) = t := by field_simp [hS.ne']
  have hdx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : HasDerivAt x (A t (x t)) t := by
    have hd := (hvDer (t / S) (hArg t ht)).scomp t ((hasDerivAt_id t).div_const S)
    change HasDerivAt x ((1 / S) • (S • A (S * (t / S)) (v (t / S)))) t at hd
    rwa [hScale t, smul_smul, one_div, inv_mul_cancel₀ hS.ne', one_smul] at hd
  have hVcont : Continuous v :=
    continuous_iff_continuousAt.2 fun t ↦
      ((hContF c).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀ |>.continuousAt
  refine ⟨x, hVcont.comp (continuous_id.div_const S), by simp [x, v], hdx, ?_⟩
  intro y hy hy₀ hyDer t ht
  let wy (s : ℝ) := y (S * s)
  have hScaleMaps : MapsTo (fun s : ℝ ↦ S * s) (Icc 0 1) (Icc 0 S) := by
    intro s hs
    exact ⟨mul_nonneg hS.le hs.1, by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 hS.le⟩
  have hWyCont : ContinuousOn wy (Icc 0 1) :=
    hy.comp (continuous_const.mul continuous_id).continuousOn hScaleMaps
  let yc : C(UnitTime, E) :=
    ⟨fun s ↦ wy s.1, hWyCont.domRestrict⟩
  have hYpic : ∀ s : UnitTime, yc s = x₀ + ∫ u in (0 : ℝ)..s.1, f yc u := by
    intro s
    have hc' : ContinuousOn wy (Icc (0 : ℝ) s.1) := hWyCont.mono (Icc_subset_Icc_right s.2.2)
    have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) s.1) : HasDerivAt wy (f yc u) u := by
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le.trans s.2.2⟩
      have huT : S * u ∈ Ioo (0 : ℝ) S :=
        ⟨mul_pos hS hu.1, by simpa only [mul_one] using
          mul_lt_mul_of_pos_left (hu.2.trans_le s.2.2) hS⟩
      have hd' := (hyDer (S * u) huT).scomp u
        (show HasDerivAt (fun w : ℝ ↦ S * w) S u from
          by simpa only [id, mul_one] using (hasDerivAt_id u).const_mul S)
      unfold f
      rw [extendUnitCurve_at a huI, extendUnitCurve_at yc huI]
      exact hd'
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.2.1 hc' hd
      ((hContF yc).intervalIntegrable 0 s.1)
    have hWy₀ : wy 0 = x₀ := by simpa [wy] using hy₀
    change wy s.1 = x₀ + ∫ u in (0 : ℝ)..s.1, f yc u
    rw [hFTC, hWy₀]
    abel
  have hEq := hUnique yc hYpic
  let s : UnitTime := ⟨t / S, hArg t ht⟩
  calc
    y t = yc s := by change y t = y (S * (t / S)); rw [hScale]
    _ = c s := DFunLike.congr_fun hEq s
    _ = x t := (hv _ (hArg t ht)).symm

end ForsytheCG
