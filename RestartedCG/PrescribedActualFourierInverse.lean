module

public import RestartedCG.PrescribedActualFourierInverseStatement
public import RestartedCG.PrescribedGaugeRealization
public import RestartedCG.QuarticExampleAugmentedFourier
public import RestartedCG.QuarticExamplePeriodicInverseBound

@[expose] public section


namespace ForsytheCG

private theorem inverseOfLinearSolutions {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (D : X →L[ℝ] Y) (B : ℝ) (hB : 0 ≤ B) (hinj : Function.Injective D)
    (hsurj : ∀ f, ∃ u, D u = f ∧ ‖u‖ ≤ B*‖f‖) :
    ∃ D₀ : X ≃L[ℝ] Y, D₀.toContinuousLinearMap = D ∧ ‖D₀.symm.toContinuousLinearMap‖ ≤ B := by
  let D₀ : X ≃L[ℝ] Y :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr (fun f ↦ ⟨_,(hsurj f).choose_spec.1⟩))
  refine ⟨D₀,rfl,ContinuousLinearMap.opNorm_le_bound _ hB (fun f ↦ ?_)⟩
  obtain ⟨u,hu,hNorm⟩ := hsurj f
  have he : D₀.symm f = u := by
    apply D₀.injective
    rw [D₀.apply_symm_apply]
    exact hu.symm
  change ‖D₀.symm f‖ ≤ _
  rw [he]
  exact hNorm

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 3500000 in
theorem prescribedActualFourierInverse : PrescribedActualFourierInverse := by
  intro n C F c a Z E X Y decoded D hConj hA hV hJ hAction
  let S := realPeriodicCoefficientSpace C.conj
  letI : NormedSpace ℝ S := Submodule.normedSpace (𝕜 := ℝ) S
  letI : NormedSpace ℝ X := Submodule.normedSpace (𝕜 := ℝ) X
  letI : NormedSpace ℝ (X × ℝ × ℝ) := Prod.normedSpace
  letI : NormedSpace ℝ Y := inferInstanceAs (NormedSpace ℝ (PrescribedStateL2 Z))
  have hW (k : ℤ) : 0 < periodicH1Weight k := by unfold periodicH1Weight; positivity
  have hWneg (k : ℤ) : periodicH1Weight (-k) = periodicH1Weight k := by simp [periodicH1Weight]
  have hReal (f : Y) (k : ℤ) : F.coefficient f (-k) = c.conjugate (F.coefficient f k) := by
    rw [hConj]
    apply WithLp.ofLp_injective
    funext i
    rw [C.conj_apply]
    exact F.real f k i
  have hDecReal (h : X) (k : ℤ) : decoded h (-k) = c.conjugate (decoded h k) := by
    have hR := h.val.property
    change h.val.val ∈ realPeriodicCoefficientSpace C.conj at hR
    let K := fun j : ℤ ↦ ((lp.evalCLM ℝ (fun _ : ℤ ↦ E) 2 (-j)) -
      C.conj.comp (lp.evalCLM ℝ (fun _ : ℤ ↦ E) 2 j)).ker
    change h.val.val ∈ ⨅ j, K j at hR
    have hh := (Submodule.mem_iInf K).mp hR k
    change h.val.val (-k)-C.conj (h.val.val k) = 0 at hh
    change periodicDecodedCoefficient periodicH1Weight (h.val.val) (-k) =
      c.conjugate (periodicDecodedCoefficient periodicH1Weight (h.val.val) k)
    simp only [periodicDecodedCoefficient,hWneg,hConj,sub_eq_zero.mp hh,map_smul]
  have hDecGauge (h : X) : c.a (decoded h 1) = 0 := by
    have hh := h.property
    change a (h.val.val 1) = 0 at hh
    simp only [decoded,hA,periodicDecodedCoefficient,map_smul,hh,smul_zero]
  have hDecInj : Function.Injective decoded := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext k
    have hv := congrArg (fun v : E ↦ Real.sqrt (periodicH1Weight k) • v) (congrFun h k)
    change Real.sqrt (periodicH1Weight k) • ((Real.sqrt (periodicH1Weight k))⁻¹ • f.val.val k) =
      Real.sqrt (periodicH1Weight k) • ((Real.sqrt (periodicH1Weight k))⁻¹ • g.val.val k) at hv
    simpa only [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.2 (hW k)).ne',one_smul] using hv
  have hInjective : Function.Injective D := by
    intro u v h
    obtain ⟨res,_,hUnique⟩ := prescribedAugmentedFourierInverse E c (F.coefficient (D u)) (hReal (D u))
    have hu := hUnique (decoded u.1,u.2)
      ⟨hDecReal u.1,hDecGauge u.1,fun k ↦ (hAction u k).symm⟩
    have hv := hUnique (decoded v.1,v.2)
      ⟨hDecReal v.1,hDecGauge v.1,fun k ↦ by rw [h,hAction]⟩
    have he := hu.trans hv.symm
    exact Prod.ext (hDecInj (congrArg Prod.fst he))
      (congrArg (fun r : (ℤ → E) × ℝ × ℝ ↦ r.2) he)
  obtain ⟨B,hB,hInv⟩ := prescribedPeriodicInverseBound E c hV hJ
  have hSurj (f : Y) : ∃ u, D u = f ∧ ‖u‖ ≤ B*‖f‖ := by
    let y := F.coefficient f
    have hPos : 0 < 2*Real.pi := by positivity
    have hY : Summable (fun k ↦ ‖y k‖^2) := by
      have hl := ((F.parseval f).summable.mul_left (2*Real.pi)⁻¹)
      simpa only [← mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul] using hl
    obtain ⟨res,hRes,_⟩ := hInv y (hReal f) hY
    obtain ⟨hh,hh₀,hhNorm⟩ := prescribedGaugeRealization E C.conj a res.1
      (fun k ↦ by rw [hRes.1,hConj]) (by rw [← hA]; exact hRes.2.1) hRes.2.2.2.1
    let u : X × ℝ × ℝ := (hh,res.2)
    refine ⟨u,F.injective (funext (fun k ↦ ?_)),?_⟩
    · have hDec : decoded hh = res.1 := funext hh₀
      rw [hAction]
      change augmentedFourierApply c (decoded hh) res.2.1 res.2.2 k = y k
      rw [hDec]
      exact hRes.2.2.1 k
    · have hNorm : ‖u‖ = augmentedPeriodicNorm res.1 res.2.1 res.2.2 := by
        simp only [u,Prod.norm_def,hhNorm,augmentedPeriodicNorm,Real.norm_eq_abs]
      have hRange : (2*Real.pi)*∑' k, ‖y k‖^2 = ‖f‖^2 :=
        (hY.hasSum.mul_left (2*Real.pi)).unique (F.parseval f)
      rw [hNorm]
      simpa only [hRange,Real.sqrt_sq (norm_nonneg f)] using hRes.2.2.2.2
  letI : CompleteSpace X := (periodicFirstModeComplete E C.conj a).2
  let S₀ : Type := X × ℝ × ℝ
  let NS₀ : NormedSpace ℝ S₀ := Prod.normedSpace (E := X) (F := ℝ × ℝ)
  let NY : NormedSpace ℝ Y := inferInstanceAs (NormedSpace ℝ (PrescribedStateL2 Z))
  refine @inverseOfLinearSolutions S₀ Y _ NS₀ _ _ NY _ D _
    (zpow_pos (by norm_num) _).le hInjective (fun f ↦ ?_)
  obtain ⟨u,hu,hNorm⟩ := hSurj f
  exact ⟨u,hu,hNorm.trans (mul_le_mul_of_nonneg_right hB.le (norm_nonneg f))⟩

end ForsytheCG
