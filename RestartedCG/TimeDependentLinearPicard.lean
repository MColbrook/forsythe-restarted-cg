module

public import RestartedCG.TimeDependentLinearPicardStatement

@[expose] public section


namespace ForsytheCG

open ProofProject Set Filter MeasureTheory intervalIntegral

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def curveAction (A : C(UnitTime, E →L[ℝ] E)) :
    C(UnitTime, E) →L[ℝ] C(UnitTime, E) := by
  let op (x : C(UnitTime, E)) : C(UnitTime, E) :=
    ⟨fun t ↦ A t (x t),
      isBoundedBilinearMap_apply.continuous.comp (A.continuous.prodMk x.continuous)⟩
  let Q : C(UnitTime, E) →ₗ[ℝ] C(UnitTime, E) :=
    { toFun := op
      map_add' := by
        intro x y
        ext t
        change A t (x t + y t) = A t (x t) + A t (y t)
        exact map_add _ _ _
      map_smul' := by
        intro a x
        ext t
        change A t (a • x t) = a • A t (x t)
        exact map_smul _ _ _ }
  refine Q.mkContinuous ‖A‖ fun x ↦ (ContinuousMap.norm_le (f := op x)
    (mul_nonneg (norm_nonneg A) (norm_nonneg x))).2 fun t ↦ ?_
  change ‖A t (x t)‖ ≤ ‖A‖ * ‖x‖
  exact ((A t).le_opNorm (x t)).trans
    (mul_le_mul (ContinuousMap.norm_coe_le_norm A t) (ContinuousMap.norm_coe_le_norm x t)
      (norm_nonneg _) (norm_nonneg A))

private def timeVolterra (A : C(UnitTime, E →L[ℝ] E)) :
    C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
  continuousCurvePrimitive.comp (curveAction A)

private theorem timeVolterra_apply (A : C(UnitTime, E →L[ℝ] E))
    (x : C(UnitTime, E)) (t : UnitTime) :
    timeVolterra A x t =
      ∫ u in (0 : ℝ)..t.1, (extendUnitCurve A u) (extendUnitCurve x u) := by
  rw [timeVolterra, ContinuousLinearMap.comp_apply, continuousCurvePrimitive_apply]
  rfl


/-- Adapted from the constant-coefficient factorial estimate in
ProofProject.ContinuousCurveVolterraResolvent. -/
private theorem timeVolterra_pow_apply_le (A : C(UnitTime, E →L[ℝ] E))
    (n : ℕ) (x : C(UnitTime, E)) (t : UnitTime) :
    ‖((timeVolterra A) ^ n) x t‖ ≤
      (‖A‖ ^ n * t.1 ^ n / (Nat.factorial n : ℝ)) * ‖x‖ := by
  induction n generalizing t with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul]
    exact ContinuousMap.norm_coe_le_norm x t
  | succ n ih =>
    rw [pow_succ']
    simp only [mul_apply_eq_comp, timeVolterra_apply]
    let g (u : ℝ) := ‖A‖ ^ (n + 1) * u ^ n / (Nat.factorial n : ℝ) * ‖x‖
    have hbound : ∀ᵐ u ∂volume, u ∈ Ioc (0 : ℝ) t.1 →
        ‖(extendUnitCurve A u) (extendUnitCurve ((timeVolterra A ^ n) x) u)‖ ≤ g u := by
      filter_upwards [] with u hu
      have huUnit : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans t.2.2⟩
      let ut : UnitTime := ⟨u, huUnit⟩
      have hProj : unitTimeProj u = ut := by
        unfold unitTimeProj ut
        exact Set.projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) huUnit
      simp only [extendUnitCurve, hProj]
      calc
        ‖A ut (((timeVolterra A) ^ n) x ut)‖ ≤ ‖A ut‖ * ‖((timeVolterra A) ^ n) x ut‖ :=
          (A ut).le_opNorm _
        _ ≤ ‖A‖ * ((‖A‖ ^ n * u ^ n / (Nat.factorial n : ℝ)) * ‖x‖) :=
          mul_le_mul (ContinuousMap.norm_coe_le_norm A ut) (ih ut)
            (norm_nonneg _) (norm_nonneg A)
        _ = g u := by dsimp [g]; rw [pow_succ']; ring
    have hg : IntervalIntegrable g volume 0 t.1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    calc
      ‖∫ u in (0 : ℝ)..t.1, (extendUnitCurve A u)
        (extendUnitCurve ((timeVolterra A ^ n) x) u)‖ ≤
          ∫ u in (0 : ℝ)..t.1, g u :=
        intervalIntegral.norm_integral_le_of_norm_le t.2.1 hbound hg
      _ = (‖A‖ ^ (n + 1) * t.1 ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * ‖x‖ := by
        dsimp [g]
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
          intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
        ring

private theorem timeVolterra_pow_le (A : C(UnitTime, E →L[ℝ] E)) (n : ℕ) :
    ‖timeVolterra A ^ n‖ ≤ ‖A‖ ^ n / (Nat.factorial n : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (ContinuousMap.norm_le (f := ((timeVolterra A) ^ n) x)
    (mul_nonneg (by positivity) (norm_nonneg x))).2 fun t ↦ ?_
  refine (timeVolterra_pow_apply_le A n x t).trans ?_
  have ht : t.1 ^ n ≤ 1 := pow_le_one₀ t.2.1 t.2.2
  have hnum : ‖A‖ ^ n * t.1 ^ n ≤ ‖A‖ ^ n := by
    simpa using mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg A) n)
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < Nat.factorial n)).2 hnum)
    (norm_nonneg x)

private theorem isUnit_one_sub_timeVolterra (A : C(UnitTime, E →L[ℝ] E)) :
    IsUnit (1 - timeVolterra A) := by
  let V := timeVolterra A
  obtain ⟨N, hN⟩ :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop ‖A‖).eventually
      (gt_mem_nhds zero_lt_one) |>.exists
  have hsmall : ‖V ^ N‖ < 1 := (timeVolterra_pow_le A N).trans_lt hN
  have hunit : IsUnit (1 - V ^ N) :=
    isUnit_one_sub_of_norm_lt_one (R := C(UnitTime, E) →L[ℝ] C(UnitTime, E)) (x := V ^ N) hsmall
  let R := ∑ j ∈ Finset.range N, V ^ j
  have hleft : (1 - V) * R = 1 - V ^ N := mul_neg_geom_sum V N
  have hright : R * (1 - V) = 1 - V ^ N := geom_sum_mul_neg V N
  have hcomm : Commute (1 - V) R := hleft.trans hright.symm
  exact (hcomm.isUnit_mul_iff.mp (hleft.symm ▸ hunit)).1

theorem timeDependentLinearPicard : TimeDependentLinearPicard := by
  intro E _ _ _ A x₀
  let c := ContinuousMap.const UnitTime x₀
  obtain ⟨u, hu⟩ := isUnit_one_sub_timeVolterra A
  let x := (↑u⁻¹ : C(UnitTime, E) →L[ℝ] C(UnitTime, E)) c
  have hx : (1 - timeVolterra A) x = c := by
    rw [← hu]
    change (u.val * u.inv) c = c
    rw [u.val_inv, one_apply_eq_self]
  refine ⟨x, ?_, ?_⟩
  · intro t
    have h := congrArg (fun v : C(UnitTime, E) ↦ v t) hx
    change x t - timeVolterra A x t = x₀ at h
    rw [timeVolterra_apply] at h
    exact sub_eq_iff_eq_add.mp h
  · intro y hy
    have h' : (1 - timeVolterra A) y = c := by
      ext t
      change y t - timeVolterra A y t = x₀
      rw [timeVolterra_apply]
      exact sub_eq_iff_eq_add.2 (hy t)
    rw [← hu] at h'
    change u.val y = c at h'
    change y = u.inv c
    rw [← h']
    change y = (u.inv * u.val) y
    rw [u.inv_val, one_apply_eq_self]

end

end ForsytheCG
