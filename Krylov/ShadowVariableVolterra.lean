module
public import ProofProject.ShortStepPicard
public import ProofProject.ContinuousCurveVolterraResolvent

/-! The variable-coefficient Volterra resolvent on a compact time interval.
The factorial estimate and Neumann argument follow the authors' constant-
coefficient proof in ProofProject.ContinuousCurveVolterraResolvent. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.VariableVolterra
open ProofProject Set Filter MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev volterra (B : C(UnitTime,E →L[ℝ] E)) :=
  continuousCurvePrimitive.comp (continuousMapPointwiseLinear B)

theorem volterra_apply (B : C(UnitTime,E →L[ℝ] E)) (x : C(UnitTime,E)) (t : UnitTime) :
    volterra B x t = ∫ u in (0:ℝ)..t.val, B (unitTimeProj u) (extendUnitCurve x u) := rfl

/-- Pointwise factorial estimate for powers of the Volterra operator. -/
theorem power_pointwise
    (A : C(UnitTime, E →L[ℝ] E)) (n : ℕ) (x : C(UnitTime, E)) (t : UnitTime) :
    ‖((volterra A) ^ n) x t‖ ≤
      (‖A‖ ^ n * t.1 ^ n / (Nat.factorial n : ℝ)) * ‖x‖ := by
  induction n generalizing t with
  | zero =>
      simp only [pow_zero, one_apply_eq_self, norm_nonneg,
        Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact ContinuousMap.norm_coe_le_norm x t
  | succ n ih =>
      rw [pow_succ']
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        volterra_apply]
      let g : ℝ → ℝ := fun u ↦
        ‖A‖ ^ (n + 1) * u ^ n / (Nat.factorial n : ℝ) * ‖x‖
      have hbound : ∀ᵐ u ∂volume,
          u ∈ Ioc (0 : ℝ) t.1 →
            ‖A (unitTimeProj u) (extendUnitCurve (((volterra A) ^ n) x) u)‖ ≤
              g u := by
        filter_upwards [] with u hu
        have huUnit : u ∈ Icc (0 : ℝ) 1 :=
          ⟨hu.1.le, hu.2.trans t.2.2⟩
        have hi := ih (t := ⟨u, huUnit⟩)
        have hext :
            extendUnitCurve (((volterra A) ^ n) x) u =
              ((volterra A) ^ n) x ⟨u, huUnit⟩ := by
          simp [extendUnitCurve, unitTimeProj,
            Set.projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) huUnit]
        rw [hext]
        calc
          ‖A (unitTimeProj u) (((volterra A) ^ n) x ⟨u, huUnit⟩)‖ ≤
              ‖A‖ * ‖((volterra A) ^ n) x ⟨u, huUnit⟩‖ :=
            ((A (unitTimeProj u)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
          _ ≤ ‖A‖ * ((‖A‖ ^ n * u ^ n /
              (Nat.factorial n : ℝ)) * ‖x‖) := by
            gcongr
          _ = g u := by
            dsimp [g]
            rw [pow_succ']
            ring
      have hg : IntervalIntegrable g volume 0 t.1 := by
        exact (Continuous.intervalIntegrable (by fun_prop) _ _)
      calc
        ‖∫ u in (0 : ℝ)..t.1,
              A (unitTimeProj u) (extendUnitCurve (((volterra A) ^ n) x) u)‖ ≤
            ∫ u in (0 : ℝ)..t.1, g u := by
          exact intervalIntegral.norm_integral_le_of_norm_le t.2.1 hbound hg
        _ = (‖A‖ ^ (n + 1) * t.1 ^ (n + 1) /
              (Nat.factorial (n + 1) : ℝ)) * ‖x‖ := by
          dsimp [g]
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_div,
            intervalIntegral.integral_const_mul,
            integral_pow,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          field_simp
          ring

/-- Operator-norm factorial estimate. -/
theorem power_norm
    (A : C(UnitTime, E →L[ℝ] E)) (n : ℕ) :
    ‖(volterra A) ^ n‖ ≤
      ‖A‖ ^ n / (Nat.factorial n : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖((volterra A) ^ n) x‖ ≤
    (‖A‖ ^ n / (Nat.factorial n : ℝ)) * ‖x‖
  refine (ContinuousMap.norm_le
    (f := ((volterra A) ^ n) x)
    (mul_nonneg (by positivity) (norm_nonneg x))).2 ?_
  intro t
  calc
    ‖((volterra A) ^ n) x t‖ ≤
        (‖A‖ ^ n * t.1 ^ n / (Nat.factorial n : ℝ)) * ‖x‖ :=
      power_pointwise A n x t
    _ ≤ (‖A‖ ^ n / (Nat.factorial n : ℝ)) * ‖x‖ := by
      have ht : t.1 ^ n ≤ 1 := by
        exact pow_le_one₀ t.2.1 t.2.2
      have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
      have hnum : ‖A‖ ^ n * t.1 ^ n ≤ ‖A‖ ^ n := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ‖A‖ ^ n))
      exact mul_le_mul_of_nonneg_right
        ((div_le_div_iff_of_pos_right hfac).2 hnum) (norm_nonneg x)

/-- Scalar multiplication may be moved from the Volterra operator to its
coefficient. -/
theorem smul_volterra
    (A : C(UnitTime, E →L[ℝ] E)) (h : ℝ) :
    h • volterra A = volterra (h • A) := by
  ext x t
  change h • (∫ u in (0 : ℝ)..t.1, A (unitTimeProj u) (extendUnitCurve x u)) =
    ∫ u in (0 : ℝ)..t.1, h • A (unitTimeProj u) (extendUnitCurve x u)
  rw [← intervalIntegral.integral_smul]

/-- Factorial operator-norm bound for a scalar multiple of a Volterra
operator. -/
theorem scaled_power_norm
    (A : C(UnitTime, E →L[ℝ] E)) (h : ℝ) (n : ℕ) :
    ‖(h • volterra A) ^ n‖ ≤
      (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ) := by
  calc
    ‖(h • volterra A) ^ n‖ =
        ‖(volterra (h • A)) ^ n‖ := by
      rw [smul_volterra]
    _ ≤ ‖h • A‖ ^ n / (Nat.factorial n : ℝ) :=
      power_norm (h • A) n
    _ ≤ (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ) := by
      gcongr
      refine (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg h) (norm_nonneg A))).2 ?_
      intro t
      change ‖h • A t‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm A t) (abs_nonneg h)

variable [CompleteSpace E]

/-- Every scalar multiple of a Volterra operator has summable powers. -/
theorem summable_scaled
    (A : C(UnitTime, E →L[ℝ] E)) (h : ℝ) :
    Summable (fun n : ℕ ↦ (h • volterra A) ^ n) := by
  have hbound : ∀ n : ℕ,
      ‖(h • volterra A) ^ n‖ ≤
        (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ) := by
    exact scaled_power_norm A h
  exact Summable.of_norm_bounded
    (f := fun n : ℕ ↦ (h • volterra A) ^ n)
    (g := fun n : ℕ ↦ (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ))
    (Real.summable_pow_div_factorial (|h| * ‖A‖)) hbound

/-- The linearized Picard equation is invertible for every finite step
length. -/
theorem invertible
    (A : C(UnitTime, E →L[ℝ] E)) (h : ℝ) :
    (1 - h • volterra A).IsInvertible := by
  let T : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
    h • volterra A
  change (1 - T).IsInvertible
  obtain ⟨N, hN⟩ :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (|h| * ‖A‖)).eventually
      (gt_mem_nhds zero_lt_one) |>.exists
  have hsmall : ‖T ^ N‖ < 1 := by
    exact (show ‖(h • volterra A) ^ N‖ < 1 from
      (scaled_power_norm A h N).trans_lt hN)
  have hunitPower : IsUnit (1 - T ^ N) :=
    isUnit_one_sub_of_norm_lt_one
      (R := C(UnitTime, E) →L[ℝ] C(UnitTime, E))
      (x := T ^ N) hsmall
  let G : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
    ∑ i ∈ Finset.range N, T ^ i
  have hleft : (1 - T) * G = 1 - T ^ N := by
    simpa only [G] using mul_neg_geom_sum T N
  have hright : G * (1 - T) = 1 - T ^ N := by
    simpa only [G] using geom_sum_mul_neg T N
  have hcomm : Commute (1 - T) G := hleft.trans hright.symm
  have hunit : IsUnit (1 - T) := by
    exact (hcomm.isUnit_mul_iff.mp (hleft.symm ▸ hunitPower)).1
  rcases hunit with ⟨u, hu⟩
  let S : C(UnitTime, E) →L[ℝ] C(UnitTime, E) := u.inv
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := S) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    change (1 - T) (S x) = x
    have hx := congrArg
      (fun L : C(UnitTime, E) →L[ℝ] C(UnitTime, E) ↦ L x) u.val_inv
    simpa only [hu, S, mul_apply_eq_comp, one_apply_eq_self] using hx
  · apply ContinuousLinearMap.ext
    intro x
    change S ((1 - T) x) = x
    have hx := congrArg
      (fun L : C(UnitTime, E) →L[ℝ] C(UnitTime, E) ↦ L x) u.inv_val
    simpa only [hu, S, mul_apply_eq_comp, one_apply_eq_self] using hx

#print axioms invertible
end KrylovAnalysis.VariableVolterra
