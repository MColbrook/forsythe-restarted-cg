module

public import ProofProject.ContinuousCurveVolterra
public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section


/-!
# The Volterra resolvent at arbitrary finite time

The crude short-step estimate `‖h V_A‖ < 1` is unnecessary.  Iterated
Volterra integration gains a factorial, so the geometric resolvent series
converges for every real step length.  This removes all time subdivision
from the later finite-dimensional shooting argument.
-/

namespace ProofProject

noncomputable section

open Set Filter MeasureTheory intervalIntegral

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Pointwise factorial estimate for powers of the Volterra operator. -/
theorem norm_continuousCurveVolterra_pow_apply_le
    (A : E →L[ℝ] E) (n : ℕ) (x : C(UnitTime, E)) (t : UnitTime) :
    ‖((continuousCurveVolterra A) ^ n) x t‖ ≤
      (‖A‖ ^ n * t.1 ^ n / (Nat.factorial n : ℝ)) * ‖x‖ := by
  induction n generalizing t with
  | zero =>
      simp only [pow_zero, ContinuousLinearMap.one_apply, norm_nonneg,
        Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact ContinuousMap.norm_coe_le_norm x t
  | succ n ih =>
      rw [pow_succ']
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        continuousCurveVolterra_apply]
      let g : ℝ → ℝ := fun u ↦
        ‖A‖ ^ (n + 1) * u ^ n / (Nat.factorial n : ℝ) * ‖x‖
      have hbound : ∀ᵐ u ∂volume,
          u ∈ Ioc (0 : ℝ) t.1 →
            ‖A (extendUnitCurve (((continuousCurveVolterra A) ^ n) x) u)‖ ≤
              g u := by
        filter_upwards [] with u hu
        have huUnit : u ∈ Icc (0 : ℝ) 1 :=
          ⟨hu.1.le, hu.2.trans t.2.2⟩
        have hi := ih (t := ⟨u, huUnit⟩)
        have hext :
            extendUnitCurve (((continuousCurveVolterra A) ^ n) x) u =
              ((continuousCurveVolterra A) ^ n) x ⟨u, huUnit⟩ := by
          simp [extendUnitCurve, unitTimeProj,
            Set.projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) huUnit]
        rw [hext]
        calc
          ‖A (((continuousCurveVolterra A) ^ n) x ⟨u, huUnit⟩)‖ ≤
              ‖A‖ * ‖((continuousCurveVolterra A) ^ n) x ⟨u, huUnit⟩‖ :=
            A.le_opNorm _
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
              A (extendUnitCurve (((continuousCurveVolterra A) ^ n) x) u)‖ ≤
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
theorem norm_continuousCurveVolterra_pow_le
    (A : E →L[ℝ] E) (n : ℕ) :
    ‖(continuousCurveVolterra A) ^ n‖ ≤
      ‖A‖ ^ n / (Nat.factorial n : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖((continuousCurveVolterra A) ^ n) x‖ ≤
    (‖A‖ ^ n / (Nat.factorial n : ℝ)) * ‖x‖
  refine (ContinuousMap.norm_le
    (f := ((continuousCurveVolterra A) ^ n) x)
    (mul_nonneg (by positivity) (norm_nonneg x))).2 ?_
  intro t
  calc
    ‖((continuousCurveVolterra A) ^ n) x t‖ ≤
        (‖A‖ ^ n * t.1 ^ n / (Nat.factorial n : ℝ)) * ‖x‖ :=
      norm_continuousCurveVolterra_pow_apply_le A n x t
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
theorem smul_continuousCurveVolterra
    (A : E →L[ℝ] E) (h : ℝ) :
    h • continuousCurveVolterra A = continuousCurveVolterra (h • A) := by
  ext x t
  change h • (∫ u in (0 : ℝ)..t.1, A (extendUnitCurve x u)) =
    ∫ u in (0 : ℝ)..t.1, h • A (extendUnitCurve x u)
  rw [← intervalIntegral.integral_smul]

/-- Factorial operator-norm bound for a scalar multiple of a Volterra
operator. -/
theorem norm_pow_smul_continuousCurveVolterra_le
    (A : E →L[ℝ] E) (h : ℝ) (n : ℕ) :
    ‖(h • continuousCurveVolterra A) ^ n‖ ≤
      (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ) := by
  calc
    ‖(h • continuousCurveVolterra A) ^ n‖ =
        ‖(continuousCurveVolterra (h • A)) ^ n‖ := by
      rw [smul_continuousCurveVolterra]
    _ ≤ ‖h • A‖ ^ n / (Nat.factorial n : ℝ) :=
      norm_continuousCurveVolterra_pow_le (h • A) n
    _ = (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]

/-- Every scalar multiple of a Volterra operator has summable powers. -/
theorem summable_pow_smul_continuousCurveVolterra
    (A : E →L[ℝ] E) (h : ℝ) :
    Summable (fun n : ℕ ↦ (h • continuousCurveVolterra A) ^ n) := by
  have hbound : ∀ n : ℕ,
      ‖(h • continuousCurveVolterra A) ^ n‖ ≤
        (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ) := by
    exact norm_pow_smul_continuousCurveVolterra_le A h
  exact Summable.of_norm_bounded
    (f := fun n : ℕ ↦ (h • continuousCurveVolterra A) ^ n)
    (g := fun n : ℕ ↦ (|h| * ‖A‖) ^ n / (Nat.factorial n : ℝ))
    (Real.summable_pow_div_factorial (|h| * ‖A‖)) hbound

/-- The linearized Picard equation is invertible for every finite step
length. -/
theorem one_sub_smul_continuousCurveVolterra_isInvertible
    (A : E →L[ℝ] E) (h : ℝ) :
    (1 - h • continuousCurveVolterra A).IsInvertible := by
  let T : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
    h • continuousCurveVolterra A
  change (1 - T).IsInvertible
  obtain ⟨N, hN⟩ :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (|h| * ‖A‖)).eventually
      (gt_mem_nhds zero_lt_one) |>.exists
  have hsmall : ‖T ^ N‖ < 1 := by
    exact (show ‖(h • continuousCurveVolterra A) ^ N‖ < 1 from
      (norm_pow_smul_continuousCurveVolterra_le A h N).trans_lt hN)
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

end

end ProofProject
