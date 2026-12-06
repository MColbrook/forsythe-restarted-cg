module

public import ProofProject.PeriodicEulerShadowForcing

@[expose] public section


/-!
# Dimension-independent bounds for harmonic Euler shadow forcing

These estimates contain only the index arithmetic of the shadowing construction. Taylor bounds,
the periodic-orbit Euler defect, and the exact-map remainder estimate remain
explicit inputs, so the lemmas apply uniformly to every retained restart
length.
-/

namespace ProofProject

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem periodicEulerShadowLinearPerturbation_norm_le
    (G : E → E) (J : E →L[ℝ] E)
    (gamma : ℝ → E) (phase : ℝ) (N n : ℕ) (hN : 1 ≤ N)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hderiv :
      ‖fderiv ℝ G (periodicEulerShadowReference gamma phase N n) - J‖ ≤
        epsilon) :
    ‖periodicEulerShadowLinearPerturbation G J gamma phase N n‖ ≤
      epsilon := by
  have hk : (0 : ℝ) ≤ ((N + n : ℕ) : ℝ) := by positivity
  have hm : (0 : ℝ) < ((N + n + 1 : ℕ) : ℝ) := by positivity
  have hratio : ((N + n : ℕ) : ℝ) /
      ((N + n + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm).2
    norm_num
  rw [periodicEulerShadowLinearPerturbation, norm_smul,
    Real.norm_of_nonneg (div_nonneg hk hm.le)]
  calc
    ((N + n : ℕ) : ℝ) / ((N + n + 1 : ℕ) : ℝ) *
          ‖fderiv ℝ G (periodicEulerShadowReference gamma phase N n) - J‖ ≤
        ((N + n : ℕ) : ℝ) / ((N + n + 1 : ℕ) : ℝ) * epsilon :=
      mul_le_mul_of_nonneg_left hderiv (div_nonneg hk hm.le)
    _ ≤ 1 * epsilon := mul_le_mul_of_nonneg_right hratio hepsilon
    _ = epsilon := one_mul _

private theorem periodicEuler_scaled_quadratic_coefficient
    (N n : ℕ) (hN : 1 ≤ N) (C a : ℝ) :
    ((((N + n : ℕ) : ℝ) ^ 2) / ((N + n + 1 : ℕ) : ℝ)) *
        (C * (((sqrtShiftWeight N n)⁻¹ * a) ^ 2)) =
      (((N + n : ℕ) : ℝ) / ((N + n + 1 : ℕ) : ℝ)) *
        (C * a ^ 2) := by
  have hs : sqrtShiftWeight N n ≠ 0 := sqrtShiftWeight_ne N hN n
  have hsquare := sqrtShiftWeight_sq N n
  rw [← hsquare]
  field_simp [hs]

theorem periodicEulerShadowQuadratic_norm_le_of_raw
    (G : E → E) (gamma : ℝ → E) (phase : ℝ)
    (N n : ℕ) (hN : 1 ≤ N) (C : ℝ) (hC : 0 ≤ C) (x : E)
    (hraw :
      ‖stateQuadraticRemainder G
          (periodicEulerShadowReference gamma phase N n)
          ((sqrtShiftWeight N n)⁻¹ • x)‖ ≤
        C * ‖(sqrtShiftWeight N n)⁻¹ • x‖ ^ 2) :
    ‖periodicEulerShadowQuadratic G gamma phase N n x‖ ≤
      C * ‖x‖ ^ 2 := by
  let s := sqrtShiftWeight N n
  have hs : 0 < s := sqrtShiftWeight_pos N n hN
  have hk : (0 : ℝ) ≤ ((N + n : ℕ) : ℝ) := by positivity
  have hm : (0 : ℝ) < ((N + n + 1 : ℕ) : ℝ) := by positivity
  have hscaledNorm : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hratio : ((N + n : ℕ) : ℝ) /
      ((N + n + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm).2
    norm_num
  rw [periodicEulerShadowQuadratic, norm_smul,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hm.le)]
  calc
    (((N + n : ℕ) : ℝ) ^ 2 / ((N + n + 1 : ℕ) : ℝ)) *
          ‖stateQuadraticRemainder G
            (periodicEulerShadowReference gamma phase N n) (s⁻¹ • x)‖ ≤
        (((N + n : ℕ) : ℝ) ^ 2 / ((N + n + 1 : ℕ) : ℝ)) *
          (C * ‖s⁻¹ • x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hraw (div_nonneg (sq_nonneg _) hm.le)
    _ = (((N + n : ℕ) : ℝ) / ((N + n + 1 : ℕ) : ℝ)) *
          (C * ‖x‖ ^ 2) := by
      rw [hscaledNorm]
      exact periodicEuler_scaled_quadratic_coefficient N n hN C ‖x‖
    _ ≤ 1 * (C * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hratio (mul_nonneg hC (sq_nonneg _))
    _ = C * ‖x‖ ^ 2 := one_mul _

theorem periodicEulerShadowQuadratic_dist_le_of_raw
    (G : E → E) (gamma : ℝ → E) (phase : ℝ)
    (N n : ℕ) (hN : 1 ≤ N) (C : ℝ) (hC : 0 ≤ C) (x y : E)
    (hraw :
      dist
          (stateQuadraticRemainder G
            (periodicEulerShadowReference gamma phase N n)
            ((sqrtShiftWeight N n)⁻¹ • x))
          (stateQuadraticRemainder G
            (periodicEulerShadowReference gamma phase N n)
            ((sqrtShiftWeight N n)⁻¹ • y)) ≤
        C * (‖(sqrtShiftWeight N n)⁻¹ • x‖ +
          ‖(sqrtShiftWeight N n)⁻¹ • y‖) *
            dist ((sqrtShiftWeight N n)⁻¹ • x)
              ((sqrtShiftWeight N n)⁻¹ • y)) :
    dist (periodicEulerShadowQuadratic G gamma phase N n x)
        (periodicEulerShadowQuadratic G gamma phase N n y) ≤
      C * (‖x‖ + ‖y‖) * dist x y := by
  let s := sqrtShiftWeight N n
  have hs : 0 < s := sqrtShiftWeight_pos N n hN
  have hm : (0 : ℝ) < ((N + n + 1 : ℕ) : ℝ) := by positivity
  have hxnorm : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hynorm : ‖s⁻¹ • y‖ = s⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hdistscale : dist (s⁻¹ • x) (s⁻¹ • y) =
      s⁻¹ * dist x y := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hratio : ((N + n : ℕ) : ℝ) /
      ((N + n + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm).2
    norm_num
  simp only [periodicEulerShadowQuadratic]
  rw [dist_smul₀, Real.norm_of_nonneg
    (div_nonneg (sq_nonneg _) hm.le)]
  calc
    (((N + n : ℕ) : ℝ) ^ 2 / ((N + n + 1 : ℕ) : ℝ)) *
        dist
          (stateQuadraticRemainder G
            (periodicEulerShadowReference gamma phase N n) (s⁻¹ • x))
          (stateQuadraticRemainder G
            (periodicEulerShadowReference gamma phase N n) (s⁻¹ • y)) ≤
      (((N + n : ℕ) : ℝ) ^ 2 / ((N + n + 1 : ℕ) : ℝ)) *
        (C * (‖s⁻¹ • x‖ + ‖s⁻¹ • y‖) *
          dist (s⁻¹ • x) (s⁻¹ • y)) :=
      mul_le_mul_of_nonneg_left hraw (div_nonneg (sq_nonneg _) hm.le)
    _ = (((N + n : ℕ) : ℝ) / ((N + n + 1 : ℕ) : ℝ)) *
        (C * (‖x‖ + ‖y‖) * dist x y) := by
      rw [hxnorm, hynorm, hdistscale]
      have hsquare := sqrtShiftWeight_sq N n
      have hs0 : s ≠ 0 := hs.ne'
      rw [← hsquare]
      field_simp [hs0]
      simp only [s]
      ring
    _ ≤ 1 * (C * (‖x‖ + ‖y‖) * dist x y) :=
      mul_le_mul_of_nonneg_right hratio
        (mul_nonneg (mul_nonneg hC
          (add_nonneg (norm_nonneg _) (norm_nonneg _))) dist_nonneg)
    _ = C * (‖x‖ + ‖y‖) * dist x y := one_mul _

theorem periodicEulerShadowReference_eulerDefect_norm_le
    (G : E → E) (gamma : ℝ → E) (phase : ℝ)
    (N n : ℕ) (C : ℝ)
    (hEuler : ∀ t h : ℝ,
      ‖gamma (t + h) - gamma t - h • G (gamma t)‖ ≤ C * h ^ 2) :
    ‖periodicEulerShadowReference gamma phase N n +
          (((N + n + 1 : ℕ) : ℝ))⁻¹ •
            G (periodicEulerShadowReference gamma phase N n) -
        periodicEulerShadowReference gamma phase N (n + 1)‖ ≤
      C * ((((N + n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
  let t := harmonicMeshTime N n + phase
  let m : ℝ := ((N + n + 1 : ℕ) : ℝ)
  have hnext : periodicEulerShadowReference gamma phase N (n + 1) =
      gamma (t + m⁻¹) := by
    unfold periodicEulerShadowReference t m
    rw [harmonicMeshTime_succ]
    apply congrArg gamma
    push_cast
    ring
  have href : periodicEulerShadowReference gamma phase N n = gamma t := rfl
  rw [hnext, href]
  have hneg : gamma t + m⁻¹ • G (gamma t) - gamma (t + m⁻¹) =
      -(gamma (t + m⁻¹) - gamma t - m⁻¹ • G (gamma t)) := by
    abel
  rw [hneg, norm_neg]
  exact hEuler t m⁻¹

private theorem periodicEuler_index_ratio_sq_le_one (N n : ℕ) :
    ((N + n : ℕ) : ℝ) ^ 2 /
        ((N + n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
  have hm : (0 : ℝ) < ((N + n + 1 : ℕ) : ℝ) := by positivity
  have hratio : ((N + n : ℕ) : ℝ) /
      ((N + n + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm).2
    norm_num
  have hratio0 : 0 ≤ ((N + n : ℕ) : ℝ) /
      ((N + n + 1 : ℕ) : ℝ) := by positivity
  rw [← div_pow]
  nlinarith [sq_nonneg (((N + n : ℕ) : ℝ) /
    ((N + n + 1 : ℕ) : ℝ))]

theorem periodicEulerShadowRemainder_norm_le
    (G : E → E) (remainder : ℕ → E → E)
    (gamma : ℝ → E) (phase : ℝ) (N n : ℕ) (x : E)
    (eulerConstant remainderBound : ℝ)
    (heulerConstant : 0 ≤ eulerConstant)
    (hremainderBound : 0 ≤ remainderBound)
    (hEuler : ∀ t h : ℝ,
      ‖gamma (t + h) - gamma t - h • G (gamma t)‖ ≤
        eulerConstant * h ^ 2)
    (hRemainder :
      ‖remainder (N + n + 1)
        (periodicEulerShadowReference gamma phase N n +
          (sqrtShiftWeight N n)⁻¹ • x)‖ ≤ remainderBound) :
    ‖periodicEulerShadowRemainder G remainder gamma phase N n x‖ ≤
      eulerConstant + remainderBound := by
  let k : ℝ := ((N + n : ℕ) : ℝ)
  let m : ℝ := ((N + n + 1 : ℕ) : ℝ)
  let drift := periodicEulerShadowReference gamma phase N n +
    m⁻¹ • G (periodicEulerShadowReference gamma phase N n) -
      periodicEulerShadowReference gamma phase N (n + 1)
  let remValue := remainder (N + n + 1)
    (periodicEulerShadowReference gamma phase N n +
      (sqrtShiftWeight N n)⁻¹ • x)
  have hratio := periodicEuler_index_ratio_sq_le_one N n
  have hdrift : ‖drift‖ ≤ eulerConstant * (m⁻¹) ^ 2 :=
    periodicEulerShadowReference_eulerDefect_norm_le
      G gamma phase N n eulerConstant hEuler
  have hfirst : ‖k ^ 2 • drift‖ ≤ eulerConstant := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg k)]
    calc
      k ^ 2 * ‖drift‖ ≤ k ^ 2 * (eulerConstant * (m⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left hdrift (sq_nonneg k)
      _ = (k ^ 2 / m ^ 2) * eulerConstant := by
        have hm : m ≠ 0 := by dsimp [m]; positivity
        field_simp [hm]
      _ ≤ 1 * eulerConstant :=
        mul_le_mul_of_nonneg_right (by simpa only [k, m] using hratio)
          heulerConstant
      _ = eulerConstant := one_mul _
  have hsecond : ‖(k ^ 2 / m ^ 2) • remValue‖ ≤ remainderBound := by
    rw [norm_smul, Real.norm_of_nonneg
      (div_nonneg (sq_nonneg k) (sq_nonneg m))]
    calc
      (k ^ 2 / m ^ 2) * ‖remValue‖ ≤
          (k ^ 2 / m ^ 2) * remainderBound :=
        mul_le_mul_of_nonneg_left (by simpa only [remValue] using hRemainder)
          (div_nonneg (sq_nonneg k) (sq_nonneg m))
      _ ≤ 1 * remainderBound :=
        mul_le_mul_of_nonneg_right (by simpa only [k, m] using hratio)
          hremainderBound
      _ = remainderBound := one_mul _
  change ‖k ^ 2 • drift + (k ^ 2 / m ^ 2) • remValue‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

theorem periodicEulerShadowRemainder_dist_le
    (G : E → E) (remainder : ℕ → E → E)
    (gamma : ℝ → E) (phase : ℝ) (N n : ℕ) (x y : E)
    (C : ℝ) (hC : 0 ≤ C)
    (hRemainder :
      dist
          (remainder (N + n + 1)
            (periodicEulerShadowReference gamma phase N n +
              (sqrtShiftWeight N n)⁻¹ • x))
          (remainder (N + n + 1)
            (periodicEulerShadowReference gamma phase N n +
              (sqrtShiftWeight N n)⁻¹ • y)) ≤
        C * dist x y) :
    dist (periodicEulerShadowRemainder G remainder gamma phase N n x)
        (periodicEulerShadowRemainder G remainder gamma phase N n y) ≤
      C * dist x y := by
  let k : ℝ := ((N + n : ℕ) : ℝ)
  let m : ℝ := ((N + n + 1 : ℕ) : ℝ)
  let drift := periodicEulerShadowReference gamma phase N n +
    m⁻¹ • G (periodicEulerShadowReference gamma phase N n) -
      periodicEulerShadowReference gamma phase N (n + 1)
  let remX := remainder (N + n + 1)
    (periodicEulerShadowReference gamma phase N n +
      (sqrtShiftWeight N n)⁻¹ • x)
  let remY := remainder (N + n + 1)
    (periodicEulerShadowReference gamma phase N n +
      (sqrtShiftWeight N n)⁻¹ • y)
  have hratio := periodicEuler_index_ratio_sq_le_one N n
  have hcoef : 0 ≤ k ^ 2 / m ^ 2 := by positivity
  change dist (k ^ 2 • drift + (k ^ 2 / m ^ 2) • remX)
      (k ^ 2 • drift + (k ^ 2 / m ^ 2) • remY) ≤ _
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hcoef]
  calc
    (k ^ 2 / m ^ 2) * dist remX remY ≤
        (k ^ 2 / m ^ 2) * (C * dist x y) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [remX, remY] using hRemainder) hcoef
    _ ≤ 1 * (C * dist x y) :=
      mul_le_mul_of_nonneg_right (by simpa only [k, m] using hratio)
        (mul_nonneg hC dist_nonneg)
    _ = C * dist x y := one_mul _

end

end ProofProject
