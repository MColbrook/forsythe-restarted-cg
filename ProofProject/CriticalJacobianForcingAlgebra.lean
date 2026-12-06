module

public import ProofProject.CriticalJacobianNormalizedForcing

@[expose] public section


/-!
# Exact unscaling identities for the critical-Jacobian forcing
-/

namespace ProofProject

noncomputable section

theorem threeHalvesShiftScale_mul_sqrtShiftWeight
    (N n : ℕ) (hN : 1 ≤ N) :
    threeHalvesShiftScale N n * sqrtShiftWeight N n =
      (((N + n : ℕ) : ℝ))⁻¹ := by
  have hm : (((N + n : ℕ) : ℝ)) ≠ 0 := by
    positivity
  have hs : sqrtShiftWeight N n ≠ 0 := sqrtShiftWeight_ne N hN n
  unfold threeHalvesShiftScale sqrtShiftWeight
  field_simp

theorem threeHalvesShiftScale_mul_inv_sqrtShiftWeight
    (N n : ℕ) (hN : 1 ≤ N) :
    threeHalvesShiftScale N n * (sqrtShiftWeight N n)⁻¹ =
      ((((N + n : ℕ) : ℝ)) ^ 2)⁻¹ := by
  have hm : (((N + n : ℕ) : ℝ)) ≠ 0 := by
    positivity
  have hs : sqrtShiftWeight N n ≠ 0 := sqrtShiftWeight_ne N hN n
  unfold threeHalvesShiftScale sqrtShiftWeight at *
  field_simp
  exact (Real.sq_sqrt
    (show 0 ≤ (((N + n : ℕ) : ℝ)) by positivity)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restoring the common three-halves scale gives exactly a first-order
linear perturbation plus a second-order nonlinear remainder. -/
theorem threeHalvesShiftScale_smul_criticalJacobianNormalizedForcing
    (N n : ℕ) (hN : 1 ≤ N)
    (linearPerturbation : ℕ → E →L[ℝ] E)
    (quadratic remainder : ℕ → E → E) (error : E) :
    threeHalvesShiftScale N n •
        criticalJacobianNormalizedForcing N linearPerturbation
          quadratic remainder n (sqrtShiftWeight N n • error) =
      (((N + n : ℕ) : ℝ))⁻¹ • linearPerturbation n error +
        ((((N + n : ℕ) : ℝ)) ^ 2)⁻¹ •
          (quadratic n (sqrtShiftWeight N n • error) +
            remainder n (sqrtShiftWeight N n • error)) := by
  rw [criticalJacobianNormalizedForcing, smul_add,
    map_smul, smul_smul, smul_smul,
    threeHalvesShiftScale_mul_sqrtShiftWeight N n hN,
    threeHalvesShiftScale_mul_inv_sqrtShiftWeight N n hN]

/-- Equivalent expanded recurrence, convenient when matching a Taylor
formula for the original nonautonomous map. -/
theorem criticalJacobianNormalizedRecurrence_iff
    (N : ℕ) (hN : 1 ≤ N) (step : ℕ → E → E)
    (linearPerturbation : ℕ → E →L[ℝ] E)
    (quadratic remainder : ℕ → E → E) (error : ℕ → E) :
    (∀ n, error (n + 1) = step n (error n) +
      threeHalvesShiftScale N n •
        criticalJacobianNormalizedForcing N linearPerturbation
          quadratic remainder n (sqrtShiftWeight N n • error n)) ↔
    (∀ n, error (n + 1) = step n (error n) +
      (((N + n : ℕ) : ℝ))⁻¹ • linearPerturbation n (error n) +
        ((((N + n : ℕ) : ℝ)) ^ 2)⁻¹ •
          (quadratic n (sqrtShiftWeight N n • error n) +
            remainder n (sqrtShiftWeight N n • error n))) := by
  constructor <;> intro h n
  · rw [h n,
      threeHalvesShiftScale_smul_criticalJacobianNormalizedForcing
        N n hN linearPerturbation quadratic remainder]
    abel
  · rw [h n]
    rw [threeHalvesShiftScale_smul_criticalJacobianNormalizedForcing
      N n hN linearPerturbation quadratic remainder]
    abel

end

end ProofProject
