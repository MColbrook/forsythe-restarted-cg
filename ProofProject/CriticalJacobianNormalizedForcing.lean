module

public import ProofProject.SquareRootShiftWeight

@[expose] public section


/-!
# The normalized forcing for the constant-critical-Jacobian shadow argument

After writing the physical error as `e n = x n / sqrt (N + n)`, the variation
of the true Jacobian from its critical value has decay `(N+n)^(-3/2)`. The
quadratic and bounded remainder terms gain one additional inverse square-root.
This module gives exactly that decomposition and its ball estimates.
-/

namespace ProofProject

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized forcing after extracting the common `(N+n)^(-3/2)` scale. -/
def criticalJacobianNormalizedForcing
    (N : ℕ) (linearPerturbation : ℕ → E →L[ℝ] E)
    (quadratic remainder : ℕ → E → E) (n : ℕ) (x : E) : E :=
  linearPerturbation n x +
    (sqrtShiftWeight N n)⁻¹ • (quadratic n x + remainder n x)

/-- Uniform ball bound for the normalized forcing.  The Jacobian variation
is not assigned an artificial extra power of `(N+n)`: it contributes the
leading `epsilon * radius` term. -/
theorem norm_criticalJacobianNormalizedForcing_le
    (N : ℕ) (hN : 1 ≤ N)
    (linearPerturbation : ℕ → E →L[ℝ] E)
    (quadratic remainder : ℕ → E → E)
    (epsilon quadraticConstant remainderBound radius : ℝ)
    (hepsilon : 0 ≤ epsilon) (hquadraticConstant : 0 ≤ quadraticConstant)
    (hremainderBound : 0 ≤ remainderBound) (hradius : 0 ≤ radius)
    (hlinear : ∀ n, ‖linearPerturbation n‖ ≤ epsilon)
    (hquadratic : ∀ n x, ‖x‖ ≤ radius →
      ‖quadratic n x‖ ≤ quadraticConstant * ‖x‖ ^ 2)
    (hremainder : ∀ n x, ‖x‖ ≤ radius →
      ‖remainder n x‖ ≤ remainderBound)
    (n : ℕ) (x : E) (hx : ‖x‖ ≤ radius) :
    ‖criticalJacobianNormalizedForcing N linearPerturbation quadratic remainder n x‖ ≤
      epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound) := by
  have hlinearTerm : ‖linearPerturbation n x‖ ≤ epsilon * radius := by
    calc
      ‖linearPerturbation n x‖ ≤ ‖linearPerturbation n‖ * ‖x‖ :=
        (linearPerturbation n).le_opNorm x
      _ ≤ epsilon * radius :=
        mul_le_mul (hlinear n) hx (norm_nonneg x) hepsilon
  have hquadraticTerm :
      ‖quadratic n x‖ ≤ quadraticConstant * radius ^ 2 := by
    calc
      ‖quadratic n x‖ ≤ quadraticConstant * ‖x‖ ^ 2 :=
        hquadratic n x hx
      _ ≤ quadraticConstant * radius ^ 2 := by
        gcongr
  have hinside :
      ‖quadratic n x + remainder n x‖ ≤
        quadraticConstant * radius ^ 2 + remainderBound := by
    calc
      ‖quadratic n x + remainder n x‖ ≤
          ‖quadratic n x‖ + ‖remainder n x‖ := norm_add_le _ _
      _ ≤ quadraticConstant * radius ^ 2 + remainderBound :=
        add_le_add hquadraticTerm (hremainder n x hx)
  have hscale := inv_sqrtShiftWeight_le_inv_sqrt N n hN
  have hscaleNonneg := inv_sqrtShiftWeight_nonneg N n
  have hrootInvNonneg : 0 ≤ (Real.sqrt (N : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [criticalJacobianNormalizedForcing]
  calc
    ‖linearPerturbation n x +
        (sqrtShiftWeight N n)⁻¹ • (quadratic n x + remainder n x)‖ ≤
        ‖linearPerturbation n x‖ +
          ‖(sqrtShiftWeight N n)⁻¹ •
            (quadratic n x + remainder n x)‖ := norm_add_le _ _
    _ ≤ epsilon * radius +
        (sqrtShiftWeight N n)⁻¹ *
          (quadraticConstant * radius ^ 2 + remainderBound) := by
      rw [norm_smul, Real.norm_of_nonneg hscaleNonneg]
      exact add_le_add hlinearTerm
        (mul_le_mul_of_nonneg_left hinside hscaleNonneg)
    _ ≤ epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound) := by
      gcongr

/-- Uniform Lipschitz estimate on the normalized state ball. -/
theorem dist_criticalJacobianNormalizedForcing_le
    (N : ℕ) (hN : 1 ≤ N)
    (linearPerturbation : ℕ → E →L[ℝ] E)
    (quadratic remainder : ℕ → E → E)
    (epsilon quadraticConstant remainderLipschitz radius : ℝ)
    (hepsilon : 0 ≤ epsilon) (hquadraticConstant : 0 ≤ quadraticConstant)
    (hremainderLipschitz : 0 ≤ remainderLipschitz) (hradius : 0 ≤ radius)
    (hlinear : ∀ n, ‖linearPerturbation n‖ ≤ epsilon)
    (hquadratic : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (quadratic n x) (quadratic n y) ≤
        quadraticConstant * (‖x‖ + ‖y‖) * dist x y)
    (hremainder : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (remainder n x) (remainder n y) ≤
        remainderLipschitz * dist x y)
    (n : ℕ) (x y : E) (hx : ‖x‖ ≤ radius) (hy : ‖y‖ ≤ radius) :
    dist
        (criticalJacobianNormalizedForcing N linearPerturbation quadratic remainder n x)
        (criticalJacobianNormalizedForcing N linearPerturbation quadratic remainder n y) ≤
      (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) * dist x y := by
  have hlinearTerm :
      dist (linearPerturbation n x) (linearPerturbation n y) ≤
        epsilon * dist x y := by
    calc
      dist (linearPerturbation n x) (linearPerturbation n y) ≤
          ‖linearPerturbation n‖ * dist x y :=
        (linearPerturbation n).dist_le_opNorm x y
      _ ≤ epsilon * dist x y :=
        mul_le_mul_of_nonneg_right (hlinear n) dist_nonneg
  have hquadraticTerm :
      dist (quadratic n x) (quadratic n y) ≤
        (2 * quadraticConstant * radius) * dist x y := by
    calc
      dist (quadratic n x) (quadratic n y) ≤
          quadraticConstant * (‖x‖ + ‖y‖) * dist x y :=
        hquadratic n x y hx hy
      _ ≤ (quadraticConstant * (2 * radius)) * dist x y := by
        have hxy : ‖x‖ + ‖y‖ ≤ 2 * radius := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxy hquadraticConstant) dist_nonneg
      _ = (2 * quadraticConstant * radius) * dist x y := by ring
  have hinside :
      dist (quadratic n x + remainder n x)
          (quadratic n y + remainder n y) ≤
        (2 * quadraticConstant * radius + remainderLipschitz) * dist x y := by
    calc
      dist (quadratic n x + remainder n x)
          (quadratic n y + remainder n y) ≤
          dist (quadratic n x) (quadratic n y) +
            dist (remainder n x) (remainder n y) := dist_add_add_le _ _ _ _
      _ ≤ (2 * quadraticConstant * radius) * dist x y +
          remainderLipschitz * dist x y :=
        add_le_add hquadraticTerm (hremainder n x y hx hy)
      _ = (2 * quadraticConstant * radius + remainderLipschitz) * dist x y := by
        ring
  have hinsideCoefficient :
      0 ≤ 2 * quadraticConstant * radius + remainderLipschitz := by positivity
  have hscale := inv_sqrtShiftWeight_le_inv_sqrt N n hN
  have hscaleNonneg := inv_sqrtShiftWeight_nonneg N n
  have hrootInvNonneg : 0 ≤ (Real.sqrt (N : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [criticalJacobianNormalizedForcing]
  calc
    dist
        (linearPerturbation n x +
          (sqrtShiftWeight N n)⁻¹ • (quadratic n x + remainder n x))
        (linearPerturbation n y +
          (sqrtShiftWeight N n)⁻¹ • (quadratic n y + remainder n y)) ≤
      dist (linearPerturbation n x) (linearPerturbation n y) +
        dist ((sqrtShiftWeight N n)⁻¹ • (quadratic n x + remainder n x))
          ((sqrtShiftWeight N n)⁻¹ • (quadratic n y + remainder n y)) :=
      dist_add_add_le _ _ _ _
    _ ≤ epsilon * dist x y +
        (sqrtShiftWeight N n)⁻¹ *
          ((2 * quadraticConstant * radius + remainderLipschitz) * dist x y) := by
      rw [dist_smul₀, Real.norm_of_nonneg hscaleNonneg]
      exact add_le_add hlinearTerm
        (mul_le_mul_of_nonneg_left hinside hscaleNonneg)
    _ ≤ epsilon * dist x y + (Real.sqrt (N : ℝ))⁻¹ *
        ((2 * quadraticConstant * radius + remainderLipschitz) * dist x y) := by
      gcongr
    _ = (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) * dist x y := by
      ring

/-- The complete abstract shadow argument at three-halves decay.  All
problem-specific work is reduced to a dichotomy row bound, local Taylor
estimates, and two scalar smallness inequalities. -/
theorem exists_tendsto_zero_orbit_of_criticalJacobianNormalizedForcing
    [CompleteSpace E]
    (D : DiscreteDichotomyEvolution E) (N : ℕ) (hN : 1 ≤ N)
    (rows : ThreeHalvesDichotomyRowBounds D N)
    (linearPerturbation : ℕ → E →L[ℝ] E)
    (quadratic remainder : ℕ → E → E)
    (epsilon quadraticConstant remainderBound remainderLipschitz radius bound : ℝ)
    (hepsilon : 0 ≤ epsilon) (hquadraticConstant : 0 ≤ quadraticConstant)
    (hremainderBound : 0 ≤ remainderBound)
    (hremainderLipschitz : 0 ≤ remainderLipschitz)
    (hradius : 0 ≤ radius) (hbound_nonneg : 0 ≤ bound)
    (hlinear : ∀ n, ‖linearPerturbation n‖ ≤ epsilon)
    (hquadraticBound : ∀ n x, ‖x‖ ≤ radius →
      ‖quadratic n x‖ ≤ quadraticConstant * ‖x‖ ^ 2)
    (hquadraticLipschitz : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (quadratic n x) (quadratic n y) ≤
        quadraticConstant * (‖x‖ + ‖y‖) * dist x y)
    (hremainderBoundOnBall : ∀ n x, ‖x‖ ≤ radius →
      ‖remainder n x‖ ≤ remainderBound)
    (hremainderLipschitzOnBall : ∀ n x y,
      ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (remainder n x) (remainder n y) ≤
        remainderLipschitz * dist x y)
    (L : NNReal)
    (hforcingBound :
      epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound) ≤ bound)
    (hforcingLipschitz :
      epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz) ≤ L)
    (hself : ‖(rows.estimates hN).kernel.operator‖ * bound ≤ radius)
    (hcontract : ‖(rows.estimates hN).kernel.operator‖₊ * L < 1) :
    ∃ error : ℕ → E,
      Filter.Tendsto error Filter.atTop (nhds 0) ∧
        (∀ n, ‖sqrtShiftWeight N n • error n‖ ≤ radius) ∧
        ∀ n, error (n + 1) =
          D.step n (error n) + threeHalvesShiftScale N n •
            criticalJacobianNormalizedForcing N linearPerturbation
              quadratic remainder n (sqrtShiftWeight N n • error n) := by
  apply exists_tendsto_zero_orbit_of_weightedDichotomyGreen'
    (rows.estimates hN) (sqrtShiftWeight_ne N hN)
      (tendsto_sqrtShiftWeight N) radius bound hradius hbound_nonneg
      (criticalJacobianNormalizedForcing N linearPerturbation quadratic remainder)
      _ L _ hself hcontract
  · intro n x hx
    exact (norm_criticalJacobianNormalizedForcing_le N hN linearPerturbation
      quadratic remainder epsilon quadraticConstant remainderBound radius
      hepsilon hquadraticConstant hremainderBound hradius hlinear
      hquadraticBound hremainderBoundOnBall n x hx).trans hforcingBound
  · intro n x y hx hy
    exact (dist_criticalJacobianNormalizedForcing_le N hN linearPerturbation
      quadratic remainder epsilon quadraticConstant remainderLipschitz radius
      hepsilon hquadraticConstant hremainderLipschitz hradius hlinear
      hquadraticLipschitz hremainderLipschitzOnBall n x y hx hy).trans
        (mul_le_mul_of_nonneg_right hforcingLipschitz dist_nonneg)

/-- A scalar-only version of the shadow theorem.  The certified row-sum
constant bounds the Green operator norm, so the two displayed inequalities
are sufficient for the ball and contraction conditions. -/
theorem exists_tendsto_zero_orbit_of_criticalJacobianNormalizedForcing_of_rowBound
    [CompleteSpace E]
    (D : DiscreteDichotomyEvolution E) (N : ℕ) (hN : 1 ≤ N)
    (rows : ThreeHalvesDichotomyRowBounds D N)
    (linearPerturbation : ℕ → E →L[ℝ] E)
    (quadratic remainder : ℕ → E → E)
    (epsilon quadraticConstant remainderBound remainderLipschitz radius : ℝ)
    (hepsilon : 0 ≤ epsilon) (hquadraticConstant : 0 ≤ quadraticConstant)
    (hremainderBound : 0 ≤ remainderBound)
    (hremainderLipschitz : 0 ≤ remainderLipschitz)
    (hradius : 0 ≤ radius)
    (hlinear : ∀ n, ‖linearPerturbation n‖ ≤ epsilon)
    (hquadraticBound : ∀ n x, ‖x‖ ≤ radius →
      ‖quadratic n x‖ ≤ quadraticConstant * ‖x‖ ^ 2)
    (hquadraticLipschitz : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (quadratic n x) (quadratic n y) ≤
        quadraticConstant * (‖x‖ + ‖y‖) * dist x y)
    (hremainderBoundOnBall : ∀ n x, ‖x‖ ≤ radius →
      ‖remainder n x‖ ≤ remainderBound)
    (hremainderLipschitzOnBall : ∀ n x y,
      ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (remainder n x) (remainder n y) ≤
        remainderLipschitz * dist x y)
    (hself : ((rows.estimates hN).kernel.bound : ℝ) *
      (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound)) ≤ radius)
    (hcontract : ((rows.estimates hN).kernel.bound : ℝ) *
      (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) < 1) :
    ∃ error : ℕ → E,
      Filter.Tendsto error Filter.atTop (nhds 0) ∧
        (∀ n, ‖sqrtShiftWeight N n • error n‖ ≤ radius) ∧
        ∀ n, error (n + 1) =
          D.step n (error n) + threeHalvesShiftScale N n •
            criticalJacobianNormalizedForcing N linearPerturbation
              quadratic remainder n (sqrtShiftWeight N n • error n) := by
  let forcingBound : ℝ :=
    epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
      (quadraticConstant * radius ^ 2 + remainderBound)
  have hforcingBoundNonneg : 0 ≤ forcingBound := by
    dsimp [forcingBound]
    positivity
  let lipschitz : NNReal :=
    ⟨epsilon + (Real.sqrt (N : ℝ))⁻¹ *
      (2 * quadraticConstant * radius + remainderLipschitz), by positivity⟩
  have hop := (rows.estimates hN).kernel.norm_operator_le
  have hselfActual :
      ‖(rows.estimates hN).kernel.operator‖ * forcingBound ≤ radius := by
    exact (mul_le_mul_of_nonneg_right hop hforcingBoundNonneg).trans hself
  have hcontractActual :
      ‖(rows.estimates hN).kernel.operator‖₊ * lipschitz < 1 := by
    apply_mod_cast (show
      (‖(rows.estimates hN).kernel.operator‖₊ : ℝ) * (lipschitz : ℝ) < 1 from ?_)
    calc
      (‖(rows.estimates hN).kernel.operator‖₊ : ℝ) * (lipschitz : ℝ) =
          ‖(rows.estimates hN).kernel.operator‖ *
            (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
              (2 * quadraticConstant * radius + remainderLipschitz)) := by rfl
      _ ≤ ((rows.estimates hN).kernel.bound : ℝ) *
            (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
              (2 * quadraticConstant * radius + remainderLipschitz)) := by
          gcongr
      _ < 1 := hcontract
  apply exists_tendsto_zero_orbit_of_criticalJacobianNormalizedForcing
    D N hN rows linearPerturbation quadratic remainder epsilon
      quadraticConstant remainderBound remainderLipschitz radius forcingBound
      hepsilon hquadraticConstant hremainderBound hremainderLipschitz
      hradius hforcingBoundNonneg hlinear hquadraticBound
      hquadraticLipschitz hremainderBoundOnBall hremainderLipschitzOnBall
      lipschitz le_rfl le_rfl hselfActual hcontractActual

end

end ProofProject
