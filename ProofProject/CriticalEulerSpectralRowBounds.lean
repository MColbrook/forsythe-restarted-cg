module

public import ProofProject.CriticalEulerSpectralSplitting
public import ProofProject.WeightedDichotomyRowElementaryBounds
public import ProofProject.ThreeHalvesDichotomyGreenEstimates

@[expose] public section


/-!
# Uniform row bounds for a generic critical Euler splitting

The estimates are independent of the ambient dimension and of the
multiplicity of the neutral `+1` primary block.  Only the norms of the five
primary projections, the two quadratic generators, and the positive Hopf
frequency enter the constant.
-/

namespace ProofProject

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Stable row constant. -/
def criticalEulerStableRowConstant
    (S : CriticalEulerSpectralSplitting E) : NNReal :=
  ⟨2 * ‖S.minusProjection‖, by positivity⟩

/-- Uniform norm bound for all four complementary spectral types. -/
def criticalEulerTerminalRowConstant
    (S : CriticalEulerSpectralSplitting E) : NNReal :=
  ⟨‖S.oneProjection‖ + ‖S.twoProjection‖ +
      (1 + ‖S.jacobian‖ / S.frequency) * ‖S.hopfProjection‖ +
      (1 + ‖S.shiftedGenerator‖ / S.frequency) *
        ‖S.shiftedHopfProjection‖,
    by have := S.frequency_pos; positivity⟩

/-- The resulting dimension-independent Green row constant. -/
def criticalEulerGreenBound
    (S : CriticalEulerSpectralSplitting E) : NNReal :=
  3 * criticalEulerStableRowConstant S +
    4 * criticalEulerTerminalRowConstant S

theorem norm_criticalEulerStableEvolution
    (S : CriticalEulerSpectralSplitting E) (N n k : ℕ) :
    ‖criticalEulerStableEvolution S N n k‖ =
      |((N + k + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)| *
        ‖S.minusProjection‖ := by
  rw [criticalEulerStableEvolution, norm_smul, Real.norm_eq_abs]

theorem norm_criticalEulerTerminalBlockSum_le
    (S : CriticalEulerSpectralSplitting E) (N n j : ℕ) :
    ‖criticalEulerTerminalBlockSum S N n j‖ ≤
      criticalEulerTerminalRowConstant S := by
  let e1 := realScalarBackwardEvolution S.oneProjection 1 N n j
  let e2 := realScalarBackwardEvolution S.twoProjection 2 N n j
  let eh := realQuadraticBackwardEvolution S.jacobian S.hopfProjection
    S.frequency 0 N n j
  let es := realQuadraticBackwardEvolution S.shiftedGenerator
    S.shiftedHopfProjection S.frequency 1 N n j
  have h1 : ‖e1‖ ≤ ‖S.oneProjection‖ :=
    norm_realScalarBackwardEvolution_le _ N n j (by norm_num)
  have h2 : ‖e2‖ ≤ ‖S.twoProjection‖ :=
    norm_realScalarBackwardEvolution_le _ N n j (by norm_num)
  have hh : ‖eh‖ ≤
      (1 + ‖S.jacobian‖ / S.frequency) * ‖S.hopfProjection‖ :=
    norm_realQuadraticBackwardEvolution_le _ _ N n j
      S.frequency_pos (by norm_num)
  have hs : ‖es‖ ≤
      (1 + ‖S.shiftedGenerator‖ / S.frequency) *
        ‖S.shiftedHopfProjection‖ :=
    norm_realQuadraticBackwardEvolution_le _ _ N n j
      S.frequency_pos (by norm_num)
  change ‖e1 + e2 + eh + es‖ ≤ _
  change _ ≤ ‖S.oneProjection‖ + ‖S.twoProjection‖ +
      (1 + ‖S.jacobian‖ / S.frequency) * ‖S.hopfProjection‖ +
      (1 + ‖S.shiftedGenerator‖ / S.frequency) *
        ‖S.shiftedHopfProjection‖
  calc
    ‖e1 + e2 + eh + es‖ ≤ ‖e1‖ + ‖e2‖ + ‖eh‖ + ‖es‖ := by
      calc
        _ ≤ ‖e1 + e2 + eh‖ + ‖es‖ := norm_add_le _ _
        _ ≤ (‖e1 + e2‖ + ‖eh‖) + ‖es‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ (‖e1‖ + ‖e2‖ + ‖eh‖) + ‖es‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ _ := by gcongr

theorem norm_criticalEulerTerminalEvolution_le
    (S : CriticalEulerSpectralSplitting E) (N n j : ℕ) :
    ‖criticalEulerTerminalEvolution S N n (n + j)‖ ≤
      criticalEulerTerminalRowConstant S := by
  unfold criticalEulerTerminalEvolution
  rw [Nat.add_sub_cancel_left]
  exact norm_criticalEulerTerminalBlockSum_le S N n j

private theorem stable_threeHalves_scalar_bound
    (M K p : ℝ) (hM : 0 < M) (hK : 1 ≤ K) (hp : 0 ≤ p) :
    |Real.sqrt M * (K * Real.sqrt K)⁻¹| * (|(K + 1) / M| * p) ≤
      (2 * p) * (Real.sqrt M)⁻¹ * (Real.sqrt K)⁻¹ := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hsMpos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hsKpos : 0 < Real.sqrt K := Real.sqrt_pos.2 hKpos
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (inv_nonneg.2 (mul_nonneg hKpos.le (Real.sqrt_nonneg _)))),
    abs_of_nonneg (div_nonneg (by linarith) hM.le)]
  calc
    Real.sqrt M * (K * Real.sqrt K)⁻¹ * ((K + 1) / M * p) ≤
        Real.sqrt M * (K * Real.sqrt K)⁻¹ * ((2 * K) / M * p) := by
      gcongr
      linarith
    _ = (2 * p) * (Real.sqrt M)⁻¹ * (Real.sqrt K)⁻¹ := by
      have hsM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
      field_simp [ne_of_gt hM, ne_of_gt hKpos, ne_of_gt hsMpos,
        ne_of_gt hsKpos]
      nlinarith

/-- Every five-block splitting has the three-halves weighted row estimates
required by the generic Green contraction. -/
def criticalEulerThreeHalvesRowBounds
    (S : CriticalEulerSpectralSplitting E)
    (N : ℕ) (hN : 1 ≤ N) :
    ThreeHalvesDichotomyRowBounds (criticalEulerDichotomy S N hN) N where
  stableConstant := criticalEulerStableRowConstant S
  terminalConstant := criticalEulerTerminalRowConstant S
  stable_norm := by
    intro n k hkn
    have hrow := norm_weightedDichotomyStableRow_le
      (criticalEulerDichotomy S N hN)
      (sqrtShiftWeight N) (threeHalvesShiftScale N) n k
    have hM : 0 < (((N + n : ℕ) : ℝ)) := by positivity
    have hK : 1 ≤ (((N + k : ℕ) : ℝ)) := by
      exact_mod_cast hN.trans (Nat.le_add_right N k)
    have hscalar := stable_threeHalves_scalar_bound
      (((N + n : ℕ) : ℝ)) (((N + k : ℕ) : ℝ))
      ‖S.minusProjection‖ hM hK (norm_nonneg _)
    calc
      ‖weightedDichotomyStableRow (criticalEulerDichotomy S N hN)
          (sqrtShiftWeight N) (threeHalvesShiftScale N) n k‖ ≤
          |sqrtShiftWeight N n * threeHalvesShiftScale N k| *
            ‖criticalEulerStableEvolution S N n k‖ := by
        simpa only [criticalEulerDichotomy] using hrow
      _ = |sqrtShiftWeight N n * threeHalvesShiftScale N k| *
          (|((N + k + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)| *
            ‖S.minusProjection‖) := by
        rw [norm_criticalEulerStableEvolution]
      _ ≤ (criticalEulerStableRowConstant S : ℝ) *
          (Real.sqrt (((N + n : ℕ) : ℝ)))⁻¹ *
          (Real.sqrt (((N + k : ℕ) : ℝ)))⁻¹ := by
        rw [show (criticalEulerStableRowConstant S : ℝ) =
          2 * ‖S.minusProjection‖ by rfl]
        simpa only [sqrtShiftWeight, threeHalvesShiftScale,
          Nat.cast_add, Nat.cast_one] using hscalar
  terminal_norm := by
    intro n j
    have hrow := norm_weightedDichotomyTerminalRow_le
      (criticalEulerDichotomy S N hN)
      (sqrtShiftWeight N) (threeHalvesShiftScale N) n j
    have hterm := norm_criticalEulerTerminalEvolution_le S N n j
    have hweight : 0 ≤
        sqrtShiftWeight N n * threeHalvesShiftScale N (n + j) := by
      apply mul_nonneg (Real.sqrt_nonneg _)
      exact inv_nonneg.2 (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    calc
      ‖weightedDichotomyTerminalRow (criticalEulerDichotomy S N hN)
          (sqrtShiftWeight N) (threeHalvesShiftScale N) n j‖ ≤
          |sqrtShiftWeight N n * threeHalvesShiftScale N (n + j)| *
            ‖criticalEulerTerminalEvolution S N n (n + j)‖ := by
        simpa only [criticalEulerDichotomy] using hrow
      _ ≤ |sqrtShiftWeight N n * threeHalvesShiftScale N (n + j)| *
          criticalEulerTerminalRowConstant S := by
        gcongr
      _ = (criticalEulerTerminalRowConstant S : ℝ) *
          Real.sqrt (((N + n : ℕ) : ℝ)) *
          ((((N + n + j : ℕ) : ℝ) *
            Real.sqrt (((N + n + j : ℕ) : ℝ))))⁻¹ := by
        rw [abs_of_nonneg hweight]
        simp only [sqrtShiftWeight, threeHalvesShiftScale, Nat.add_assoc]
        ring

@[simp] theorem criticalEuler_estimates_bound
    (S : CriticalEulerSpectralSplitting E)
    (N : ℕ) (hN : 1 ≤ N) :
    ((((criticalEulerThreeHalvesRowBounds S N hN).estimates hN
      ).kernel.bound : NNReal) : ℝ) = criticalEulerGreenBound S := by
  rfl

end

end ProofProject
