module

public import ProofProject.EulerRealScalarBlock
public import ProofProject.EulerRealQuadraticBlock
public import ProofProject.DiscreteDichotomyGreenRecurrence

@[expose] public section


/-!
# Dimension-independent critical Euler spectral splitting

The source characteristic polynomial has five real primary blocks at a Hopf
point: eigenvalues `-1`, `1`, and `2`, a pure imaginary quadratic block, and
its real-part-one translate. The multiplicity of the `1` block may grow
with the restart order; none of the Euler evolution algebra depends on that
multiplicity. This module gives the needed polynomial-projection output
and constructs the exact shifted Euler dichotomy in an arbitrary normed real
state space.
-/

namespace ProofProject

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact primary-block identities consumed by the Euler
dichotomy. Constructing this record from the Jacobian is the
finite-dimensional spectral-algebra obligation. -/
structure CriticalEulerSpectralSplitting (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  jacobian : E →L[ℝ] E
  frequency : ℝ
  frequency_pos : 0 < frequency
  minusProjection : E →L[ℝ] E
  oneProjection : E →L[ℝ] E
  twoProjection : E →L[ℝ] E
  hopfProjection : E →L[ℝ] E
  shiftedHopfProjection : E →L[ℝ] E
  projection_sum :
    minusProjection + oneProjection + twoProjection + hopfProjection +
      shiftedHopfProjection = 1
  jacobian_comp_minus :
    jacobian.comp minusProjection = (-1 : ℝ) • minusProjection
  jacobian_comp_one :
    jacobian.comp oneProjection = (1 : ℝ) • oneProjection
  jacobian_comp_two :
    jacobian.comp twoProjection = (2 : ℝ) • twoProjection
  jacobian_sq_comp_hopf :
    jacobian.comp (jacobian.comp hopfProjection) =
      -(frequency ^ 2) • hopfProjection
  shifted_jacobian_sq_comp_hopf :
    (jacobian - 1).comp ((jacobian - 1).comp shiftedHopfProjection) =
      -(frequency ^ 2) • shiftedHopfProjection

/-- Generator on the real-part-one quadratic primary block. -/
def CriticalEulerSpectralSplitting.shiftedGenerator
    (S : CriticalEulerSpectralSplitting E) : E →L[ℝ] E :=
  S.jacobian - 1

/-- Exact forward evolution on the stable `-1` primary block. -/
def criticalEulerStableEvolution
    (S : CriticalEulerSpectralSplitting E) (N n k : ℕ) : E →L[ℝ] E :=
  (((N + k + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) • S.minusProjection

/-- Sum of the four nonstable spectral types.  The growing neutral
`+1` multiplicity is contained in the single `oneProjection` term. -/
def criticalEulerTerminalBlockSum
    (S : CriticalEulerSpectralSplitting E)
    (N n j : ℕ) : E →L[ℝ] E :=
  realScalarBackwardEvolution S.oneProjection 1 N n j +
    realScalarBackwardEvolution S.twoProjection 2 N n j +
    realQuadraticBackwardEvolution S.jacobian S.hopfProjection
      S.frequency 0 N n j +
    realQuadraticBackwardEvolution S.shiftedGenerator
      S.shiftedHopfProjection S.frequency 1 N n j

/-- Backward evolution, written using the nonnegative distance between the
two physical indices. -/
def criticalEulerTerminalEvolution
    (S : CriticalEulerSpectralSplitting E)
    (N n ell : ℕ) : E →L[ℝ] E :=
  criticalEulerTerminalBlockSum S N n (ell - n)

private theorem shiftedEulerStep_eq_pureHopfStep
    (S : CriticalEulerSpectralSplitting E) (N n : ℕ) :
    shiftedEulerOperatorStep S.jacobian N n =
      realQuadraticEulerStep S.jacobian
        (shiftedEulerDenominator N n) 0 := by
  ext x
  simp [shiftedEulerOperatorStep, realQuadraticEulerStep]

private theorem shiftedEulerStep_eq_shiftedHopfStep
    (S : CriticalEulerSpectralSplitting E) (N n : ℕ) :
    shiftedEulerOperatorStep S.jacobian N n =
      realQuadraticEulerStep S.shiftedGenerator
        (shiftedEulerDenominator N n) 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have hm := shiftedEulerDenominator_ne_zero N n
  simp only [shiftedEulerOperatorStep, realQuadraticEulerStep,
    CriticalEulerSpectralSplitting.shiftedGenerator,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  simp [CriticalEulerSpectralSplitting.shiftedGenerator, hm,
    div_eq_mul_inv]
  module

theorem criticalEulerStableEvolution_succ
    (S : CriticalEulerSpectralSplitting E)
    (N n k : ℕ) (hN : 1 ≤ N) (hkn : k < n) :
    (shiftedEulerOperatorStep S.jacobian N n).comp
        (criticalEulerStableEvolution S N n k) =
      criticalEulerStableEvolution S N (n + 1) k := by
  apply ContinuousLinearMap.ext
  intro x
  have hAP := DFunLike.congr_fun S.jacobian_comp_minus x
  change S.jacobian (S.minusProjection x) =
    (-1 : ℝ) • S.minusProjection x at hAP
  simp only [shiftedEulerOperatorStep, criticalEulerStableEvolution,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_smul]
  rw [hAP]
  let c : ℝ := ((N + k + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)
  let c' : ℝ := ((N + k + 1 : ℕ) : ℝ) /
    ((N + (n + 1) : ℕ) : ℝ)
  have hcoef : c * (1 + (1 / shiftedEulerDenominator N n) * (-1)) = c' := by
    dsimp [c, c', shiftedEulerDenominator]
    push_cast
    field_simp
    ring
  calc
    _ = ((((N + k + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) *
          (1 + (1 / shiftedEulerDenominator N n) * (-1))) •
        S.minusProjection x := by module
    _ = (((N + k + 1 : ℕ) : ℝ) /
          ((N + (n + 1) : ℕ) : ℝ)) • S.minusProjection x := by
      change (c * (1 + (1 / shiftedEulerDenominator N n) * (-1))) •
          S.minusProjection x = c' • S.minusProjection x
      rw [hcoef]

theorem criticalEulerStableEvolution_diagonal
    (S : CriticalEulerSpectralSplitting E)
    (N n : ℕ) (hN : 1 ≤ N) :
    criticalEulerStableEvolution S N (n + 1) n = S.minusProjection := by
  unfold criticalEulerStableEvolution
  have hne : (((N + (n + 1) : ℕ) : ℝ)) ≠ 0 := by positivity
  have heq : (((N + n + 1 : ℕ) : ℝ)) =
      (((N + (n + 1) : ℕ) : ℝ)) := by
    push_cast
    ring
  rw [heq, div_self hne, one_smul]

private theorem criticalEulerTerminalBlockSum_diagonal
    (S : CriticalEulerSpectralSplitting E) (N n : ℕ) :
    (shiftedEulerOperatorStep S.jacobian N n).comp
        (criticalEulerTerminalBlockSum S N n 0) =
      S.oneProjection + S.twoProjection + S.hopfProjection +
        S.shiftedHopfProjection := by
  have hOne :=
    shiftedEulerOperatorStep_comp_realScalarBackwardEvolution_zero
      S.jacobian S.oneProjection N n (by norm_num) S.jacobian_comp_one
  have hTwo :=
    shiftedEulerOperatorStep_comp_realScalarBackwardEvolution_zero
      S.jacobian S.twoProjection N n (by norm_num) S.jacobian_comp_two
  have hHopf :=
    realQuadraticEulerStep_comp_backwardEvolution_zero
      S.jacobian S.hopfProjection (omega := S.frequency) (sigma := 0)
      N n S.frequency_pos.ne' (by norm_num) S.jacobian_sq_comp_hopf
  rw [← shiftedEulerStep_eq_pureHopfStep S N n] at hHopf
  have hShift :=
    realQuadraticEulerStep_comp_backwardEvolution_zero
      S.shiftedGenerator S.shiftedHopfProjection
      (omega := S.frequency) (sigma := 1) N n
      S.frequency_pos.ne' (by norm_num) S.shifted_jacobian_sq_comp_hopf
  rw [← shiftedEulerStep_eq_shiftedHopfStep S N n] at hShift
  unfold criticalEulerTerminalBlockSum
  apply ContinuousLinearMap.ext
  intro x
  have hOneX := DFunLike.congr_fun hOne x
  have hTwoX := DFunLike.congr_fun hTwo x
  have hHopfX := DFunLike.congr_fun hHopf x
  have hShiftX := DFunLike.congr_fun hShift x
  simp only [ContinuousLinearMap.comp_apply] at hOneX hTwoX hHopfX hShiftX
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    map_add]
  rw [hOneX, hTwoX, hHopfX, hShiftX]

private theorem criticalEulerTerminalBlockSum_succ
    (S : CriticalEulerSpectralSplitting E) (N n j : ℕ) :
    (shiftedEulerOperatorStep S.jacobian N n).comp
        (criticalEulerTerminalBlockSum S N n (j + 1)) =
      criticalEulerTerminalBlockSum S N (n + 1) j := by
  have hOne :=
    shiftedEulerOperatorStep_comp_realScalarBackwardEvolution_succ
      S.jacobian S.oneProjection N n j (by norm_num) S.jacobian_comp_one
  have hTwo :=
    shiftedEulerOperatorStep_comp_realScalarBackwardEvolution_succ
      S.jacobian S.twoProjection N n j (by norm_num) S.jacobian_comp_two
  have hHopf :=
    realQuadraticEulerStep_comp_backwardEvolution_succ
      S.jacobian S.hopfProjection (omega := S.frequency) (sigma := 0)
      N n j S.frequency_pos.ne' (by norm_num) S.jacobian_sq_comp_hopf
  rw [← shiftedEulerStep_eq_pureHopfStep S N n] at hHopf
  have hShift :=
    realQuadraticEulerStep_comp_backwardEvolution_succ
      S.shiftedGenerator S.shiftedHopfProjection
      (omega := S.frequency) (sigma := 1) N n j
      S.frequency_pos.ne' (by norm_num) S.shifted_jacobian_sq_comp_hopf
  rw [← shiftedEulerStep_eq_shiftedHopfStep S N n] at hShift
  unfold criticalEulerTerminalBlockSum
  apply ContinuousLinearMap.ext
  intro x
  have hOneX := DFunLike.congr_fun hOne x
  have hTwoX := DFunLike.congr_fun hTwo x
  have hHopfX := DFunLike.congr_fun hHopf x
  have hShiftX := DFunLike.congr_fun hShift x
  simp only [ContinuousLinearMap.comp_apply] at hOneX hTwoX hHopfX hShiftX
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    map_add]
  rw [hOneX, hTwoX, hHopfX, hShiftX]

/-- Exact shifted-Euler dichotomy attached to any five-block critical
spectral splitting. -/
def criticalEulerDichotomy
    (S : CriticalEulerSpectralSplitting E)
    (N : ℕ) (hN : 1 ≤ N) : DiscreteDichotomyEvolution E where
  step := shiftedEulerOperatorStep S.jacobian N
  stableProjection := S.minusProjection
  terminalProjection := S.oneProjection + S.twoProjection +
    S.hopfProjection + S.shiftedHopfProjection
  projection_sum := by
    rw [← S.projection_sum]
    abel
  stable := criticalEulerStableEvolution S N
  terminal := criticalEulerTerminalEvolution S N
  stable_succ := fun n k hkn ↦
    criticalEulerStableEvolution_succ S N n k hN hkn
  stable_diagonal := fun n ↦
    criticalEulerStableEvolution_diagonal S N n hN
  terminal_succ := fun n j ↦ by
    unfold criticalEulerTerminalEvolution
    have hleft : n + 1 + j - n = j + 1 := by omega
    have hright : n + 1 + j - (n + 1) = j := by omega
    rw [hleft, hright]
    exact criticalEulerTerminalBlockSum_succ S N n j
  terminal_diagonal := fun n ↦ by
    unfold criticalEulerTerminalEvolution
    rw [Nat.sub_self]
    exact criticalEulerTerminalBlockSum_diagonal S N n

end

end ProofProject
