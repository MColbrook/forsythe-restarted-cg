module

public import ProofProject.SixNodePositiveCubicGcdProbeHalfJets

@[expose] public section


/-!
# Explicit positive cubic-gcd probe evaluations

This file identifies the two four-line probe curves with fixed-`K`
signed-root lines and computes their incoming cubic first jets.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 4000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Signed-root direction of the primary four-line probe. -/
def positiveCubicGcdPrimaryRootDirection : Fin 3 → ℝ :=
  ![0, 0, 2]

/-- Signed-root direction of the opposite four-line probe. -/
def positiveCubicGcdOppositeRootDirection : Fin 3 → ℝ :=
  ![2, 0, -2]

@[simp]
theorem fourLineToRootK_smul_primaryProbe (t : ℝ) :
    sixNodeCubicGcdFourLineToRootK
        (t • sixNodePositiveCubicGcdPrimaryProbeDirection) =
      positiveRootKScalarLine positiveCubicGcdPrimaryRootDirection t := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [sixNodeCubicGcdFourLineToRootK,
        sixNodePositiveCubicGcdPrimaryProbeDirection,
        positiveRootKScalarLine, positiveCubicGcdPrimaryRootDirection] <;>
      ring
  · simp [sixNodeCubicGcdFourLineToRootK,
      sixNodePositiveCubicGcdPrimaryProbeDirection,
      positiveRootKScalarLine]

@[simp]
theorem fourLineToRootK_smul_oppositeProbe (t : ℝ) :
    sixNodeCubicGcdFourLineToRootK
        (t • sixNodePositiveCubicGcdOppositeProbeDirection) =
      positiveRootKScalarLine positiveCubicGcdOppositeRootDirection t := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [sixNodeCubicGcdFourLineToRootK,
        sixNodePositiveCubicGcdOppositeProbeDirection,
        positiveRootKScalarLine, positiveCubicGcdOppositeRootDirection] <;>
      ring
  · simp [sixNodeCubicGcdFourLineToRootK,
      sixNodePositiveCubicGcdOppositeProbeDirection,
      positiveRootKScalarLine]

/-- Polynomial first jet of the incoming cubic along a signed-root line. -/
def positiveCubicLineFirstJet
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) : Polynomial ℝ :=
  C (-(deriv (fun u ↦ d.root u 0) 0 * q 0)) *
      sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂ +
    C (-(deriv (fun u ↦ d.root u 2) 0 * q 1)) *
      ((X - C r₀) * (X - C r₂)) +
    C (-(deriv (fun u ↦ d.root u 4) 0 * q 2)) *
      sixNodeCubicGcdLastLagrangeNumerator r₀ r₁

/-- Evaluation of the incoming cubic first jet along any linear
signed-root direction. -/
theorem deriv_positiveCubic_line_eval
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) (x : ℝ) :
    deriv (fun t : ℝ ↦ (d.positiveCubic (t • q)).eval x) 0 =
      (d.positiveCubicLineFirstJet q).eval x := by
  let y₀ : ℝ → ℝ := fun t ↦ d.root (t * q 0) 0
  let y₁ : ℝ → ℝ := fun t ↦ d.root (t * q 1) 2
  let y₂ : ℝ → ℝ := fun t ↦ d.root (t * q 2) 4
  have hy₀ : HasDerivAt y₀
      (deriv (fun u ↦ d.root u 0) 0 * q 0) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t * q 0) (q 0) 0 := by
      simpa using
        ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).mul_const (q 0))
    have hraw := HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ))
      (d.root_analyticAt 0).differentiableAt.hasDerivAt hinner (by simp)
    change HasDerivAt y₀ (q 0 • deriv (fun u ↦ d.root u 0) 0) 0 at hraw
    simpa only [smul_eq_mul, mul_comm] using hraw
  have hy₁ : HasDerivAt y₁
      (deriv (fun u ↦ d.root u 2) 0 * q 1) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t * q 1) (q 1) 0 := by
      simpa using
        ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).mul_const (q 1))
    have hraw := HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ))
      (d.root_analyticAt 2).differentiableAt.hasDerivAt hinner (by simp)
    change HasDerivAt y₁ (q 1 • deriv (fun u ↦ d.root u 2) 0) 0 at hraw
    simpa only [smul_eq_mul, mul_comm] using hraw
  have hy₂ : HasDerivAt y₂
      (deriv (fun u ↦ d.root u 4) 0 * q 2) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t * q 2) (q 2) 0 := by
      simpa using
        ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).mul_const (q 2))
    have hraw := HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ))
      (d.root_analyticAt 4).differentiableAt.hasDerivAt hinner (by simp)
    change HasDerivAt y₂ (q 2 • deriv (fun u ↦ d.root u 4) 0) 0 at hraw
    simpa only [smul_eq_mul, mul_comm] using hraw
  have h₀ : y₀ 0 = r₀ := by
    dsimp only [y₀]
    simpa using congrFun d.root_zero 0
  have h₁ : y₁ 0 = r₁ := by
    dsimp only [y₁]
    simpa using congrFun d.root_zero 2
  have h₂ : y₂ 0 = r₂ := by
    dsimp only [y₂]
    simpa using congrFun d.root_zero 4
  have hprod : HasDerivAt
      (fun t : ℝ ↦ (x - y₀ t) * (x - y₁ t) * (x - y₂ t))
      ((-(deriv (fun u ↦ d.root u 0) 0 * q 0) * (x - y₁ 0) +
          (x - y₀ 0) * -(deriv (fun u ↦ d.root u 2) 0 * q 1)) *
          (x - y₂ 0) +
        ((x - y₀ 0) * (x - y₁ 0)) *
          -(deriv (fun u ↦ d.root u 4) 0 * q 2)) 0 := by
    have hraw :=
      ((((hasDerivAt_const (x := (0 : ℝ)) x).sub hy₀).mul
        ((hasDerivAt_const (x := (0 : ℝ)) x).sub hy₁)).mul
          ((hasDerivAt_const (x := (0 : ℝ)) x).sub hy₂))
    convert hraw using 1 <;>
      first | rfl | simp only [Pi.sub_apply, Pi.mul_apply, zero_sub]
  have heq : (fun t : ℝ ↦ (d.positiveCubic (t • q)).eval x) =
      fun t ↦ (x - y₀ t) * (x - y₁ t) * (x - y₂ t) := by
    funext t
    simp [positiveCubic, y₀, y₁, y₂]
  rw [heq, hprod.deriv, h₀, h₁, h₂]
  simp only [positiveCubicLineFirstJet, eval_add, eval_mul, eval_C,
    sixNodeCubicGcdFirstLagrangeNumerator_eval,
    sixNodeCubicGcdLastLagrangeNumerator_eval, eval_sub, eval_X]
  ring

@[simp]
theorem positiveCubicLineFirstJet_primary
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.positiveCubicLineFirstJet positiveCubicGcdPrimaryRootDirection =
      C (-2 * deriv (fun u ↦ d.root u 4) 0) *
        sixNodeCubicGcdLastLagrangeNumerator r₀ r₁ := by
  simp [positiveCubicLineFirstJet, positiveCubicGcdPrimaryRootDirection]
  ring
  all_goals simp

@[simp]
theorem positiveCubicLineFirstJet_opposite
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.positiveCubicLineFirstJet positiveCubicGcdOppositeRootDirection =
      C (-2 * deriv (fun u ↦ d.root u 0) 0) *
          sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂ +
        C (2 * deriv (fun u ↦ d.root u 4) 0) *
          sixNodeCubicGcdLastLagrangeNumerator r₀ r₁ := by
  simp [positiveCubicLineFirstJet, positiveCubicGcdOppositeRootDirection]
  ring
  all_goals simp

/-- The primary obstruction has degree at most two. -/
theorem primaryObstruction_natDegree_le_two
    (K : Polynomial ℝ) (s₂ : ℝ) :
    (sixNodePositiveCubicGcdPrimaryObstruction
      K r₀ r₁ r₂ s₂).natDegree ≤ 2 := by
  unfold sixNodePositiveCubicGcdPrimaryObstruction
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (((isMonicOfDegree_X_sub_one r₀).mul
      (isMonicOfDegree_X_sub_one r₁)).natDegree_eq.le)

/-- The opposite obstruction has degree at most two. -/
theorem oppositeObstruction_natDegree_le_two
    (K : Polynomial ℝ) (s₀ s₂ : ℝ) :
    (sixNodePositiveCubicGcdOppositeObstruction
      K r₀ r₁ r₂ s₀ s₂).natDegree ≤ 2 := by
  unfold sixNodePositiveCubicGcdOppositeObstruction
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (((isMonicOfDegree_X_sub_one r₁).mul
        (isMonicOfDegree_X_sub_one r₂)).natDegree_eq.le)
  · exact primaryObstruction_natDegree_le_two K s₂

/-- The primary obstruction interpolates `K p²` at the three common
cubic roots. -/
theorem primaryObstruction_interpolates
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (K : Polynomial ℝ) :
    let s₂ := deriv (fun u ↦ d.root u 4) 0
    let p := d.positiveCubicLineFirstJet
      positiveCubicGcdPrimaryRootDirection
    let R := sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂
    R.eval r₀ = K.eval r₀ * (p.eval r₀) ^ 2 ∧
      R.eval r₁ = K.eval r₁ * (p.eval r₁) ^ 2 ∧
      R.eval r₂ = K.eval r₂ * (p.eval r₂) ^ 2 := by
  dsimp only
  rw [d.positiveCubicLineFirstJet_primary]
  simp only [sixNodePositiveCubicGcdPrimaryObstruction,
    eval_mul, eval_C, sixNodeCubicGcdLastLagrangeNumerator_eval]
  constructor
  · ring
  constructor <;> ring

/-- The opposite obstruction interpolates `K p²` at the three common
cubic roots. -/
theorem oppositeObstruction_interpolates
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (K : Polynomial ℝ) :
    let s₀ := deriv (fun u ↦ d.root u 0) 0
    let s₂ := deriv (fun u ↦ d.root u 4) 0
    let p := d.positiveCubicLineFirstJet
      positiveCubicGcdOppositeRootDirection
    let R := sixNodePositiveCubicGcdOppositeObstruction
      K r₀ r₁ r₂ s₀ s₂
    R.eval r₀ = K.eval r₀ * (p.eval r₀) ^ 2 ∧
      R.eval r₁ = K.eval r₁ * (p.eval r₁) ^ 2 ∧
      R.eval r₂ = K.eval r₂ * (p.eval r₂) ^ 2 := by
  dsimp only
  rw [d.positiveCubicLineFirstJet_opposite]
  simp only [sixNodePositiveCubicGcdOppositeObstruction,
    sixNodePositiveCubicGcdPrimaryObstruction, eval_add, eval_mul, eval_C,
    sixNodeCubicGcdFirstLagrangeNumerator_eval,
    sixNodeCubicGcdLastLagrangeNumerator_eval]
  constructor
  · ring
  constructor <;> ring

end SixNodeCubicGcdSplitRootData

end

end ProofProject
