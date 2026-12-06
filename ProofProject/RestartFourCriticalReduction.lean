module

public import ProofProject.RestartFourAnalyticTangent

@[expose] public section


/-!
# Scalar reduction of the restart-four critical equations

The normal equation has the canonical null direction `(A₁,-A₀)`. The
two external rate equations therefore reduce to one scalar equality between
the two rates in that direction. This module gives that reduction before
any interval certification.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

def restartFourDirectTangentRate
    (q a : ℝ) (h g : Fin 2) : ℝ :=
  let x := restartFourExternalScalar q h
  (-2 / restartFourC) *
    (restartFourDeltaScalar q x *
        (restartFourDirectTangentVector q a g 2 * x +
          restartFourDirectTangentVector q a g 1) +
      2 * restartFourDirectTangentVector q a g 0)

def restartFourCriticalDirection (q a : ℝ) : Fin 2 → ℝ :=
  ![restartFourDirectNormal q a 1, -restartFourDirectNormal q a 0]

def restartFourCriticalDirectionalRate
    (q a : ℝ) (h : Fin 2) : ℝ :=
  ∑ g : Fin 2,
    restartFourCriticalDirection q a g *
      restartFourDirectTangentRate q a h g

def restartFourCriticalResidual (q a : ℝ) : ℝ :=
  restartFourCriticalDirectionalRate q a 0 -
    restartFourCriticalDirectionalRate q a 1

def restartFourCriticalAmplitude (q a : ℝ) (g : Fin 2) : ℝ :=
  2 * restartFourCriticalDirection q a g /
    restartFourCriticalDirectionalRate q a 0

theorem restartFourDirectTangentRate_eq
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (qStar omegaStar q a : ℝ) (h g : Fin 2) :
    restartFourDirectTangentRate q a h g =
      restartFourTangentRate
        (restartFourDataOf alpha amplitude restartFourDirectTangentVector
          qStar omegaStar) q a h g := by
  simp [restartFourDirectTangentRate, restartFourTangentRate,
    restartFourDApply, restartFourExternalScalar,
    restartFourDeltaScalar, restartFourDataOf, restartFourRootSkeleton,
    restartFourExternalRoot, restartFourDelta, restartFourCoreRoot,
    eval_prod]

theorem restartFourDirectNormal_eq_data
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (qStar omegaStar q a : ℝ) (g : Fin 2) :
    restartFourDirectNormal q a g =
      restartFourNormalCoeff
        (restartFourDataOf alpha amplitude restartFourDirectTangentVector
          qStar omegaStar) q a g := by
  change restartFourDirectNormal q a g =
    restartFourNormalCoeff restartFourRootSkeleton q a g
  exact restartFourDirectNormal_eq q a g

theorem restartFourCriticalDirection_normal_balance (q a : ℝ) :
    ∑ g : Fin 2,
        restartFourCriticalDirection q a g * restartFourDirectNormal q a g = 0 := by
  simp [restartFourCriticalDirection, Fin.sum_univ_two]
  ring

theorem restartFourCriticalAmplitude_normal_balance
    {q a : ℝ} :
    ∑ g : Fin 2,
        restartFourCriticalAmplitude q a g * restartFourDirectNormal q a g = 0 := by
  calc
    _ = (2 / restartFourCriticalDirectionalRate q a 0) *
        ∑ g : Fin 2,
          restartFourCriticalDirection q a g * restartFourDirectNormal q a g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      unfold restartFourCriticalAmplitude
      ring
    _ = 0 := by rw [restartFourCriticalDirection_normal_balance]; ring

theorem restartFourCriticalAmplitude_rate_zero
    {q a : ℝ} (hrate : restartFourCriticalDirectionalRate q a 0 ≠ 0) :
    ∑ g : Fin 2,
        restartFourCriticalAmplitude q a g *
          restartFourDirectTangentRate q a 0 g = 2 := by
  calc
    _ = (2 / restartFourCriticalDirectionalRate q a 0) *
        ∑ g : Fin 2,
          restartFourCriticalDirection q a g *
            restartFourDirectTangentRate q a 0 g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      unfold restartFourCriticalAmplitude
      ring
    _ = (2 / restartFourCriticalDirectionalRate q a 0) *
        restartFourCriticalDirectionalRate q a 0 := rfl
    _ = 2 := by field_simp [hrate]

theorem restartFourCriticalAmplitude_rate_one
    {q a : ℝ} (hrate : restartFourCriticalDirectionalRate q a 0 ≠ 0)
    (hresidual : restartFourCriticalResidual q a = 0) :
    ∑ g : Fin 2,
        restartFourCriticalAmplitude q a g *
          restartFourDirectTangentRate q a 1 g = 2 := by
  have hrates : restartFourCriticalDirectionalRate q a 1 =
      restartFourCriticalDirectionalRate q a 0 := by
    unfold restartFourCriticalResidual at hresidual
    linarith
  calc
    _ = (2 / restartFourCriticalDirectionalRate q a 0) *
        ∑ g : Fin 2,
          restartFourCriticalDirection q a g *
            restartFourDirectTangentRate q a 1 g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      unfold restartFourCriticalAmplitude
      ring
    _ = (2 / restartFourCriticalDirectionalRate q a 0) *
        restartFourCriticalDirectionalRate q a 1 := rfl
    _ = 2 := by rw [hrates]; field_simp [hrate]

theorem restartFourDataOf_criticalEquations_of_residual
    (alpha : ℝ → ℝ) (qStar omegaStar : ℝ)
    {q a : ℝ}
    (hrate : restartFourCriticalDirectionalRate q a 0 ≠ 0)
    (hresidual : restartFourCriticalResidual q a = 0) :
    RestartFourCriticalEquations
      (restartFourDataOf alpha
        (fun q g ↦ restartFourCriticalAmplitude q (alpha q) g)
        restartFourDirectTangentVector qStar omegaStar)
      q a (restartFourCriticalAmplitude q a) := by
  constructor
  · simpa only [← restartFourDirectNormal_eq_data] using
      (restartFourCriticalAmplitude_normal_balance (q := q) (a := a))
  · intro h
    fin_cases h
    · simpa only [← restartFourDirectTangentRate_eq] using
        (by
          convert restartFourCriticalAmplitude_rate_zero hrate using 1 <;> simp)
    · simpa only [← restartFourDirectTangentRate_eq] using
        (by
          convert restartFourCriticalAmplitude_rate_one hrate hresidual using 1 <;> simp)

end

end ProofProject
