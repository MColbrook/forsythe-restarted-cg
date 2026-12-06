module

public import ProofProject.RestartFourCriticalBranchCertificates

@[expose] public section


/-!
# Exact bridge from the reduced restart-four certificates

The numerical module works with the two removed roots and the two external
roots as independent collar variables.  This file proves that, on the actual
root branches, the plus-root equation turns those reduced formulas back into
the specified critical residual.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

theorem restartFourExternal_product_arithmetic
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourPArithmeticValue (restartFourExternalScalar q g) *
        restartFourQArithmeticValue q (restartFourExternalScalar q g) =
      -restartFourC := by
  have hroot := restartFourFplus_eval_plusRootBranch hq
    (restartFourExternalIndex g)
  change (restartFourFplus q).eval (restartFourExternalScalar q g) = 0 at hroot
  simp only [restartFourFplus, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C] at hroot
  rw [← restartFourPScalar_eq_eval, ← restartFourQScalar_eq_eval,
    restartFourPScalar_eq_arithmetic,
    restartFourQScalar_eq_arithmetic] at hroot
  linarith

theorem restartFourDirectNormalArithmetic_eq_plus
    {q a x : ℝ}
    (hprod : restartFourPArithmeticValue x *
        restartFourQArithmeticValue q x = -restartFourC)
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hpx : restartFourPArithmeticValue x ≠ 0)
    (hxa : x ≠ a) :
    restartFourDirectNormalArithmetic q a x =
      restartFourDirectNormalPlusArithmetic q a x := by
  unfold restartFourDirectNormalArithmetic
    restartFourDirectNormalPlusArithmetic
  field_simp [hpa, hqa, hpx, sub_ne_zero.mpr hxa]
  linear_combination -restartFourPArithmeticValue a * hprod

theorem restartFourPScaledKernelArithmetic_eq
    (a x z da dx dz : ℝ) :
    (-4 * restartFourPArithmeticValue x *
        restartFourReducedKernel da (restartFourPArithmeticValue a)
          dx (restartFourPArithmeticValue x)
          dz (restartFourPArithmeticValue z) a x z) =
      restartFourPScaledKernelArithmetic a x z da dx dz := by
  simp [restartFourPScaledKernelArithmetic, restartFourReducedKernel]

theorem restartFourQScaledKernelArithmetic_eq_plus
    {q a x z da dx dz : ℝ}
    (hprod : restartFourPArithmeticValue x *
        restartFourQArithmeticValue q x = -restartFourC) :
    4 * restartFourPArithmeticValue x *
        restartFourReducedKernel da (restartFourQArithmeticValue q a)
          dx (restartFourQArithmeticValue q x)
          dz (restartFourQArithmeticValue q z) a x z =
      restartFourQScaledKernelPlusArithmetic q a x z da dx dz := by
  let p := restartFourPArithmeticValue x
  let qx := restartFourQArithmeticValue q x
  let qz := restartFourQArithmeticValue q z
  let qa := restartFourQArithmeticValue q a
  let bz := restartFourReducedBase da qa dz qz a z
  let bx := restartFourReducedBase da qa dx qx a x
  let pbx := (-restartFourC * da / qa - p * dx) /
    (restartFourC * (x - a))
  have hpbx : p * bx = pbx := by
    dsimp [bx, pbx, restartFourReducedBase]
    calc
      p * ((da / qa * qx - dx) / (restartFourC * (x - a))) =
          (da / qa * (p * qx) - p * dx) /
            (restartFourC * (x - a)) := by ring
      _ = (-restartFourC * da / qa - p * dx) /
            (restartFourC * (x - a)) := by rw [hprod]; ring
  change 4 * p * ((bz * qx - bx * qz) / (x - z) - qz * qx / restartFourC) =
    4 * ((-restartFourC * bz - pbx * qz) / (x - z) + qz)
  calc
    _ = 4 * (((p * qx) * bz - (p * bx) * qz) / (x - z) -
        (p * qx) * qz / restartFourC) := by ring
    _ = 4 * ((-restartFourC * bz - pbx * qz) / (x - z) + qz) := by
      rw [hprod, hpbx]
      rw [show -restartFourC * qz / restartFourC = -qz by
        field_simp [restartFourC]]
      ring

end

end ProofProject
