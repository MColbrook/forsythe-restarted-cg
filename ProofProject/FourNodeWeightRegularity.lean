module

public import ProofProject.FourNodeWeightReturn

@[expose] public section


/-!
# Regularity of the reduced four-node weight dynamics

The retraction proof uses only three maps on squared weights: the two-block
return, the extended cycle coordinate, and the cubic defect.  This file proves
their `C¹` regularity once, under exactly the nonvanishing denominators visible
in their definitions.  Compactness will later turn these local statements into
one uniform Lipschitz estimate.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two coefficients of the monic restart-two residual polynomial. -/
def twoMonicCoefficients (lam w : ι → ℝ) : ℝ × ℝ :=
  (twoMonicLinearCoeff lam w, twoMonicConstantCoeff lam w)

theorem contDiffAt_twoMonicCoefficients
    {lam w : ι → ℝ} (hdet : twoMomentDet lam w ≠ 0) :
    ContDiffAt ℝ 1 (twoMonicCoefficients lam) w := by
  exact (contDiffAt_twoMonicLinearCoeff hdet).prodMk
    (contDiffAt_twoMonicConstantCoeff hdet)

theorem contDiffAt_twoStepWeightReturn
    {lam w : ι → ℝ}
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : twoMonicEnergy lam w ≠ 0)
    (hdetT : twoMomentDet lam (twoStepWeightMap lam w) ≠ 0)
    (hHT : twoMonicEnergy lam (twoStepWeightMap lam w) ≠ 0) :
    ContDiffAt ℝ 1 (twoStepWeightReturn lam) w := by
  have hinner := contDiffAt_twoStepWeightMap (lam := lam) hdet hH
  have houter := contDiffAt_twoStepWeightMap (lam := lam) hdetT hHT
  change ContDiffAt ℝ 1
    (fun v : ι → ℝ ↦ twoStepWeightMap lam (twoStepWeightMap lam v)) w
  exact houter.comp w hinner

theorem contDiffAt_fourNodeAlpha
    {lam w : ι → ℝ} {S : Finset ι}
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : twoMonicEnergy lam w ≠ 0) :
    ContDiffAt ℝ 1 (fourNodeAlpha lam S) w := by
  have hnum : ContDiffAt ℝ 1
      (fun v : ι → ℝ ↦
        ∑ i, v i * twoMonicEval lam v (lam i) * lam i ^ 3) w := by
    apply ContDiffAt.sum
    intro i _
    exact ((by fun_prop : ContDiffAt ℝ 1 (fun v : ι → ℝ ↦ v i) w).mul
      (contDiffAt_twoMonicEval hdet (lam i))).mul contDiffAt_const
  change ContDiffAt ℝ 1
    ((fun _ : ι → ℝ ↦ ∑ i ∈ S, lam i) -
      (fun v : ι → ℝ ↦
        ∑ i, v i * twoMonicEval lam v (lam i) * lam i ^ 3) /
          twoMonicEnergy lam) w
  exact contDiffAt_const.sub
    (hnum.div (contDiffAt_twoMonicEnergy hdet) hH)

theorem fourNodeWeightDefect_eq
    (lam : ι → ℝ) (S : Finset ι) (w : ι → ℝ) :
    fourNodeWeightDefect lam S w =
      twoMonicLinearCoeff lam w +
        twoMonicLinearCoeff lam (twoStepWeightMap lam w) -
          (fourNodeNodal lam S).coeff 3 := by
  rw [fourNodeWeightDefect, Polynomial.coeff_sub,
    twoMonicPolynomial_mul_coeff_three]

theorem contDiffAt_fourNodeWeightDefect
    {lam w : ι → ℝ} {S : Finset ι}
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : twoMonicEnergy lam w ≠ 0)
    (hdetT : twoMomentDet lam (twoStepWeightMap lam w) ≠ 0) :
    ContDiffAt ℝ 1 (fourNodeWeightDefect lam S) w := by
  have hmap := contDiffAt_twoStepWeightMap (lam := lam) hdet hH
  have hlinear := contDiffAt_twoMonicLinearCoeff hdet
  have hlinearT :=
    (contDiffAt_twoMonicLinearCoeff hdetT).comp w hmap
  have heq : fourNodeWeightDefect lam S = fun v : ι → ℝ ↦
      twoMonicLinearCoeff lam v +
        twoMonicLinearCoeff lam (twoStepWeightMap lam v) -
          (fourNodeNodal lam S).coeff 3 := by
    funext v
    exact fourNodeWeightDefect_eq lam S v
  rw [heq]
  exact (hlinear.add hlinearT).sub contDiffAt_const

/-- The two scalar observables used by the perturbed orientation argument. -/
def fourNodeWeightCoordinates (lam : ι → ℝ) (S : Finset ι)
    (w : ι → ℝ) : ℝ × ℝ :=
  (fourNodeAlpha lam S w, fourNodeWeightDefect lam S w)

theorem contDiffAt_fourNodeWeightCoordinates
    {lam w : ι → ℝ} {S : Finset ι}
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : twoMonicEnergy lam w ≠ 0)
    (hdetT : twoMomentDet lam (twoStepWeightMap lam w) ≠ 0) :
    ContDiffAt ℝ 1 (fourNodeWeightCoordinates lam S) w := by
  exact (contDiffAt_fourNodeAlpha hdet hH).prodMk
    (contDiffAt_fourNodeWeightDefect hdet hH hdetT)

end

end ProofProject
