module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnCoefficientReflection

@[expose] public section


/-!
# Pointwise first jets behind the cleared germs

The ordinary-square promotion at a tied factor collision is local algebra,
but its source-side first-jet input is already unconditional. This file
records that input directly for the raw lower coefficient ordering. The
upper ordering is obtained later from the coefficient reflection involution.
-/

namespace ProofProject

noncomputable section

set_option maxHeartbeats 4000000

/-- The two coefficients of the actual returned affine-normal increment
have zero value and zero complete first derivative in the raw lower signed
source. This is the pointwise first jet before symbolic-to-ordinary
promotion in the singular intrinsic ideal. -/
theorem sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrement_zero_fderiv
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    let increment :
        SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →
          (Fin 2 → ℝ) := fun p j ↦
      sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          lam base gamma beta pivot j p -
        sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          lam base gamma beta pivot j p
    increment 0 = 0 ∧ fderiv ℝ increment 0 = 0 := by
  dsimp only
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Source := SixNodeSignedEndpointParameterizedSource gamma beta
  let increment : Raw → (Fin 2 → ℝ) := fun p j ↦
    sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        lam base gamma beta pivot j p
  let source : Source → (Fin 2 → ℝ) := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam
            (sixNodeSignedEndpointParameterizedWeight
              base gamma beta pivot p)) -
      sixNodeExplicitFactorNormalCoefficients lam
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot p)
  let reorder : Raw → Source := fun p ↦ ((p.1.2, p.2), p.1.1)
  let unreorder : Source → Raw := fun p ↦ ((p.2, p.1.1), p.1.2)
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hincrementDiff : DifferentiableAt ℝ increment 0 := by
    rw [differentiableAt_pi]
    intro j
    exact
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
        (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext j) |>.differentiableAt
  have hunreorderDiff : DifferentiableAt ℝ unreorder 0 := by
    dsimp only [unreorder]
    fun_prop
  have hreorderDiff : DifferentiableAt ℝ reorder 0 := by
    dsimp only [reorder]
    fun_prop
  have hsourceEq : source = increment ∘ unreorder := by
    funext p
    rfl
  have hincrementEq : increment = source ∘ reorder := by
    funext p
    rfl
  have hunreorder0 : unreorder 0 = (0 : Raw) := by
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · rfl
  have hreorder0 : reorder 0 = (0 : Source) := by
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · rfl
  have hsourceDiff : DifferentiableAt ℝ source 0 := by
    rw [hsourceEq]
    have hincrementDiffAt : DifferentiableAt ℝ increment (unreorder 0) := by
      rw [hunreorder0]
      exact hincrementDiff
    exact hincrementDiffAt.comp 0 hunreorderDiff
  have hsourceDeriv : fderiv ℝ source 0 = 0 := by
    simpa only [source] using
      fderiv_sixNodeSignedEndpointParameterizedFactorNormalReturnIncrement_eq_zero
        (pivot := pivot) hlam hbaseGamma hbaseBeta hbaseRetained hsum
          hdet henergy hdetNext henergyNext hfixed
  have hsource0 : source 0 = 0 := by
    simp [source, hreturn]
  change increment 0 = 0 ∧ fderiv ℝ increment 0 = 0
  constructor
  · rw [hincrementEq, Function.comp_apply, hreorder0]
    exact hsource0
  · have hsourceDiffAt : DifferentiableAt ℝ source (reorder 0) := by
      rw [hreorder0]
      exact hsourceDiff
    have hcomp := fderiv_comp 0 hsourceDiffAt hreorderDiff
    rw [hreorder0, hsourceDeriv] at hcomp
    rw [hincrementEq]
    exact hcomp.trans (ContinuousLinearMap.zero_comp _)

end

end ProofProject
