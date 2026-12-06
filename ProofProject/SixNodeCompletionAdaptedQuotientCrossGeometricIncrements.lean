module

public import ProofProject.SixNodeCompletionAdaptedQuotientGeometricSampler

@[expose] public section


/-!
# Cross-root increments at each exceptional scale

The ordinary geometric increment module controls the root adjacent to the
exceptional face. The same current-to-return normal form also controls the
other labelled root: its primary term is exactly the `d*|a|` term of the
exceptional parameter scale, while its transverse term is absorbed by the
`v*q^2` tail term. This module gives that complementary estimate and then
adds the completion pseudo-orbit error.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

set_option maxHeartbeats 1200000

namespace SixNodePseudoOrbitFactorSequenceData

/-- On an upper exceptional tail, the exact-return lower-root increment has
the upper size. -/
theorem exists_eventually_abs_rhoReturn_sub_rho_le_upperAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hcoefficient : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientRho n| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |rhoReturn n - rho n| ≤ C *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  obtain ⟨B, hB, hcoefficient⟩ := hcoefficient
  obtain ⟨Cgap, hCgap, hgapMass⟩ :=
    factorData.exists_eventually_upperRootGapWeight_le_omittedMass
      hlam hblock completion hcard
  let width := mu 4 - mu 1
  let lowerWidthSq := (mu 2 - mu 1) ^ 2
  let Cprimary := B
  let Ccross := lowerWidthSq * Cgap * width ^ 2 * uniform.crossBound
  let C := Cprimary + Ccross
  have hwidth : 0 ≤ width := by
    dsimp only [width]
    exact sub_nonneg.mpr
      (hord.2.1.trans (hord.2.2.1.trans hord.2.2.2.1)).le
  have hlowerWidthSq : 0 ≤ lowerWidthSq := by
    dsimp only [lowerWidthSq]
    positivity
  have hCprimary : 0 ≤ Cprimary := hB
  have hCcross : 0 ≤ Ccross := by
    dsimp only [Ccross]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hlowerWidthSq hCgap) (sq_nonneg width))
      uniform.crossBound_nonneg
  have hC : 0 ≤ C := add_nonneg hCprimary hCcross
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcoefficient, hgapMass] with n hc hgapMassN
  let dLower := sixNodeLowerRootGapWeight mu (rho n)
  let dUpper := sixNodeUpperRootGapWeight mu (sigma n)
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let a := factorData.upperExceptionalPhysicalA n
  let q := factorData.upperExceptionalPhysicalQ n
  let S := sixNodeUpperExceptionalAdaptedQuotientParameterScale
    hlam completion hcard N factorData n
  have hdLower : 0 ≤ dLower :=
    (sixNodeLowerRootGapWeight_pos (factorData.root0 n).2.1).le
  have hdUpper : 0 ≤ dUpper :=
    (sixNodeUpperRootGapWeight_pos (factorData.root0 n).2.2).le
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
  have houtside : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hgap : 0 < sigma n - rho n := sub_pos.mpr
    ((factorData.root0 n).2.1.2.trans
      (hord.2.2.1.trans (factorData.root0 n).2.2.1))
  have hgapWidth : sigma n - rho n ≤ width := by
    dsimp only [width, mu]
    linarith [(factorData.root0 n).2.1.1,
      (factorData.root0 n).2.2.2]
  have hgapSq : (sigma n - rho n) ^ 2 ≤ width ^ 2 := by
    nlinarith [hgap.le, hgapWidth]
  have hdLowerWidth : dLower ≤ lowerWidthSq := by
    simpa only [dLower, lowerWidthSq, mu,
      sixNodeLowerRootGapWeight,
      sixNodeUpperExceptionalPivotDissipation] using
        factorData.upperExceptionalPivotDissipation_le_fixedGap_sq n
  have hnormalA : |factorData.lowerIncomingNormal n| = |a| := by
    dsimp only [a,
      SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA]
    simp
  have hnormalQ : factorData.upperIncomingNormal n =
      -(sigma n - rho n) * q := by
    dsimp only [q,
      SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ]
    field_simp [hgap.ne']
  have haScale : dLower * |a| ≤ S := by
    have hsecond : 0 ≤ v * |q| := mul_nonneg hv (abs_nonneg _)
    have htail := factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n
    change dLower * |a| ≤
      dLower * |a| + v * |q| +
        sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n
    linarith
  have hvqSqScale : v * q ^ 2 ≤ S := by
    have hfirst : 0 ≤ dLower * |a| :=
      mul_nonneg hdLower (abs_nonneg _)
    have hsecond : 0 ≤ v * |q| := mul_nonneg hv (abs_nonneg _)
    have htailFirst : 0 ≤ dLower * a ^ 2 :=
      mul_nonneg hdLower (sq_nonneg _)
    change v * q ^ 2 ≤
      dLower * |a| + v * |q| +
        (dLower * a ^ 2 + v * q ^ 2 +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))))
    linarith
  have hprimary :
      |dLower * uniform.normalForm.coefficientRho n *
          factorData.lowerIncomingNormal n| ≤ Cprimary * S := by
    simp only [abs_mul, abs_of_nonneg hdLower, hnormalA]
    calc
      dLower * |uniform.normalForm.coefficientRho n| * |a| ≤
          dLower * B * |a| := by gcongr
      _ = Cprimary * (dLower * |a|) := by
        dsimp only [Cprimary]
        ring
      _ ≤ Cprimary * S :=
        mul_le_mul_of_nonneg_left haScale hCprimary
  have hcross :
      |dLower * dUpper * factorData.upperIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffRho n| ≤ Ccross * S := by
    have hcrossAbs :
        |dLower * dUpper * factorData.upperIncomingNormal n ^ 2 *
            uniform.normalForm.crossCoeffRho n| =
          dLower * dUpper * ((sigma n - rho n) ^ 2 * q ^ 2) *
            |uniform.normalForm.crossCoeffRho n| := by
      rw [hnormalQ]
      simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hdLower,
        abs_of_nonneg hdUpper, abs_of_pos hgap]
      rw [mul_pow]
      rw [sq_abs q]
    rw [hcrossAbs]
    calc
      dLower * dUpper * ((sigma n - rho n) ^ 2 * q ^ 2) *
            |uniform.normalForm.crossCoeffRho n| ≤
          lowerWidthSq * (Cgap * v) * (width ^ 2 * q ^ 2) *
            uniform.crossBound := by
        gcongr
        exact uniform.crossCoeffRho_bound n
      _ = Ccross * (v * q ^ 2) := by
        dsimp only [Ccross]
        ring
      _ ≤ Ccross * S :=
        mul_le_mul_of_nonneg_left hvqSqScale hCcross
  rw [uniform.normalForm.lower_currentToReturn n]
  calc
    |dLower * uniform.normalForm.coefficientRho n *
          factorData.lowerIncomingNormal n +
        dLower * dUpper * factorData.upperIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffRho n| ≤
      |dLower * uniform.normalForm.coefficientRho n *
          factorData.lowerIncomingNormal n| +
        |dLower * dUpper * factorData.upperIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffRho n| := abs_add_le _ _
    _ ≤ Cprimary * S + Ccross * S := add_le_add hprimary hcross
    _ = C * S := by dsimp only [C]; ring

/-- Adding the labelled-root pseudo-orbit defect gives the cross-time lower
root increment at the upper exceptional scale. -/
theorem exists_eventually_abs_rho_succ_sub_rho_le_upperAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hcoefficient : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientRho n| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |rho (n + 1) - rho n| ≤ C *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  obtain ⟨Creturn, hCreturn, hreturn⟩ :=
    factorData.exists_eventually_abs_rhoReturn_sub_rho_le_upperAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform hcoefficient
  obtain ⟨Cerror, hCerror, hrhoError, _⟩ :=
    factorData.exists_eventually_rootCoordinateErrors_le_completionOutsideMass
      hlam hblock completion hcard
  let C := Creturn + Cerror
  have hC : 0 ≤ C := add_nonneg hCreturn hCerror
  refine ⟨C, hC, ?_⟩
  filter_upwards [hreturn, hrhoError] with n hr he
  let S := sixNodeUpperExceptionalAdaptedQuotientParameterScale
    hlam completion hcard N factorData n
  have houtsideScale :
      weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤ S := by
    have hfirst : 0 ≤ sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n *
          |factorData.upperExceptionalPhysicalA n| :=
      mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _)
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := by
      simpa [sixNodeUpperExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
    have hsecond : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n *
          |factorData.upperExceptionalPhysicalQ n| :=
      mul_nonneg hv (abs_nonneg _)
    have htailFirst : 0 ≤ sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n *
          factorData.upperExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have htailSecond : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n *
          factorData.upperExceptionalPhysicalQ n ^ 2 :=
      mul_nonneg hv (sq_nonneg _)
    dsimp only [S, sixNodeUpperExceptionalAdaptedQuotientParameterScale,
      sixNodeUpperExceptionalTailEnergy]
    linarith
  have he' : |rho (n + 1) - rhoReturn n| ≤ Cerror * S :=
    he.trans (mul_le_mul_of_nonneg_left houtsideScale hCerror)
  calc
    |rho (n + 1) - rho n| =
        |(rho (n + 1) - rhoReturn n) + (rhoReturn n - rho n)| := by
      congr 1
      ring
    _ ≤ |rho (n + 1) - rhoReturn n| +
        |rhoReturn n - rho n| := abs_add_le _ _
    _ ≤ Cerror * S + Creturn * S := add_le_add he' hr
    _ = C * S := by dsimp only [C]; ring

/-- On a lower exceptional tail, the exact-return upper-root increment has
the reflected lower size. -/
theorem exists_eventually_abs_sigmaReturn_sub_sigma_le_lowerAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hcoefficient : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientSigma n| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sigmaReturn n - sigma n| ≤ C *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  obtain ⟨B, hB, hcoefficient⟩ := hcoefficient
  obtain ⟨Cgap, hCgap, hgapMass⟩ :=
    factorData.exists_eventually_lowerRootGapWeight_le_omittedMass
      hlam hblock completion hcard
  let width := mu 4 - mu 1
  let upperWidthSq := (mu 4 - mu 3) ^ 2
  let Cprimary := B
  let Ccross := upperWidthSq * Cgap * width ^ 2 * uniform.crossBound
  let C := Cprimary + Ccross
  have hwidth : 0 ≤ width := by
    dsimp only [width]
    exact sub_nonneg.mpr
      (hord.2.1.trans (hord.2.2.1.trans hord.2.2.2.1)).le
  have hupperWidthSq : 0 ≤ upperWidthSq := by
    dsimp only [upperWidthSq]
    positivity
  have hCprimary : 0 ≤ Cprimary := hB
  have hCcross : 0 ≤ Ccross := by
    dsimp only [Ccross]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hupperWidthSq hCgap) (sq_nonneg width))
      uniform.crossBound_nonneg
  have hC : 0 ≤ C := add_nonneg hCprimary hCcross
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcoefficient, hgapMass] with n hc hgapMassN
  let dUpper := sixNodeUpperRootGapWeight mu (sigma n)
  let dLower := sixNodeLowerRootGapWeight mu (rho n)
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let a := factorData.lowerExceptionalPhysicalA n
  let q := factorData.lowerExceptionalPhysicalQ n
  let S := sixNodeLowerExceptionalAdaptedQuotientParameterScale
    hlam completion hcard N factorData n
  have hdUpper : 0 ≤ dUpper :=
    (sixNodeUpperRootGapWeight_pos (factorData.root0 n).2.2).le
  have hdLower : 0 ≤ dLower :=
    (sixNodeLowerRootGapWeight_pos (factorData.root0 n).2.1).le
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
  have houtside : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hgap : 0 < sigma n - rho n := sub_pos.mpr
    ((factorData.root0 n).2.1.2.trans
      (hord.2.2.1.trans (factorData.root0 n).2.2.1))
  have hgapWidth : sigma n - rho n ≤ width := by
    dsimp only [width, mu]
    linarith [(factorData.root0 n).2.1.1,
      (factorData.root0 n).2.2.2]
  have hgapSq : (sigma n - rho n) ^ 2 ≤ width ^ 2 := by
    nlinarith [hgap.le, hgapWidth]
  have hdUpperWidth : dUpper ≤ upperWidthSq := by
    simpa only [dUpper, upperWidthSq, mu,
      sixNodeUpperRootGapWeight,
      sixNodeLowerExceptionalPivotDissipation] using
        factorData.lowerExceptionalPivotDissipation_le_fixedGap_sq n
  have hnormalA : |factorData.upperIncomingNormal n| = |a| := by
    dsimp only [a,
      SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA]
    simp
  have hnormalQ : factorData.lowerIncomingNormal n =
      -(sigma n - rho n) * q := by
    dsimp only [q,
      SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ]
    field_simp [hgap.ne']
  have haScale : dUpper * |a| ≤ S := by
    have hsecond : 0 ≤ v * |q| := mul_nonneg hv (abs_nonneg _)
    have htail := factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n
    change dUpper * |a| ≤
      dUpper * |a| + v * |q| +
        sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n
    linarith
  have hvqSqScale : v * q ^ 2 ≤ S := by
    have hfirst : 0 ≤ dUpper * |a| :=
      mul_nonneg hdUpper (abs_nonneg _)
    have hsecond : 0 ≤ v * |q| := mul_nonneg hv (abs_nonneg _)
    have htailFirst : 0 ≤ dUpper * a ^ 2 :=
      mul_nonneg hdUpper (sq_nonneg _)
    change v * q ^ 2 ≤
      dUpper * |a| + v * |q| +
        (dUpper * a ^ 2 + v * q ^ 2 +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))))
    linarith
  have hprimary :
      |dUpper * uniform.normalForm.coefficientSigma n *
          factorData.upperIncomingNormal n| ≤ Cprimary * S := by
    simp only [abs_mul, abs_of_nonneg hdUpper, hnormalA]
    calc
      dUpper * |uniform.normalForm.coefficientSigma n| * |a| ≤
          dUpper * B * |a| := by gcongr
      _ = Cprimary * (dUpper * |a|) := by
        dsimp only [Cprimary]
        ring
      _ ≤ Cprimary * S :=
        mul_le_mul_of_nonneg_left haScale hCprimary
  have hcross :
      |dUpper * dLower * factorData.lowerIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffSigma n| ≤ Ccross * S := by
    have hcrossAbs :
        |dUpper * dLower * factorData.lowerIncomingNormal n ^ 2 *
            uniform.normalForm.crossCoeffSigma n| =
          dUpper * dLower * ((sigma n - rho n) ^ 2 * q ^ 2) *
            |uniform.normalForm.crossCoeffSigma n| := by
      rw [hnormalQ]
      simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hdUpper,
        abs_of_nonneg hdLower, abs_of_pos hgap]
      rw [mul_pow]
      rw [sq_abs q]
    rw [hcrossAbs]
    calc
      dUpper * dLower * ((sigma n - rho n) ^ 2 * q ^ 2) *
            |uniform.normalForm.crossCoeffSigma n| ≤
          upperWidthSq * (Cgap * v) * (width ^ 2 * q ^ 2) *
            uniform.crossBound := by
        gcongr
        exact uniform.crossCoeffSigma_bound n
      _ = Ccross * (v * q ^ 2) := by
        dsimp only [Ccross]
        ring
      _ ≤ Ccross * S :=
        mul_le_mul_of_nonneg_left hvqSqScale hCcross
  rw [uniform.normalForm.upper_currentToReturn n]
  calc
    |dUpper * uniform.normalForm.coefficientSigma n *
          factorData.upperIncomingNormal n +
        dUpper * dLower * factorData.lowerIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffSigma n| ≤
      |dUpper * uniform.normalForm.coefficientSigma n *
          factorData.upperIncomingNormal n| +
        |dUpper * dLower * factorData.lowerIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffSigma n| := abs_add_le _ _
    _ ≤ Cprimary * S + Ccross * S := add_le_add hprimary hcross
    _ = C * S := by dsimp only [C]; ring

/-- Adding the labelled-root pseudo-orbit defect gives the cross-time upper
root increment at the lower exceptional scale. -/
theorem exists_eventually_abs_sigma_succ_sub_sigma_le_lowerAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hcoefficient : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientSigma n| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sigma (n + 1) - sigma n| ≤ C *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  obtain ⟨Creturn, hCreturn, hreturn⟩ :=
    factorData.exists_eventually_abs_sigmaReturn_sub_sigma_le_lowerAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform hcoefficient
  obtain ⟨Cerror, hCerror, _, hsigmaError⟩ :=
    factorData.exists_eventually_rootCoordinateErrors_le_completionOutsideMass
      hlam hblock completion hcard
  let C := Creturn + Cerror
  have hC : 0 ≤ C := add_nonneg hCreturn hCerror
  refine ⟨C, hC, ?_⟩
  filter_upwards [hreturn, hsigmaError] with n hr he
  let S := sixNodeLowerExceptionalAdaptedQuotientParameterScale
    hlam completion hcard N factorData n
  have houtsideScale :
      weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤ S := by
    have hfirst : 0 ≤ sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n *
          |factorData.lowerExceptionalPhysicalA n| :=
      mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _)
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := by
      simpa [sixNodeLowerExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
    have hsecond : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n *
          |factorData.lowerExceptionalPhysicalQ n| :=
      mul_nonneg hv (abs_nonneg _)
    have htailFirst : 0 ≤ sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n *
          factorData.lowerExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have htailSecond : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n *
          factorData.lowerExceptionalPhysicalQ n ^ 2 :=
      mul_nonneg hv (sq_nonneg _)
    dsimp only [S, sixNodeLowerExceptionalAdaptedQuotientParameterScale,
      sixNodeLowerExceptionalTailEnergy]
    linarith
  have he' : |sigma (n + 1) - sigmaReturn n| ≤ Cerror * S :=
    he.trans (mul_le_mul_of_nonneg_left houtsideScale hCerror)
  calc
    |sigma (n + 1) - sigma n| =
        |(sigma (n + 1) - sigmaReturn n) +
          (sigmaReturn n - sigma n)| := by
      congr 1
      ring
    _ ≤ |sigma (n + 1) - sigmaReturn n| +
        |sigmaReturn n - sigma n| := abs_add_le _ _
    _ ≤ Cerror * S + Creturn * S := add_le_add he' hr
    _ = C * S := by dsimp only [C]; ring

end SixNodePseudoOrbitFactorSequenceData

open SixNodePseudoOrbitFactorSequenceData

/-- A bounded completion-tail normal form controls the complementary root at
each exceptional scale on the original (unshifted) sequence. -/
theorem
    SixNodeCompletionBoundedNormalFormTailSampler.exists_eventually_crossRootIncrements_le_AdaptedQuotientParameterScales
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ CrhoUpper CsigmaLower : ℝ,
      0 ≤ CrhoUpper ∧ 0 ≤ CsigmaLower ∧
      (∀ᶠ n in atTop,
        |rho (n + 1) - rho n| ≤ CrhoUpper *
          sixNodeUpperExceptionalAdaptedQuotientParameterScale
            hlam completion hcard N factorData n) ∧
      ∀ᶠ n in atTop,
        |sigma (n + 1) - sigma n| ≤ CsigmaLower *
          sixNodeLowerExceptionalAdaptedQuotientParameterScale
            hlam completion hcard N factorData n := by
  obtain ⟨M, uniform, B, hB, hcoeffRho, hcoeffSigma⟩ := sampler factorData
  let factorM := factorData.completionTail hlam completion hcard M
  obtain ⟨CrhoUpper, hCrhoUpper, hrhoM⟩ :=
    factorM.exists_eventually_abs_rho_succ_sub_rho_le_upperAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform
        ⟨B, hB, Eventually.of_forall hcoeffRho⟩
  obtain ⟨CsigmaLower, hCsigmaLower, hsigmaM⟩ :=
    factorM.exists_eventually_abs_sigma_succ_sub_sigma_le_lowerAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform
        ⟨B, hB, Eventually.of_forall hcoeffSigma⟩
  have hrhoShift : ∀ᶠ n in atTop,
      |rho (M + n + 1) - rho (M + n)| ≤ CrhoUpper *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData (M + n) := by
    simpa only [factorM,
      completionTail_upperExceptionalAdaptedQuotientParameterScale,
      Nat.add_assoc] using hrhoM
  have hsigmaShift : ∀ᶠ n in atTop,
      |sigma (M + n + 1) - sigma (M + n)| ≤ CsigmaLower *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData (M + n) := by
    simpa only [factorM,
      completionTail_lowerExceptionalAdaptedQuotientParameterScale,
      Nat.add_assoc] using hsigmaM
  obtain ⟨Krho, hKrho⟩ := eventually_atTop.mp hrhoShift
  obtain ⟨Ksigma, hKsigma⟩ := eventually_atTop.mp hsigmaShift
  refine ⟨CrhoUpper, CsigmaLower, hCrhoUpper, hCsigmaLower, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨M + Krho, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ n)
    have hk : Krho ≤ k := by omega
    simpa only [Nat.add_assoc] using hKrho k hk
  · refine eventually_atTop.mpr ⟨M + Ksigma, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ n)
    have hk : Ksigma ≤ k := by omega
    simpa only [Nat.add_assoc] using hKsigma k hk

end

end ProofProject
