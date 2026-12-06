module

public import ProofProject.SixNodeCompletionLinearPseudoDefect
public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicEllIncrement
public import ProofProject.SixNodeEndpointRecoveryUnitBounds

@[expose] public section


/-!
# Geometric parameter increments at the scale

This file joins the exact six-node current/return normal form to the
pointwise completion pseudo-defect estimates. Its first two lemmas make
the endpoint-safe comparison between a moving root-gap weight and
the corresponding omitted mass. These comparisons are uniform and do not
divide by a vanishing root gap.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

set_option maxHeartbeats 1200000

namespace SixNodePseudoOrbitFactorSequenceData

@[simp]
theorem completionTail_upperExceptionalAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (M n : ℕ) :
    sixNodeUpperExceptionalAdaptedQuotientParameterScale
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeUpperExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeUpperExceptionalAdaptedQuotientParameterScale,
    sixNodeUpperExceptionalPivotDissipation]

@[simp]
theorem completionTail_lowerExceptionalAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (M n : ℕ) :
    sixNodeLowerExceptionalAdaptedQuotientParameterScale
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeLowerExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeLowerExceptionalAdaptedQuotientParameterScale,
    sixNodeLowerExceptionalPivotDissipation]

/-- On every sufficiently late upper-face block, the upper root-gap weight
is bounded by the omitted endpoint mass. -/
theorem exists_eventually_upperRootGapWeight_le_omittedMass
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sixNodeUpperRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (sigma n) ≤
        C * sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨delta, energy, hdelta, henergy, hregular⟩ :=
    completion.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hcurrent : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat N).eventually hregular
    simpa only [w, mu, Function.comp_def, Nat.add_comm] using
      h.mono fun _ hn ↦ hn.1
  obtain ⟨B, hB, hphaseBound⟩ :=
    SixNodeCanonicalThreeStepData.exists_threeStepWeightPhase_bound_regularCompact
      mu hdelta
  let unitMin :=
    energy * (-sixNodeNodalWeight mu 4) * (mu 4 - mu 2) /
      (B * (mu 4 - mu 3))
  have hunitMin : 0 < unitMin := by
    dsimp only [unitMin]
    exact div_pos
      (mul_pos
        (mul_pos henergy (neg_pos.mpr (sixNodeNodalWeight_four_neg hord)))
        (sub_pos.mpr (hord.2.2.1.trans hord.2.2.2.1)))
      (mul_pos hB (sub_pos.mpr hord.2.2.2.1))
  let C := unitMin⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr hunitMin.le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcurrent] with n hn
  let block := factorData.block n
  have hphaseEnergy : energy ≤ block.phase0.energy := by
    rw [block.phase0_canonical.energy_eq]
    simpa only [block, w, mu, sixNodeCanonicalWeightOrbit] using hn.1.2
  have hphaseEval : |block.phase0.cubic.eval (mu 4)| ≤ B := by
    have h := (hphaseBound (w n) hn.1).1 4
    rw [block.phase0_canonical.cubic_eq, sixNodeCanonicalCubic_eval]
    simpa only [block, w, mu, sixNodeCanonicalWeightOrbit] using h
  have hfactor : block.phase0.secondKind =
      (X - Polynomial.C (rho n)) * (X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      block.phase0.secondKind_monic (factorData.root0 n).1
  have hK : block.phase0.secondKind.eval (mu 4) ≠ 0 :=
    block.phaseZero_secondKind_eval_node_ne_zero hord (factorData.root0 n) 4
  have hcubic := block.phaseZero_cubic_eval_node_ne_zero 4
    (sixNodeNodalWeight_four_neg hord).ne hK
  have hweight : 0 < block.phase0.weight 4 := by
    rw [congrFun block.phase0_canonical.weight_eq 4]
    simpa only [block, w, mu, sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4
  have hunitPos : 0 <
      sixNodeUpperRightEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) :=
    sixNodeUpperRightEndpointRecoveryUnit_pos block.phase0 hfactor hcubic
      hweight (factorData.root0 n).2.2
  have hunit : unitMin ≤
      sixNodeUpperRightEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) :=
    sixNodeUpperRightEndpointRecoveryUnit_lowerBound hord block.phase0
      (factorData.root0 n).2.1 (factorData.root0 n).2.2
      henergy hphaseEnergy hB hphaseEval hunitPos
  let d := sixNodeUpperRootGapWeight mu (sigma n)
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  have hd : 0 ≤ d :=
    (sixNodeUpperRootGapWeight_pos (factorData.root0 n).2.2).le
  have hvEq : v = d *
      sixNodeUpperRightEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) := by
    have h := block.phase0.weight_four_eq_upperGap_mul_rightEndpointUnit
      hfactor hcubic (factorData.root0 n).2.2.1.ne'
    rw [congrFun block.phase0_canonical.weight_eq 4] at h
    simpa only [v, d, block, w, mu, sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h
  have hdu : unitMin * d ≤ v := by
    rw [hvEq]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hunit hd
  calc
    sixNodeUpperRootGapWeight mu (sigma n) = C * (unitMin * d) := by
      dsimp only [C, d]
      field_simp [hunitMin.ne']
    _ ≤ C * v := mul_le_mul_of_nonneg_left hdu hC
    _ = C * sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := rfl

/-- Reflected endpoint-safe comparison for the lower root gap. -/
theorem exists_eventually_lowerRootGapWeight_le_omittedMass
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) ≤
        C * sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨delta, energy, hdelta, henergy, hregular⟩ :=
    completion.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hcurrent : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat N).eventually hregular
    simpa only [w, mu, Function.comp_def, Nat.add_comm] using
      h.mono fun _ hn ↦ hn.1
  obtain ⟨B, hB, hphaseBound⟩ :=
    SixNodeCanonicalThreeStepData.exists_threeStepWeightPhase_bound_regularCompact
      mu hdelta
  let unitMin :=
    energy * sixNodeNodalWeight mu 1 * (mu 3 - mu 1) /
      (B * (mu 2 - mu 1))
  have hunitMin : 0 < unitMin := by
    dsimp only [unitMin]
    exact div_pos
      (mul_pos
        (mul_pos henergy (sixNodeNodalWeight_one_pos hord))
        (sub_pos.mpr (hord.2.1.trans hord.2.2.1)))
      (mul_pos hB (sub_pos.mpr hord.2.1))
  let C := unitMin⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr hunitMin.le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcurrent] with n hn
  let block := factorData.block n
  have hphaseEnergy : energy ≤ block.phase0.energy := by
    rw [block.phase0_canonical.energy_eq]
    simpa only [block, w, mu, sixNodeCanonicalWeightOrbit] using hn.1.2
  have hphaseEval : |block.phase0.cubic.eval (mu 1)| ≤ B := by
    have h := (hphaseBound (w n) hn.1).1 1
    rw [block.phase0_canonical.cubic_eq, sixNodeCanonicalCubic_eval]
    simpa only [block, w, mu, sixNodeCanonicalWeightOrbit] using h
  have hfactor : block.phase0.secondKind =
      (X - Polynomial.C (rho n)) * (X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      block.phase0.secondKind_monic (factorData.root0 n).1
  have hK : block.phase0.secondKind.eval (mu 1) ≠ 0 :=
    block.phaseZero_secondKind_eval_node_ne_zero hord (factorData.root0 n) 1
  have hcubic := block.phaseZero_cubic_eval_node_ne_zero 1
    (sixNodeNodalWeight_one_pos hord).ne' hK
  have hweight : 0 < block.phase0.weight 1 := by
    rw [congrFun block.phase0_canonical.weight_eq 1]
    simpa only [block, w, mu, sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1
  have hunitPos : 0 <
      sixNodeLowerLeftEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) :=
    sixNodeLowerLeftEndpointRecoveryUnit_pos block.phase0 hfactor hcubic
      hweight (factorData.root0 n).2.1
  have hunit : unitMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) :=
    sixNodeLowerLeftEndpointRecoveryUnit_lowerBound hord block.phase0
      (factorData.root0 n).2.1 (factorData.root0 n).2.2
      henergy hphaseEnergy hB hphaseEval hunitPos
  let d := sixNodeLowerRootGapWeight mu (rho n)
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  have hd : 0 ≤ d :=
    (sixNodeLowerRootGapWeight_pos (factorData.root0 n).2.1).le
  have hvEq : v = d *
      sixNodeLowerLeftEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) := by
    have h := block.phase0.weight_one_eq_lowerGap_mul_leftEndpointUnit
      hfactor hcubic (factorData.root0 n).2.1.2.ne
    rw [congrFun block.phase0_canonical.weight_eq 1] at h
    simpa only [v, d, block, w, mu, sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h
  have hdu : unitMin * d ≤ v := by
    rw [hvEq]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hunit hd
  calc
    sixNodeLowerRootGapWeight mu (rho n) = C * (unitMin * d) := by
      dsimp only [C, d]
      field_simp [hunitMin.ne']
    _ ≤ C * v := mul_le_mul_of_nonneg_left hdu hC
    _ = C * sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := rfl

/-- An exact-return upper-root increment has the upper exceptional
size once the primary coefficient is eventually bounded. -/
theorem exists_eventually_abs_sigmaReturn_sub_sigma_le_upperAdaptedQuotientParameterScale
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
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  obtain ⟨B, hB, hcoefficient⟩ := hcoefficient
  obtain ⟨Cgap, hCgap, hgapMass⟩ :=
    factorData.exists_eventually_upperRootGapWeight_le_omittedMass
      hlam hblock completion hcard
  let width := mu 4 - mu 1
  let upperWidthSq := (mu 4 - mu 3) ^ 2
  have hwidth : 0 ≤ width := by
    apply sub_nonneg.mpr
    exact (hord.2.1.trans (hord.2.2.1.trans hord.2.2.2.1)).le
  have hupperWidthSq : 0 ≤ upperWidthSq := sq_nonneg _
  let Cprimary := B * width * Cgap
  let Ccross := upperWidthSq * uniform.crossBound
  let C := Cprimary + Ccross
  have hCprimary : 0 ≤ Cprimary := by
    dsimp only [Cprimary]
    exact mul_nonneg (mul_nonneg hB hwidth) hCgap
  have hCcross : 0 ≤ Ccross := by
    dsimp only [Ccross]
    exact mul_nonneg hupperWidthSq uniform.crossBound_nonneg
  have hC : 0 ≤ C := add_nonneg hCprimary hCcross
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcoefficient, hgapMass] with n hc hgapMassN
  let dUpper := sixNodeUpperRootGapWeight mu (sigma n)
  let dLower := sixNodeLowerRootGapWeight mu (rho n)
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let a := factorData.upperExceptionalPhysicalA n
  let q := factorData.upperExceptionalPhysicalQ n
  let S := sixNodeUpperExceptionalAdaptedQuotientParameterScale
    hlam completion hcard N factorData n
  have hdUpper : 0 ≤ dUpper :=
    (sixNodeUpperRootGapWeight_pos (factorData.root0 n).2.2).le
  have hdLower : 0 ≤ dLower :=
    (sixNodeLowerRootGapWeight_pos (factorData.root0 n).2.1).le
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
  have hdUpperWidth : dUpper ≤ upperWidthSq := by
    simpa only [dUpper, upperWidthSq, mu,
      sixNodeUpperRootGapWeight,
      sixNodeLowerExceptionalPivotDissipation] using
        factorData.lowerExceptionalPivotDissipation_le_fixedGap_sq n
  have hqEq : factorData.upperIncomingNormal n =
      -(sigma n - rho n) * q := by
    dsimp only [q,
      SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ]
    field_simp [hgap.ne']
  have haSq : factorData.lowerIncomingNormal n ^ 2 = a ^ 2 := by
    dsimp only [a,
      SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA]
    ring
  have hqScale : v * |q| ≤ S := by
    have hfirst : 0 ≤
        sixNodeUpperExceptionalPivotDissipation mu rho n * |a| :=
      mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _)
    have htail := factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n
    change v * |q| ≤
      sixNodeUpperExceptionalPivotDissipation mu rho n * |a| +
        v * |q| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n
    linarith
  have haScale : dLower * a ^ 2 ≤ S := by
    have hvqSq : 0 ≤ v * q ^ 2 := mul_nonneg hv (sq_nonneg _)
    have hfirst : 0 ≤
        sixNodeUpperExceptionalPivotDissipation mu rho n * |a| :=
      mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _)
    have hsecond : 0 ≤ v * |q| := mul_nonneg hv (abs_nonneg _)
    change dLower * a ^ 2 ≤
      sixNodeUpperExceptionalPivotDissipation mu rho n * |a| +
        v * |q| +
          (dLower * a ^ 2 + v * q ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n)))))
    linarith
  have hprimary :
      |dUpper * uniform.normalForm.coefficientSigma n *
          factorData.upperIncomingNormal n| ≤ Cprimary * S := by
    rw [hqEq]
    calc
      |dUpper * uniform.normalForm.coefficientSigma n *
          (-(sigma n - rho n) * q)| =
          dUpper * |uniform.normalForm.coefficientSigma n| *
            ((sigma n - rho n) * |q|) := by
        simp only [abs_mul, abs_neg, abs_of_nonneg hdUpper,
          abs_of_pos hgap]
      _ ≤ (Cgap * v) * B * (width * |q|) := by
        gcongr
      _ = Cprimary * (v * |q|) := by
        dsimp only [Cprimary]
        ring
      _ ≤ Cprimary * S :=
        mul_le_mul_of_nonneg_left hqScale hCprimary
  have hcross :
      |dUpper * dLower * factorData.lowerIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffSigma n| ≤ Ccross * S := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hdUpper,
      abs_of_nonneg hdLower]
    rw [sq_abs, haSq]
    calc
      dUpper * dLower * a ^ 2 *
            |uniform.normalForm.crossCoeffSigma n| ≤
          upperWidthSq * dLower * a ^ 2 * uniform.crossBound := by
        gcongr
        exact uniform.crossCoeffSigma_bound n
      _ = Ccross * (dLower * a ^ 2) := by
        dsimp only [Ccross]
        ring
      _ ≤ Ccross * S := mul_le_mul_of_nonneg_left haScale hCcross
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

/-- Adding the completion pseudo-orbit error gives the actual cross-time
upper-root increment at the same scale. -/
theorem exists_eventually_abs_sigma_succ_sub_sigma_le_upperAdaptedQuotientParameterScale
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
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  obtain ⟨Creturn, hCreturn, hreturn⟩ :=
    factorData.exists_eventually_abs_sigmaReturn_sub_sigma_le_upperAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform hcoefficient
  obtain ⟨Cerror, hCerror, _hrhoError, hsigmaError⟩ :=
    factorData.exists_eventually_rootCoordinateErrors_le_completionOutsideMass
      hlam hblock completion hcard
  let C := Creturn + Cerror
  have hC : 0 ≤ C := add_nonneg hCreturn hCerror
  refine ⟨C, hC, ?_⟩
  filter_upwards [hreturn, hsigmaError] with n hr he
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

/-- Reflected exact-return lower-root increment estimate. -/
theorem exists_eventually_abs_rhoReturn_sub_rho_le_lowerAdaptedQuotientParameterScale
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
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  obtain ⟨B, hB, hcoefficient⟩ := hcoefficient
  obtain ⟨Cgap, hCgap, hgapMass⟩ :=
    factorData.exists_eventually_lowerRootGapWeight_le_omittedMass
      hlam hblock completion hcard
  let width := mu 4 - mu 1
  let lowerWidthSq := (mu 2 - mu 1) ^ 2
  have hwidth : 0 ≤ width := by
    apply sub_nonneg.mpr
    exact (hord.2.1.trans (hord.2.2.1.trans hord.2.2.2.1)).le
  have hlowerWidthSq : 0 ≤ lowerWidthSq := sq_nonneg _
  let Cprimary := B * width * Cgap
  let Ccross := lowerWidthSq * uniform.crossBound
  let C := Cprimary + Ccross
  have hCprimary : 0 ≤ Cprimary := by
    dsimp only [Cprimary]
    exact mul_nonneg (mul_nonneg hB hwidth) hCgap
  have hCcross : 0 ≤ Ccross := by
    dsimp only [Ccross]
    exact mul_nonneg hlowerWidthSq uniform.crossBound_nonneg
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
  have hdLowerWidth : dLower ≤ lowerWidthSq := by
    simpa only [dLower, lowerWidthSq, mu,
      sixNodeLowerRootGapWeight,
      sixNodeUpperExceptionalPivotDissipation] using
        factorData.upperExceptionalPivotDissipation_le_fixedGap_sq n
  have hqEq : factorData.lowerIncomingNormal n =
      -(sigma n - rho n) * q := by
    dsimp only [q,
      SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ]
    field_simp [hgap.ne']
  have haSq : factorData.upperIncomingNormal n ^ 2 = a ^ 2 := by
    dsimp only [a,
      SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA]
    ring
  have hqScale : v * |q| ≤ S := by
    have hfirst : 0 ≤
        sixNodeLowerExceptionalPivotDissipation mu sigma n * |a| :=
      mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _)
    have htail := factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n
    change v * |q| ≤
      sixNodeLowerExceptionalPivotDissipation mu sigma n * |a| +
        v * |q| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n
    linarith
  have haScale : dUpper * a ^ 2 ≤ S := by
    have hvqSq : 0 ≤ v * q ^ 2 := mul_nonneg hv (sq_nonneg _)
    have hfirst : 0 ≤
        sixNodeLowerExceptionalPivotDissipation mu sigma n * |a| :=
      mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _)
    have hsecond : 0 ≤ v * |q| := mul_nonneg hv (abs_nonneg _)
    change dUpper * a ^ 2 ≤
      sixNodeLowerExceptionalPivotDissipation mu sigma n * |a| +
        v * |q| +
          (dUpper * a ^ 2 + v * q ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n)))))
    linarith
  have hprimary :
      |dLower * uniform.normalForm.coefficientRho n *
          factorData.lowerIncomingNormal n| ≤ Cprimary * S := by
    rw [hqEq]
    calc
      |dLower * uniform.normalForm.coefficientRho n *
          (-(sigma n - rho n) * q)| =
          dLower * |uniform.normalForm.coefficientRho n| *
            ((sigma n - rho n) * |q|) := by
        simp only [abs_mul, abs_neg, abs_of_nonneg hdLower,
          abs_of_pos hgap]
      _ ≤ (Cgap * v) * B * (width * |q|) := by
        gcongr
      _ = Cprimary * (v * |q|) := by
        dsimp only [Cprimary]
        ring
      _ ≤ Cprimary * S :=
        mul_le_mul_of_nonneg_left hqScale hCprimary
  have hcross :
      |dLower * dUpper * factorData.upperIncomingNormal n ^ 2 *
          uniform.normalForm.crossCoeffRho n| ≤ Ccross * S := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hdLower,
      abs_of_nonneg hdUpper]
    rw [sq_abs, haSq]
    calc
      dLower * dUpper * a ^ 2 *
            |uniform.normalForm.crossCoeffRho n| ≤
          lowerWidthSq * dUpper * a ^ 2 * uniform.crossBound := by
        gcongr
        exact uniform.crossCoeffRho_bound n
      _ = Ccross * (dUpper * a ^ 2) := by
        dsimp only [Ccross]
        ring
      _ ≤ Ccross * S := mul_le_mul_of_nonneg_left haScale hCcross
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

/-- Reflected actual cross-time root increment estimate. -/
theorem exists_eventually_abs_rho_succ_sub_rho_le_lowerAdaptedQuotientParameterScale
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
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  obtain ⟨Creturn, hCreturn, hreturn⟩ :=
    factorData.exists_eventually_abs_rhoReturn_sub_rho_le_lowerAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform hcoefficient
  obtain ⟨Cerror, hCerror, hrhoError, _hsigmaError⟩ :=
    factorData.exists_eventually_rootCoordinateErrors_le_completionOutsideMass
      hlam hblock completion hcard
  let C := Creturn + Cerror
  have hC : 0 ≤ C := add_nonneg hCreturn hCerror
  refine ⟨C, hC, ?_⟩
  filter_upwards [hreturn, hrhoError] with n hr he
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
  have he' : |rho (n + 1) - rhoReturn n| ≤ Cerror * S :=
    he.trans (mul_le_mul_of_nonneg_left houtsideScale hCerror)
  calc
    |rho (n + 1) - rho n| =
        |(rho (n + 1) - rhoReturn n) +
          (rhoReturn n - rho n)| := by
      congr 1
      ring
    _ ≤ |rho (n + 1) - rhoReturn n| +
        |rhoReturn n - rho n| := abs_add_le _ _
    _ ≤ Cerror * S + Creturn * S := add_le_add he' hr
    _ = C * S := by dsimp only [C]; ring

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
