module

public import ProofProject.SixNodeCompletionPseudoOrbitRecurrence
public import ProofProject.SixNodeOrbitJointBoundaryControl

@[expose] public section


/-!
# Current-to-return divided root control for a six-node completion block

The existing boundary-divided structures are phrased for an exact orbit, so
their root increment is `rho (n + 1) - rho n`.  A completion retraction is
only a pseudo-orbit.  Its exact within-block increment is instead
`rhoReturn n - rho n`; the difference between `rhoReturn n` and
`rho (n + 1)` is handled later as the summable labelled-root error.

This file supplies the exact adapter for that distinction.  The only
remaining input is the same analytic boundary division as in the exact-orbit
module, now stated for the current-to-return increments of independent
canonical blocks.  From it we construct the exact
`CurrentReturnRootNormalForm`, retaining uniform coefficient signs and cross
bounds.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

namespace SixNodePseudoOrbitFactorSequenceData

/-- The sharp boundary-divided estimates for the exact return of each
independent pseudo-orbit block.  This is the current-to-return counterpart of
`SixNodeOrbitMovingBaseChartData.UniformDividedRootIncrementEstimates`.

The two remainder estimates, rather than an a priori choice of cross
coefficients, are the minimal analytic content. -/
structure CurrentReturnDividedRootIncrementEstimates
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) where
  coefficientRho : ℕ → ℝ
  coefficientSigma : ℕ → ℝ
  lowerRate : ℝ
  upperRate : ℝ
  crossBound : ℝ
  lowerRate_pos : 0 < lowerRate
  upperRate_pos : 0 < upperRate
  crossBound_nonneg : 0 ≤ crossBound
  coefficientRho_le : ∀ n, coefficientRho n ≤ -lowerRate
  coefficientSigma_ge : ∀ n, upperRate ≤ coefficientSigma n
  lower_remainder_bound : ∀ n,
    |(rhoReturn n - rho n) -
        sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
          data.lowerIncomingNormal n| ≤
      crossBound * sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2
  upper_remainder_bound : ∀ n,
    |(sigmaReturn n - sigma n) -
        sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
          data.upperIncomingNormal n| ≤
      crossBound * sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2

/-- A `CurrentReturnRootNormalForm` together with the quantitative fields
which its convergence consumers need. -/
structure UniformCurrentReturnRootNormalForm
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) where
  normalForm : CurrentReturnRootNormalForm data
  lowerRate : ℝ
  upperRate : ℝ
  crossBound : ℝ
  lowerRate_pos : 0 < lowerRate
  upperRate_pos : 0 < upperRate
  crossBound_nonneg : 0 ≤ crossBound
  coefficientRho_le : ∀ n,
    normalForm.coefficientRho n ≤ -lowerRate
  coefficientSigma_ge : ∀ n,
    upperRate ≤ normalForm.coefficientSigma n
  crossCoeffRho_bound : ∀ n,
    |normalForm.crossCoeffRho n| ≤ crossBound
  crossCoeffSigma_bound : ∀ n,
    |normalForm.crossCoeffSigma n| ≤ crossBound

/-- The divided remainder inequalities construct the exact current-to-return
normal form.  At a zero transverse normal the corresponding estimate forces
the residual to vanish; away from that face, divide by the three positive
factors. -/
theorem nonempty_uniformCurrentReturnRootNormalForm_of_dividedEstimates
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (estimates : CurrentReturnDividedRootIncrementEstimates hord data) :
    Nonempty (UniformCurrentReturnRootNormalForm hord data) := by
  let residualRho : ℕ → ℝ := fun n ↦
    (rhoReturn n - rho n) -
      sixNodeLowerRootGapWeight lam (rho n) *
        estimates.coefficientRho n * data.lowerIncomingNormal n
  let residualSigma : ℕ → ℝ := fun n ↦
    (sigmaReturn n - sigma n) -
      sixNodeUpperRootGapWeight lam (sigma n) *
        estimates.coefficientSigma n * data.upperIncomingNormal n
  let crossCoeffRho : ℕ → ℝ := fun n ↦
    if data.upperIncomingNormal n = 0 then 0
    else residualRho n /
      (sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2)
  let crossCoeffSigma : ℕ → ℝ := fun n ↦
    if data.lowerIncomingNormal n = 0 then 0
    else residualSigma n /
      (sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2)
  have hcrossRho (n : ℕ) :
      |crossCoeffRho n| ≤ estimates.crossBound := by
    by_cases hz : data.upperIncomingNormal n = 0
    · simp [crossCoeffRho, hz, estimates.crossBound_nonneg]
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hzsq : 0 < data.upperIncomingNormal n ^ 2 :=
        sq_pos_of_ne_zero hz
      have hden : 0 <
          sixNodeLowerRootGapWeight lam (rho n) *
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 :=
        mul_pos (mul_pos hdRho hdSigma) hzsq
      simp only [crossCoeffRho, if_neg hz]
      rw [abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).2
      simpa [residualRho, mul_assoc] using
        estimates.lower_remainder_bound n
  have hcrossSigma (n : ℕ) :
      |crossCoeffSigma n| ≤ estimates.crossBound := by
    by_cases hz : data.lowerIncomingNormal n = 0
    · simp [crossCoeffSigma, hz, estimates.crossBound_nonneg]
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hzsq : 0 < data.lowerIncomingNormal n ^ 2 :=
        sq_pos_of_ne_zero hz
      have hden : 0 <
          sixNodeUpperRootGapWeight lam (sigma n) *
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 :=
        mul_pos (mul_pos hdSigma hdRho) hzsq
      simp only [crossCoeffSigma, if_neg hz]
      rw [abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).2
      simpa [residualSigma, mul_assoc] using
        estimates.upper_remainder_bound n
  have hlower (n : ℕ) : rhoReturn n - rho n =
      sixNodeLowerRootGapWeight lam (rho n) *
          estimates.coefficientRho n * data.lowerIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * crossCoeffRho n := by
    by_cases hz : data.upperIncomingNormal n = 0
    · have hbound := estimates.lower_remainder_bound n
      have hzero : residualRho n = 0 := by
        have habs : |residualRho n| = 0 := by
          apply le_antisymm
          · simpa [residualRho, hz] using hbound
          · exact abs_nonneg _
        exact abs_eq_zero.mp habs
      simp only [crossCoeffRho, if_pos hz]
      simp only [mul_zero, pow_two, add_zero]
      exact sub_eq_zero.mp hzero
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hden :
          sixNodeLowerRootGapWeight lam (rho n) *
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hdRho.ne' hdSigma.ne')
          (pow_ne_zero 2 hz)
      have hdivide : residualRho n =
          (sixNodeLowerRootGapWeight lam (rho n) *
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2) *
            (residualRho n /
              (sixNodeLowerRootGapWeight lam (rho n) *
                sixNodeUpperRootGapWeight lam (sigma n) *
                  data.upperIncomingNormal n ^ 2)) := by
        field_simp
      simp only [crossCoeffRho, if_neg hz]
      dsimp [residualRho] at hdivide
      linarith
  have hupper (n : ℕ) : sigmaReturn n - sigma n =
      sixNodeUpperRootGapWeight lam (sigma n) *
          estimates.coefficientSigma n * data.upperIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * crossCoeffSigma n := by
    by_cases hz : data.lowerIncomingNormal n = 0
    · have hbound := estimates.upper_remainder_bound n
      have hzero : residualSigma n = 0 := by
        have habs : |residualSigma n| = 0 := by
          apply le_antisymm
          · simpa [residualSigma, hz] using hbound
          · exact abs_nonneg _
        exact abs_eq_zero.mp habs
      simp only [crossCoeffSigma, if_pos hz]
      simp only [mul_zero, pow_two, add_zero]
      exact sub_eq_zero.mp hzero
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hden :
          sixNodeUpperRootGapWeight lam (sigma n) *
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hdSigma.ne' hdRho.ne')
          (pow_ne_zero 2 hz)
      have hdivide : residualSigma n =
          (sixNodeUpperRootGapWeight lam (sigma n) *
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2) *
            (residualSigma n /
              (sixNodeUpperRootGapWeight lam (sigma n) *
                sixNodeLowerRootGapWeight lam (rho n) *
                  data.lowerIncomingNormal n ^ 2)) := by
        field_simp
      simp only [crossCoeffSigma, if_neg hz]
      dsimp [residualSigma] at hdivide
      linarith
  let normalForm : CurrentReturnRootNormalForm data := {
    coefficientRho := estimates.coefficientRho
    coefficientSigma := estimates.coefficientSigma
    crossCoeffRho := crossCoeffRho
    crossCoeffSigma := crossCoeffSigma
    lower_currentToReturn := hlower
    upper_currentToReturn := hupper }
  exact ⟨{
    normalForm := normalForm
    lowerRate := estimates.lowerRate
    upperRate := estimates.upperRate
    crossBound := estimates.crossBound
    lowerRate_pos := estimates.lowerRate_pos
    upperRate_pos := estimates.upperRate_pos
    crossBound_nonneg := estimates.crossBound_nonneg
    coefficientRho_le := estimates.coefficientRho_le
    coefficientSigma_ge := estimates.coefficientSigma_ge
    crossCoeffRho_bound := hcrossRho
    crossCoeffSigma_bound := hcrossSigma }⟩

/-- Forgetting the retained quantitative fields gives exactly the structure
consumed by the completion pseudo-orbit convergence theorems. -/
theorem nonempty_currentReturnRootNormalForm_of_dividedEstimates
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (estimates : CurrentReturnDividedRootIncrementEstimates hord data) :
    Nonempty (CurrentReturnRootNormalForm data) := by
  exact (nonempty_uniformCurrentReturnRootNormalForm_of_dividedEstimates
    hord data estimates).map UniformCurrentReturnRootNormalForm.normalForm

/-- The retained unweighted cross-coefficient bound automatically gives the
gap-weighted bound expected by the pseudo-orbit convergence theorem.  The
constant is explicit and depends only on the two fixed spectral interval
widths and the common cross bound. -/
theorem UniformCurrentReturnRootNormalForm.exists_gapWeightedCrossCoeff_bound
    {lam : Fin 6 → ℝ} {hord : SixNodeStrictOrder lam}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (uniform : UniformCurrentReturnRootNormalForm hord data) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n,
        |sixNodeLowerRootGapWeight lam (rho n) *
          uniform.normalForm.crossCoeffRho n| ≤ C) ∧
      (∀ n,
        |sixNodeUpperRootGapWeight lam (sigma n) *
          uniform.normalForm.crossCoeffSigma n| ≤ C) := by
  let C : ℝ := max
    ((lam 2 - lam 1) ^ 2 * uniform.crossBound)
    ((lam 4 - lam 3) ^ 2 * uniform.crossBound)
  have hC : 0 ≤ C := by
    apply le_trans
      (mul_nonneg (sq_nonneg (lam 2 - lam 1))
        uniform.crossBound_nonneg)
    exact le_max_left _ _
  refine ⟨C, hC, ?_, ?_⟩
  · intro n
    have hrho := (data.root0 n).2.1
    have hgap : 0 ≤ sixNodeLowerRootGapWeight lam (rho n) :=
      (sixNodeLowerRootGapWeight_pos hrho).le
    have hwidth :
        sixNodeLowerRootGapWeight lam (rho n) ≤
          (lam 2 - lam 1) ^ 2 := by
      unfold sixNodeLowerRootGapWeight
      have hleft : rho n - lam 1 ≤ lam 2 - lam 1 :=
        sub_le_sub_right hrho.2.le (lam 1)
      have hright : lam 2 - rho n ≤ lam 2 - lam 1 :=
        sub_le_sub_left hrho.1.le (lam 2)
      simpa [pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hrho.2.le) (sub_nonneg.mpr hord.2.1.le)
    rw [abs_mul, abs_of_nonneg hgap]
    have hmul := mul_le_mul hwidth
      (uniform.crossCoeffRho_bound n)
      (abs_nonneg (uniform.normalForm.crossCoeffRho n))
      (sq_nonneg (lam 2 - lam 1))
    exact hmul.trans (by
      dsimp [C]
      exact le_max_left _ _)
  · intro n
    have hsigma := (data.root0 n).2.2
    have hgap : 0 ≤ sixNodeUpperRootGapWeight lam (sigma n) :=
      (sixNodeUpperRootGapWeight_pos hsigma).le
    have hwidth :
        sixNodeUpperRootGapWeight lam (sigma n) ≤
          (lam 4 - lam 3) ^ 2 := by
      unfold sixNodeUpperRootGapWeight
      have hleft : sigma n - lam 3 ≤ lam 4 - lam 3 :=
        sub_le_sub_right hsigma.2.le (lam 3)
      have hright : lam 4 - sigma n ≤ lam 4 - lam 3 :=
        sub_le_sub_left hsigma.1.le (lam 4)
      simpa [pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hsigma.2.le) (sub_nonneg.mpr hord.2.2.2.1.le)
    rw [abs_mul, abs_of_nonneg hgap]
    have hmul := mul_le_mul hwidth
      (uniform.crossCoeffSigma_bound n)
      (abs_nonneg (uniform.normalForm.crossCoeffSigma n))
      (sq_nonneg (lam 4 - lam 3))
    exact hmul.trans (by
      dsimp [C]
      exact le_max_right _ _)

/-- Downstream-compatible consumer of the quantitative current-to-return
normal form.  The coefficient signs and gap-weighted cross bounds are
discharged internally; only the dynamical barrier, weighted
normal summability, and labelled-root pseudo-orbit errors remain as inputs. -/
theorem roots_tendsto_of_uniformCurrentReturnRootNormalForm_and_externalBarrier
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (hord : SixNodeStrictOrder lam)
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (recurrence : NonnegativeReturnedNormalRecurrence data)
    (uniform : UniformCurrentReturnRootNormalForm hord data)
    {N : ℕ}
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ data.lowerIncomingNormal n →
      -data.lowerReturnedNormal n ≤ data.lowerIncomingNormalError n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ data.upperIncomingNormal n →
      -data.upperReturnedNormal n ≤ data.upperIncomingNormalError n)
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      (∃ rhoStar : ℝ, Tendsto rho atTop (nhds rhoStar)) ∧
      ∃ sigmaStar : ℝ, Tendsto sigma atTop (nhds sigmaStar) := by
  obtain ⟨C, hC, hcrossRho, hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  apply data.roots_tendsto_of_currentReturnRootNormalForm_and_externalBarrier
    recurrence uniform.normalForm hC hbarrierRho hbarrierSigma
    hweightedRho hweightedSigma
  · intro n _hn
    exact (uniform.coefficientRho_le n).trans
      (neg_nonpos.mpr uniform.lowerRate_pos.le)
  · intro n _hn
    exact uniform.upperRate_pos.le.trans (uniform.coefficientSigma_ge n)
  · exact hcrossRho
  · exact hcrossSigma
  · exact hrootRho
  · exact hrootSigma

/-- Joint-chart estimates for a completion pseudo-orbit block.
The chart reconstruction is
provided by `SixNodePseudoOrbitFactorSequenceData.reconstruct_of_joint`.
The fields below are precisely coefficient persistence and the two
boundary-divided remainders for the exact current-to-return roots. -/
def JointActualBoundaryCurrentReturnControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam) : Type :=
  Σ coefficientRho : ℕ → ℝ, Σ coefficientSigma : ℕ → ℝ,
    { crossBound : ℝ //
    0 ≤ crossBound ∧
    (∀ n,
      |coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2) ∧
    (∀ n,
      |coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) ∧
    (∀ n,
      |(rhoReturn n - rho n) -
          sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
            data.lowerIncomingNormal n| ≤
        crossBound * sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2) ∧
    (∀ n,
      |(sigmaReturn n - sigma n) -
          sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
            data.upperIncomingNormal n| ≤
        crossBound * sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2) }

/-- The joint analytic control gives signed uniform divided estimates with
the explicit half-rates on the closed root rectangle. -/
def currentReturnDividedRootIncrementEstimates_of_jointControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (control : JointActualBoundaryCurrentReturnControl hord data base) :
    CurrentReturnDividedRootIncrementEstimates hord data := by
  rcases control with
    ⟨coefficientRho, coefficientSigma,
      ⟨crossBound, hcross, hRhoClose, hSigmaClose, hLower, hUpper⟩⟩
  refine {
    coefficientRho := coefficientRho
    coefficientSigma := coefficientSigma
    lowerRate := sixNodeLowerRootPrincipalRate lam / 2
    upperRate := sixNodeUpperRootPrincipalRate lam / 2
    crossBound := crossBound
    lowerRate_pos := div_pos (sixNodeLowerRootPrincipalRate_pos hord)
      (by norm_num)
    upperRate_pos := div_pos (sixNodeUpperRootPrincipalRate_pos hord)
      (by norm_num)
    crossBound_nonneg := hcross
    coefficientRho_le := ?_
    coefficientSigma_ge := ?_
    lower_remainder_bound := hLower
    upper_remainder_bound := hUpper }
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (base n).property.1 (base n).property.2.1
        (data.root0 n).2.1 (data.root0 n).2.2).1
    have hclose := (abs_le.mp (hRhoClose n)).2
    linarith
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (base n).property.1 (base n).property.2.1
        (data.root0 n).2.1 (data.root0 n).2.2).2
    have hclose := (abs_le.mp (hSigmaClose n)).1
    linarith

/-- The exact proposition absent from the current joint-chart API.  All
arguments before the conclusion are already algebraic/topological chart
data; only the nonempty current-to-return boundary control is new analytic
content. -/
def HasJointActualBoundaryCurrentReturnControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    (joint : SixNodeOrbitJointChartData hord.injective hSum base center) : Prop :=
  Nonempty (JointActualBoundaryCurrentReturnControl hord data base)

/-- Complete adapter from the isolated joint-chart analytic proposition to
the exact pseudo-orbit normal form and all its quantitative fields. -/
theorem nonempty_uniformCurrentReturnRootNormalForm_of_jointControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (hcontrol : Nonempty
      (JointActualBoundaryCurrentReturnControl hord data base)) :
    Nonempty (UniformCurrentReturnRootNormalForm hord data) := by
  rcases hcontrol with ⟨control⟩
  exact nonempty_uniformCurrentReturnRootNormalForm_of_dividedEstimates
    hord data
      (currentReturnDividedRootIncrementEstimates_of_jointControl
        hord data base control)

/-- Form: once the isolated analytic proposition is proved
for an joint reconstruction of the pseudo-orbit blocks, the exact
quantitative `UniformCurrentReturnRootNormalForm` required by the direct
convergence adapter exists. -/
theorem nonempty_uniformCurrentReturnRootNormalForm_of_hasJointControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    (joint : SixNodeOrbitJointChartData hord.injective hSum base center)
    (hcontrol : HasJointActualBoundaryCurrentReturnControl
      hord data hSum base center baseData joint) :
    Nonempty (UniformCurrentReturnRootNormalForm hord data) := by
  exact nonempty_uniformCurrentReturnRootNormalForm_of_jointControl
    hord data base hcontrol

/-- Forgetful form when only the exact normal-form equations,
not their retained quantitative bounds, are needed downstream. -/
theorem nonempty_currentReturnRootNormalForm_of_hasJointControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    (joint : SixNodeOrbitJointChartData hord.injective hSum base center)
    (hcontrol : HasJointActualBoundaryCurrentReturnControl
      hord data hSum base center baseData joint) :
    Nonempty (CurrentReturnRootNormalForm data) := by
  exact (nonempty_uniformCurrentReturnRootNormalForm_of_hasJointControl
    hord data hSum base center baseData joint hcontrol).map
      UniformCurrentReturnRootNormalForm.normalForm

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
