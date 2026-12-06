module

public import ProofProject.SixNodeCompletionDynamicSamplerClosure
public import ProofProject.SixNodeCompletionNeutralFreeGeometricTail
public import ProofProject.SixNodeCompletionNeutralFreeForwardExpansion
public import ProofProject.SixNodeCompletionGeometricErrorShift
public import ProofProject.SixNodeCompletionSignedEndpointCoefficientBound

@[expose] public section


/-!
# Actual neutral-free six-node closure

The completion pseudo-defect is geometric when no neutral external index is
present.  This file combines that automatic estimate with the common
dynamic-primary normal-form sampler and a fixed positive-half-line expansion
of the two returned normals.  The labelled roots then converge by the
geometric one-crossing theorem, and exact completion recovery gives the
even-orbit limit.

Thus the global card-six package no longer needs to assume its own
neutral-free convergence conclusion.  Its remaining local input is the
strictly weaker returned-normal expansion, the pointwise statement produced
by the intrinsic square jets.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Completion-wide fixed expansion used only on the neutral-free branch.
The multiplier may be chosen arbitrarily below one; compact signed-germ
families produce precisely this eventual statement. -/
def SixNodeCompletionNeutralFreeFixedForwardProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ¬(threeStepCompletionNeutralIndices completion).Nonempty →
    ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
      ∀ factorData : SixNodePseudoOrbitFactorSequenceData
        (orderedCompletionSpectrum hlam completion hcard)
        (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
        rho sigma rhoReturn sigmaReturn,
      ∀ {m : ℝ}, m < 1 →
        (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n →
            m * factorData.lowerIncomingNormal n ≤
              factorData.lowerReturnedNormal n) ∧
          ∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n →
            m * factorData.upperIncomingNormal n ≤
              factorData.upperReturnedNormal n

/-- The two endpoint-regular dynamic principal coefficients are uniformly
bounded on every factor sequence.  The disjoint labelled-root intervals
give the denominator bound, including at all four root faces. -/
theorem exists_uniform_abs_sixNodeExceptionalDynamicRootPrincipalCoefficient_bound
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      |sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n| ≤ B ∧
      |sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n| ≤ B := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  let gapMin := mu 3 - mu 2
  let lowerBound :=
    (2 * sixNodeLowerNodalGapQuotientCeiling mu) /
      (completion.energy * gapMin)
  let upperBound :=
    (2 * sixNodeUpperNodalGapQuotientCeiling mu) /
      (completion.energy * gapMin)
  let B := max lowerBound upperBound
  have hgapMin : 0 < gapMin := sub_pos.mpr hord.2.2.1
  have hden : 0 < completion.energy * gapMin :=
    mul_pos completion.energy_pos hgapMin
  have hlowerNumerator : 0 ≤
      2 * sixNodeLowerNodalGapQuotientCeiling mu :=
    mul_nonneg (by norm_num)
      (sixNodeLowerNodalGapQuotientCeiling_pos hord).le
  have hupperNumerator : 0 ≤
      2 * sixNodeUpperNodalGapQuotientCeiling mu :=
    mul_nonneg (by norm_num)
      (sixNodeUpperNodalGapQuotientCeiling_pos hord).le
  have hlowerBound : 0 ≤ lowerBound :=
    div_nonneg hlowerNumerator hden.le
  have hupperBound : 0 ≤ upperBound :=
    div_nonneg hupperNumerator hden.le
  refine ⟨B, hlowerBound.trans (le_max_left _ _), ?_⟩
  intro n
  have hrho := (factorData.root0 n).2.1
  have hsigma := (factorData.root0 n).2.2
  have hrhoClosed : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨hrho.1.le, hrho.2.le⟩
  have hsigmaClosed : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨hsigma.1.le, hsigma.2.le⟩
  have hrs : rho n < sigma n :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hsep : gapMin ≤ sigma n - rho n := by
    dsimp only [gapMin]
    exact sub_le_sub hsigma.1.le hrho.2.le
  have hlowerQpos := sixNodeLowerNodalGapQuotient_pos hord hrhoClosed
  have hlowerQbound :=
    sixNodeLowerNodalGapQuotient_le_ceiling hord hrhoClosed
  have hupperQpos := sixNodeUpperNodalGapQuotient_pos hord hsigmaClosed
  have hupperQbound :=
    sixNodeUpperNodalGapQuotient_le_ceiling hord hsigmaClosed
  constructor
  · apply le_trans _ (le_max_left lowerBound upperBound)
    unfold sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
    dsimp only [mu]
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos hlowerQpos, abs_mul,
      abs_of_pos completion.energy_pos, abs_of_neg (sub_neg.mpr hrs)]
    rw [show -(rho n - sigma n) = sigma n - rho n by ring]
    apply (div_le_div_iff₀
      (mul_pos completion.energy_pos (sub_pos.mpr hrs)) hden).2
    calc
      (2 * sixNodeLowerNodalGapQuotient mu (rho n)) *
          (completion.energy * gapMin) =
          (2 * completion.energy) *
            (sixNodeLowerNodalGapQuotient mu (rho n) * gapMin) := by ring
      _ ≤ (2 * completion.energy) *
          (sixNodeLowerNodalGapQuotientCeiling mu *
            (sigma n - rho n)) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (by norm_num) completion.energy_pos.le)
        exact mul_le_mul hlowerQbound hsep hgapMin.le
          (sixNodeLowerNodalGapQuotientCeiling_pos hord).le
      _ = (2 * sixNodeLowerNodalGapQuotientCeiling mu) *
          (completion.energy * (sigma n - rho n)) := by ring
  · apply le_trans _ (le_max_right lowerBound upperBound)
    unfold sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
    dsimp only [mu]
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos hupperQpos, abs_mul,
      abs_of_pos completion.energy_pos, abs_of_pos (sub_pos.mpr hrs)]
    apply (div_le_div_iff₀
      (mul_pos completion.energy_pos (sub_pos.mpr hrs)) hden).2
    calc
      (2 * sixNodeUpperNodalGapQuotient mu (sigma n)) *
          (completion.energy * gapMin) =
          (2 * completion.energy) *
            (sixNodeUpperNodalGapQuotient mu (sigma n) * gapMin) := by ring
      _ ≤ (2 * completion.energy) *
          (sixNodeUpperNodalGapQuotientCeiling mu *
            (sigma n - rho n)) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (by norm_num) completion.energy_pos.le)
        exact mul_le_mul hupperQbound hsep hgapMin.le
          (sixNodeUpperNodalGapQuotientCeiling_pos hord).le
      _ = (2 * sixNodeUpperNodalGapQuotientCeiling mu) *
          (completion.energy * (sigma n - rho n)) := by ring

/-- Dynamic-primary sampling, automatic neutral-free geometric errors, and
the local fixed expansion discharge the entire neutral-free root-budget
branch. -/
theorem sixNodeCompletionRootConvergenceFromBudgets_of_neutralFree_dynamicPrimary_fixedForward
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard
        (by
          have hmono := orderedCompletionSpectrum_strictMono
            hlam completion hcard
          exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
            hmono (by decide), hmono (by decide)⟩))
    (hforward : SixNodeCompletionNeutralFreeFixedForwardProvider
      hlam completion hcard)
    (hneutral : ¬(threeStepCompletionNeutralIndices completion).Nonempty) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData
    hrootRho hrootSigma _hnormalRho _hnormalSigma
      hweightedRho hweightedSigma
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨U, uniformU, htrackRho, htrackSigma⟩ :=
    hprimary factorData
  let dataU := factorData.completionTail hlam completion hcard U
  obtain ⟨Bdyn, hBdyn, hdynamic⟩ :=
    exists_uniform_abs_sixNodeExceptionalDynamicRootPrincipalCoefficient_bound
      hlam completion hcard dataU
  have hcloseRho : ∀ᶠ n in atTop,
      |uniformU.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard dataU n| < 1 := by
    have h := htrackRho.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using h
  have hcloseSigma : ∀ᶠ n in atTop,
      |uniformU.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard dataU n| < 1 := by
    have h := htrackSigma.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using h
  let B₀ := Bdyn + 1
  have hB₀ : 0 ≤ B₀ := by
    dsimp only [B₀]
    linarith
  have hcoeff : ∀ᶠ n in atTop,
      |uniformU.normalForm.coefficientRho n| ≤ B₀ ∧
        |uniformU.normalForm.coefficientSigma n| ≤ B₀ := by
    filter_upwards [hcloseRho, hcloseSigma] with n hr hs
    constructor
    · calc
        |uniformU.normalForm.coefficientRho n| =
            |(uniformU.normalForm.coefficientRho n -
                sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard dataU n) +
              sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard dataU n| := by congr 1 <;> ring
        _ ≤ |uniformU.normalForm.coefficientRho n -
                sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard dataU n| +
              |sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard dataU n| := abs_add_le _ _
        _ ≤ B₀ := by
          dsimp only [B₀]
          linarith [(hdynamic n).1]
    · calc
        |uniformU.normalForm.coefficientSigma n| =
            |(uniformU.normalForm.coefficientSigma n -
                sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard dataU n) +
              sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard dataU n| := by congr 1 <;> ring
        _ ≤ |uniformU.normalForm.coefficientSigma n -
                sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard dataU n| +
              |sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard dataU n| := abs_add_le _ _
        _ ≤ B₀ := by
          dsimp only [B₀]
          linarith [(hdynamic n).2]
  obtain ⟨G, theta, C, htheta0, htheta1, hC,
      _hrootGeoRho, _hrootGeoSigma, hgeoRho, hgeoSigma⟩ :=
    completion.exists_shift_geometric_sixNode_root_and_incomingNormalError_bounds
      hlam hblock hnonzero hcard hneutral dataU
  let m := (theta + 1) / 2
  have hthetaM : theta < m := by
    dsimp only [m]
    linarith
  have hm : m < 1 := by
    dsimp only [m]
    linarith
  obtain ⟨hforwardRhoU, hforwardSigmaU⟩ :=
    hforward hneutral dataU hm
  have hgoodU : ∀ᶠ n in atTop,
      ((0 ≤ dataU.lowerIncomingNormal n →
          m * dataU.lowerIncomingNormal n ≤ dataU.lowerReturnedNormal n) ∧
        (0 ≤ dataU.upperIncomingNormal n →
          m * dataU.upperIncomingNormal n ≤ dataU.upperReturnedNormal n)) ∧
      (|uniformU.normalForm.coefficientRho n| ≤ B₀ ∧
        |uniformU.normalForm.coefficientSigma n| ≤ B₀) :=
    (hforwardRhoU.and hforwardSigmaU).and hcoeff
  have hgoodG : ∀ᶠ n in atTop,
      ((0 ≤ dataU.lowerIncomingNormal (G + n) →
          m * dataU.lowerIncomingNormal (G + n) ≤
            dataU.lowerReturnedNormal (G + n)) ∧
        (0 ≤ dataU.upperIncomingNormal (G + n) →
          m * dataU.upperIncomingNormal (G + n) ≤
            dataU.upperReturnedNormal (G + n))) ∧
      (|uniformU.normalForm.coefficientRho (G + n)| ≤ B₀ ∧
        |uniformU.normalForm.coefficientSigma (G + n)| ≤ B₀) := by
    have hshift := (tendsto_add_atTop_nat G).eventually hgoodU
    simpa only [Function.comp_def, Nat.add_comm] using hshift
  obtain ⟨L, hL⟩ := eventually_atTop.mp hgoodG
  let dataG := dataU.shift G
  let dataT := dataG.shift L
  let uniformT := (uniformU.shift G).shift L
  have hgoodT (n : ℕ) :
      ((0 ≤ dataT.lowerIncomingNormal n →
          m * dataT.lowerIncomingNormal n ≤ dataT.lowerReturnedNormal n) ∧
        (0 ≤ dataT.upperIncomingNormal n →
          m * dataT.upperIncomingNormal n ≤ dataT.upperReturnedNormal n)) ∧
      (|uniformT.normalForm.coefficientRho n| ≤ B₀ ∧
        |uniformT.normalForm.coefficientSigma n| ≤ B₀) := by
    simpa only [dataT, dataG, uniformT,
      shift_lowerIncomingNormal, shift_upperIncomingNormal,
      shift_lowerReturnedNormal, shift_upperReturnedNormal,
      UniformCurrentReturnRootNormalForm.shift,
      CurrentReturnRootNormalForm.shift, Nat.add_assoc] using
        hL (L + n) (Nat.le_add_right L n)
  obtain ⟨hgeoRhoT, hgeoSigmaT⟩ :=
    dataG.geometricIncomingNormalError_bounds_shift
      hC htheta0 htheta1 hgeoRho hgeoSigma L
  obtain ⟨B, hB, hcoefficientRho, hcoefficientSigma⟩ :=
    uniformT.exists_gapWeightedCoefficient_bound_of_abs_bound
      hB₀ (fun n ↦ (hgoodT n).2.1) (fun n ↦ (hgoodT n).2.2)
  have hweightedRhoT : Summable (fun n ↦
      sixNodeLowerRootGapWeight mu (rho (U + (G + (L + n)))) *
        dataT.lowerIncomingNormal n ^ 2) := by
    have hs := (summable_nat_add_iff (U + G + L)).2 hweightedRho
    simpa only [dataT, dataG, dataU,
      SixNodePseudoOrbitFactorSequenceData.completionTail,
      shift_lowerIncomingNormal,
      SixNodePseudoOrbitFactorSequenceData.castWeight_lowerIncomingNormal,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  have hweightedSigmaT : Summable (fun n ↦
      sixNodeUpperRootGapWeight mu (sigma (U + (G + (L + n)))) *
        dataT.upperIncomingNormal n ^ 2) := by
    have hs := (summable_nat_add_iff (U + G + L)).2 hweightedSigma
    simpa only [dataT, dataG, dataU,
      SixNodePseudoOrbitFactorSequenceData.completionTail,
      shift_upperIncomingNormal,
      SixNodePseudoOrbitFactorSequenceData.castWeight_upperIncomingNormal,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  have hrootRhoT : Summable (fun n ↦
      |rho (U + (G + (L + (n + 1)))) -
        rhoReturn (U + (G + (L + n)))|) := by
    have hs := (summable_nat_add_iff (U + G + L)).2 hrootRho
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  have hrootSigmaT : Summable (fun n ↦
      |sigma (U + (G + (L + (n + 1)))) -
        sigmaReturn (U + (G + (L + n)))|) := by
    have hs := (summable_nat_add_iff (U + G + L)).2 hrootSigma
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  obtain ⟨_hrhoVariation, _hsigmaVariation,
      rhoStar, sigmaStar, _hrhoStar, _hsigmaStar, hrhoT, hsigmaT⟩ :=
    dataT.roots_tendsto_of_uniformCurrentReturnRootNormalForm_and_forwardExpansion
      hord uniformT hC htheta0 htheta1 hthetaM
        (fun n ↦ (hgoodT n).1.1) (fun n ↦ (hgoodT n).1.2)
        hgeoRhoT hgeoSigmaT hcoefficientRho hcoefficientSigma
        hweightedRhoT hweightedSigmaT hrootRhoT hrootSigmaT
  have hrho : Tendsto rho atTop (nhds rhoStar) := by
    apply (tendsto_add_atTop_iff_nat (U + G + L)).mp
    simpa only [dataT, dataG, dataU,
      SixNodePseudoOrbitFactorSequenceData.completionTail,
      Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hrhoT
  have hsigma : Tendsto sigma atTop (nhds sigmaStar) := by
    apply (tendsto_add_atTop_iff_nat (U + G + L)).mp
    simpa only [dataT, dataG, dataU,
      SixNodePseudoOrbitFactorSequenceData.completionTail,
      Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hsigmaT
  exact ⟨rhoStar, sigmaStar, hrho, hsigma⟩

/-- The neutral-free conclusion, now derived rather than
assumed: the geometric root closure and exact weight recovery give both
parity limits. -/
theorem sixNodeCompletion_evenOrbit_tendsto_of_neutralFree_dynamicPrimary_fixedForward
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard
        (by
          have hmono := orderedCompletionSpectrum_strictMono
            hlam completion hcard
          exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
            hmono (by decide), hmono (by decide)⟩))
    (hforward : SixNodeCompletionNeutralFreeFixedForwardProvider
      hlam completion hcard)
    (hneutral : ¬(threeStepCompletionNeutralIndices completion).Nonempty) :
    ∃ u : iota → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) := by
  have hroots :=
    sixNodeCompletionRootConvergenceFromBudgets_of_neutralFree_dynamicPrimary_fixedForward
      hlam hblock hnonzero completion hcard hprimary hforward hneutral
  obtain ⟨u, _v, hu, _hv⟩ :=
    threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_rootConvergenceFromBudgets
      hlam hblock hnonzero completion hcard hroots
  exact ⟨u, hu⟩

end

end ProofProject
