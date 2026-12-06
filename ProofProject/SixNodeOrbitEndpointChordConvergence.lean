module

public import ProofProject.SixNodeOrbitEndpointChordCoercivity
public import ProofProject.SixNodeOrbitBoundaryDividedRootIncrement

@[expose] public section


/-!
# Consuming eventual six-node chord coercivity

Finite prefixes do not affect summability.  This module therefore supplies
the eventual version of the root-normal budget and threads it through the
existing positive normal-form convergence argument.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

/-- The root-normal budget comparison need only hold eventually.  The
comparison test for series discards the finite exceptional prefix. -/
theorem sixNode_weightedRootNormals_summable_of_budget_eventually
    {budget dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hbudget : Summable budget) (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive : ∀ᶠ n in atTop,
      c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤
        budget n) :
    Summable (fun n ↦ dRho n * zRho n ^ 2) ∧
      Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
  have hsum : Summable (fun n ↦
      dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) := by
    apply (hbudget.mul_left c⁻¹).of_norm_bounded_eventually_nat
    filter_upwards [hcoercive] with n hn
    have hnonneg : 0 ≤
        dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2 :=
      add_nonneg
        (mul_nonneg (hdRho n) (sq_nonneg _))
        (mul_nonneg (hdSigma n) (sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    apply (le_inv_mul_iff₀ hc).2
    simpa [mul_comm] using hn
  constructor
  · exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hdRho n) (sq_nonneg _))
      (fun n ↦ le_add_of_nonneg_right
        (mul_nonneg (hdSigma n) (sq_nonneg _))) hsum
  · exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hdSigma n) (sq_nonneg _))
      (fun n ↦ le_add_of_nonneg_left
        (mul_nonneg (hdRho n) (sq_nonneg _))) hsum

/-- Even-parity orbit specialization of the eventual comparison lemma. -/
theorem threeStepOrbit_even_sixNode_weightedRootNormals_summable_eventually
    {iota : Type*} [Fintype iota]
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    {dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive : ∀ᶠ n in atTop,
      c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤
        threeStepSameParityChordSq y (2 * n)) :
    Summable (fun n ↦ dRho n * zRho n ^ 2) ∧
      Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
  exact sixNode_weightedRootNormals_summable_of_budget_eventually
    (threeStepOrbit_even_sameParity_chordSq_summable hblock)
    hc hdRho hdSigma hcoercive

namespace SixNodeOrbitNormalSequenceData

/-- Eventual chord coercivity is sufficient for the complete positive
normal-form convergence argument. -/
theorem roots_tendsto_of_positive_rootNormalForm_and_eventually_chordCoercive
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma
      coefficientRho coefficientSigma crossCoeffRho crossCoeffSigma :
        ℕ → ℝ}
    {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n)
    (hCoefficientRho : ∀ n, coefficientRho n ≤ 0)
    (hCoefficientSigma : ∀ n, 0 ≤ coefficientSigma n)
    (hCrossCoeffRho : ∀ n,
      |sixNodeLowerRootGapWeight lam (rho n) * crossCoeffRho n| ≤ C)
    (hCrossCoeffSigma : ∀ n,
      |sixNodeUpperRootGapWeight lam (sigma n) * crossCoeffSigma n| ≤ C)
    (hcombinedRho : ∀ n, data.lowerCombinedNormalContribution n =
      sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
          data.lowerIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * crossCoeffRho n)
    (hcombinedSigma : ∀ n, data.upperCombinedNormalContribution n =
      sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
          data.upperIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * crossCoeffSigma n)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          threeStepSameParityChordSq
            (fun k ↦ y (2 * shift + k)) (2 * n)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  let yTail : ℕ → Fin 6 → ℝ := fun k ↦ y (2 * shift + k)
  let dRho : ℕ → ℝ := fun n ↦
    sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦
    sixNodeUpperRootGapWeight lam (sigma n)
  have hrhoClosed (n : ℕ) : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hsigmaClosed (n : ℕ) : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hdRho (n : ℕ) : 0 ≤ dRho n :=
    sixNodeLowerRootGapWeight_nonneg (hrhoClosed n)
  have hdSigma (n : ℕ) : 0 ≤ dSigma n :=
    sixNodeUpperRootGapWeight_nonneg (hsigmaClosed n)
  have hblockTail : ∀ k,
      IsThreeStepSpectralBlock lam (yTail k) (yTail (k + 1)) := by
    intro k
    simpa [yTail, Nat.add_assoc] using hblock (2 * shift + k)
  have hweighted :
      Summable (fun n ↦ dRho n * data.lowerIncomingNormal n ^ 2) ∧
        Summable (fun n ↦ dSigma n * data.upperIncomingNormal n ^ 2) := by
    apply threeStepOrbit_even_sixNode_weightedRootNormals_summable_eventually
      hblockTail hc hdRho hdSigma
    filter_upwards [hcoercive] with n hn
    simpa [yTail, dRho, dSigma, sixNodeWeightedRootNormalSq] using hn
  have hrhoBelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrhoClosed n).1
  have hrhoAbove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrhoClosed n).2
  have hsigmaBelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigmaClosed n).1
  have hsigmaAbove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigmaClosed n).2
  obtain ⟨hrhoVariation, hsigmaVariation,
      ⟨rhoStar, hrhoTendsto⟩, sigmaStar, hsigmaTendsto⟩ :=
    sixNode_twoRoot_tendsto_of_positive_normal_form
      (rho := rho) (sigma := sigma)
      (zRho := data.lowerIncomingNormal)
      (zSigma := data.upperIncomingNormal)
      (dRho := dRho) (dSigma := dSigma)
      (multiplierRho := multiplierRho)
      (multiplierSigma := multiplierSigma)
      (forcingCoeffRho := forcingCoeffRho)
      (forcingCoeffSigma := forcingCoeffSigma)
      (coefficientRho := coefficientRho)
      (coefficientSigma := coefficientSigma)
      (crossCoeffRho := crossCoeffRho)
      (crossCoeffSigma := crossCoeffSigma)
      hC hrhoBelow hrhoAbove hsigmaBelow hsigmaAbove
      hdRho hdSigma hMultiplierRho hMultiplierSigma
      hForcingCoeffRho hForcingCoeffSigma
      (by simpa [dSigma] using hrecRho)
      (by simpa [dRho] using hrecSigma)
      hweighted.1 hweighted.2 hCoefficientRho hCoefficientSigma
      (by simpa [dRho] using hCrossCoeffRho)
      (by simpa [dSigma] using hCrossCoeffSigma)
      (by
        intro n
        rw [← data.lowerCombinedNormalContribution_eq_increment n]
        simpa [dRho, dSigma] using hcombinedRho n)
      (by
        intro n
        rw [← data.upperCombinedNormalContribution_eq_increment n]
        simpa [dRho, dSigma] using hcombinedSigma n)
  have hrhoStar : rhoStar ∈ Icc (lam 1) (lam 2) :=
    isClosed_Icc.mem_of_tendsto hrhoTendsto
      (Eventually.of_forall hrhoClosed)
  have hsigmaStar : sigmaStar ∈ Icc (lam 3) (lam 4) :=
    isClosed_Icc.mem_of_tendsto hsigmaTendsto
      (Eventually.of_forall hsigmaClosed)
  exact ⟨rhoStar, sigmaStar, hrhoStar, hsigmaStar,
    hrhoTendsto, hsigmaTendsto, hrhoVariation, hsigmaVariation⟩

end SixNodeOrbitNormalSequenceData

namespace SixNodeOrbitMovingBaseChartData

/-- Uniform combined normal forms consume eventual chord coercivity with no
change to their algebraic hypotheses. -/
theorem roots_tendsto_of_uniformCombinedRootNormalForm_and_eventually_chordCoercive
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (normalForm : UniformCombinedRootNormalForm hord data chart)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma :
      ℕ → ℝ}
    {c : ℝ}
    (hc : 0 < c)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          threeStepSameParityChordSq
            (fun k ↦ y (2 * shift + k)) (2 * n)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  apply data.roots_tendsto_of_positive_rootNormalForm_and_eventually_chordCoercive
      hblock
      (multiplierRho := multiplierRho)
      (multiplierSigma := multiplierSigma)
      (forcingCoeffRho := forcingCoeffRho)
      (forcingCoeffSigma := forcingCoeffSigma)
      (coefficientRho := normalForm.coefficientRho)
      (coefficientSigma := normalForm.coefficientSigma)
      (crossCoeffRho := normalForm.crossCoeffRho)
      (crossCoeffSigma := normalForm.crossCoeffSigma)
      (c := c)
      (C := max
        ((lam 2 - lam 1) ^ 2 * normalForm.bound)
        ((lam 4 - lam 3) ^ 2 * normalForm.bound))
  · exact hc
  · exact (mul_nonneg (sq_nonneg _) normalForm.bound_nonneg).trans
      (le_max_left _ _)
  · exact hMultiplierRho
  · exact hMultiplierSigma
  · exact hForcingCoeffRho
  · exact hForcingCoeffSigma
  · exact hrecRho
  · exact hrecSigma
  · intro n
    exact (normalForm.coefficientRho_le n).trans
      (neg_nonpos.mpr normalForm.lowerRate_pos.le)
  · intro n
    exact normalForm.upperRate_pos.le.trans
      (normalForm.coefficientSigma_ge n)
  · intro n
    have hrho := (data.root0 n).2.1
    have hright : 0 ≤ lam 2 - rho n := (sub_pos.mpr hrho.2).le
    have hwidth : 0 ≤ lam 2 - lam 1 :=
      (sub_pos.mpr (hrho.1.trans hrho.2)).le
    have hgap : sixNodeLowerRootGapWeight lam (rho n) ≤
        (lam 2 - lam 1) ^ 2 := by
      unfold sixNodeLowerRootGapWeight
      calc
        (rho n - lam 1) * (lam 2 - rho n) ≤
            (lam 2 - lam 1) * (lam 2 - lam 1) := by
          exact mul_le_mul
            (sub_le_sub_right hrho.2.le (lam 1))
            (sub_le_sub_left hrho.1.le (lam 2))
            hright hwidth
        _ = (lam 2 - lam 1) ^ 2 := by ring
    have hB : |normalForm.crossCoeffRho n| ≤ normalForm.bound :=
      (le_add_of_nonneg_right
        (abs_nonneg (normalForm.crossCoeffSigma n))).trans
          (normalForm.crossCoeff_sum_bound n)
    rw [abs_mul, abs_of_nonneg
      (sixNodeLowerRootGapWeight_nonneg ⟨hrho.1.le, hrho.2.le⟩)]
    exact (mul_le_mul hgap hB (abs_nonneg _) (sq_nonneg _)).trans
      (le_max_left _ _)
  · intro n
    have hsigma := (data.root0 n).2.2
    have hright : 0 ≤ lam 4 - sigma n := (sub_pos.mpr hsigma.2).le
    have hwidth : 0 ≤ lam 4 - lam 3 :=
      (sub_pos.mpr (hsigma.1.trans hsigma.2)).le
    have hgap : sixNodeUpperRootGapWeight lam (sigma n) ≤
        (lam 4 - lam 3) ^ 2 := by
      unfold sixNodeUpperRootGapWeight
      calc
        (sigma n - lam 3) * (lam 4 - sigma n) ≤
            (lam 4 - lam 3) * (lam 4 - lam 3) := by
          exact mul_le_mul
            (sub_le_sub_right hsigma.2.le (lam 3))
            (sub_le_sub_left hsigma.1.le (lam 4))
            hright hwidth
        _ = (lam 4 - lam 3) ^ 2 := by ring
    have hB : |normalForm.crossCoeffSigma n| ≤ normalForm.bound :=
      (le_add_of_nonneg_left
        (abs_nonneg (normalForm.crossCoeffRho n))).trans
          (normalForm.crossCoeff_sum_bound n)
    rw [abs_mul, abs_of_nonneg
      (sixNodeUpperRootGapWeight_nonneg ⟨hsigma.1.le, hsigma.2.le⟩)]
    exact (mul_le_mul hgap hB (abs_nonneg _) (sq_nonneg _)).trans
      (le_max_right _ _)
  · exact normalForm.lower_combined
  · exact normalForm.upper_combined
  · exact hcoercive

/-- Divided root-increment estimates imply convergence under eventual chord
coercivity. -/
theorem roots_tendsto_of_uniformDividedEstimates_and_eventually_chordCoercive
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (estimates : UniformDividedRootIncrementEstimates hord data chart)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma :
      ℕ → ℝ}
    {c : ℝ}
    (hc : 0 < c)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          threeStepSameParityChordSq
            (fun k ↦ y (2 * shift + k)) (2 * n)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  let normalForm : UniformCombinedRootNormalForm hord data chart :=
    Classical.choice
      (nonempty_uniformCombinedRootNormalForm_of_dividedEstimates
        hord data chart estimates)
  exact roots_tendsto_of_uniformCombinedRootNormalForm_and_eventually_chordCoercive
    hord hblock data chart normalForm hc
      hMultiplierRho hMultiplierSigma
      hForcingCoeffRho hForcingCoeffSigma
      hrecRho hrecSigma hcoercive

/-- Full composition of the exact endpoint-chord argument with the divided
root-increment convergence API. -/
theorem roots_tendsto_of_uniformDividedEstimates_and_endpointChordAlgebra
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (estimates : UniformDividedRootIncrementEstimates hord data chart)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma :
      ℕ → ℝ}
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  obtain ⟨c, hc, hcoercive⟩ :=
    data.exists_eventually_rootNormalChordCoercive hord hblock hnonzero
  exact roots_tendsto_of_uniformDividedEstimates_and_eventually_chordCoercive
    hord hblock data chart estimates hc
      hMultiplierRho hMultiplierSigma
      hForcingCoeffRho hForcingCoeffSigma
      hrecRho hrecSigma hcoercive

/-- The strongest current actual-boundary interface: the explicit boundary
control is converted to divided estimates, while the endpoint algebra
supplies chord coercivity automatically. -/
theorem roots_tendsto_of_actualBoundaryControl_and_endpointChordAlgebra
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (control : ActualBoundaryDividedRootIncrementControl hord data chart)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma :
      ℕ → ℝ}
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  exact roots_tendsto_of_uniformDividedEstimates_and_endpointChordAlgebra
    hord hblock hnonzero data chart
      (uniformDividedRootIncrementEstimates_of_actualBoundaryControl
        hord data chart control)
      hMultiplierRho hMultiplierSigma
      hForcingCoeffRho hForcingCoeffSigma
      hrecRho hrecSigma

end SixNodeOrbitMovingBaseChartData

end

end ProofProject
