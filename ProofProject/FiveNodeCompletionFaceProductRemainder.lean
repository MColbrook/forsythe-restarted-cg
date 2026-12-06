module

public import ProofProject.FiveNodeCompletionConcreteCancellation
public import ProofProject.FiveNodeContinuedExactFaceCancellation

@[expose] public section


/-!
# Exact face product versus its linear first variation

This module treats the second quadratic comparison needed by the concrete
five-node cancellation. The exact face return supplies a product
defect, while its coefficient displacement from the limiting fixed product
is only linearized in the first variation. Their difference is the explicit product of
the two lower-cubic variations and is therefore `O(X_n^2)`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Once the limiting product is identified with the completed nodal
polynomial, the exact face coefficient-product displacement is the continued virtual defect with the returned energy removed. -/
theorem fiveNodeFaceCoefficientProductDisplacement_eq_virtualDefect_sub_energy
    (mu w : Fin 5 → ℝ) (cEven cOdd : Fin 3 → ℝ)
    (H alpha : ℝ)
    (hfixed :
      generalMonicPolynomial 3 cEven * generalMonicPolynomial 3 cOdd - C H =
        fiveNodeCompletedNodalPolynomial mu alpha) :
    let v := threeStepWeightMap mu w
    (threeStepWeightPolynomial mu w * threeStepWeightPolynomial mu v -
          C (threeStepWeightEnergy mu v)) -
        (generalMonicPolynomial 3 cEven *
          generalMonicPolynomial 3 cOdd - C H) =
      fiveNodeVirtualCubicProductDefect mu alpha w -
        C (threeStepWeightEnergy mu v) := by
  dsimp only
  rw [hfixed]
  unfold fiveNodeVirtualCubicProductDefect
  ring

/-- Combining the preceding identification with the collision-safe exact
factor equation expresses the full face coefficient-product displacement as
the divided difference of the continued affine normal. -/
theorem fiveNodeFaceCoefficientProductDisplacement_eq_continuedDividedDifference
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ)
    (hfixed :
      generalMonicPolynomial 3 cEven * generalMonicPolynomial 3 cOdd - C H =
        fiveNodeCompletedNodalPolynomial mu alpha) :
    let v := threeStepWeightMap mu w
    let theta := fiveNodeCurrentRecoveryPivot mu w
    let D := Lagrange.nodal Finset.univ mu
    let U := fiveNodeContinuedFactorNormalPolynomial mu alpha w
    (threeStepWeightPolynomial mu w * threeStepWeightPolynomial mu v -
          C (threeStepWeightEnergy mu v)) -
        (generalMonicPolynomial 3 cEven *
          generalMonicPolynomial 3 cOdd - C H) =
      sixNodeDividedDifference (D * U) theta := by
  dsimp only
  rw [fiveNodeFaceCoefficientProductDisplacement_eq_virtualDefect_sub_energy
    mu w cEven cOdd H alpha hfixed]
  exact fiveNodeContinuedProductDefect_sub_nextEnergy_eq_dividedDifference_normal
    hmu alpha hw heval

/-- The exact face coefficient product differs from its distinct
first variation by `O(X_n^2)`. -/
theorem eventually_fiveNodeCompletion_faceCoefficientProduct_eval_remainder_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
          (pFace - pStar).2
      |((generalMonicPolynomial 3 pFace.1.1 *
              generalMonicPolynomial 3 pFace.1.2 - C pFace.2) -
            (generalMonicPolynomial 3 data.cEven *
              generalMonicPolynomial 3 data.cOdd - C data.energy) -
            dDFace).eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C0, hC0, hpoint⟩ :=
    eventually_norm_fiveNodeFaceMultiplierCoefficientPoint_sub_limit_le_energyDefect
      hlam hblock hnonzero data hcard hneutral
  let A := (1 + |t| + |t| ^ 2) ^ 2
  let K := A * C0 ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := mul_pos hA (sq_pos_of_pos hC0)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpoint] with n hn
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  have hproduct :=
    abs_fiveNodeMultiplierCoefficientProductDisplacement_eval_sub_firstVariation_le
      pFace pStar t
  have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hn' : ‖pFace - pStar‖ ≤
      C0 * fiveNodeCompletionEnergyDefect data n := by
    simpa only [mu, w, pFace, pStar] using hn
  change
    |((generalMonicPolynomial 3 pFace.1.1 *
            generalMonicPolynomial 3 pFace.1.2 - C pFace.2) -
          (generalMonicPolynomial 3 data.cEven *
            generalMonicPolynomial 3 data.cOdd - C data.energy) -
          dDFace).eval t| ≤
      K * fiveNodeCompletionEnergyDefect data n ^ 2
  calc
    _ ≤ A * ‖pFace - pStar‖ ^ 2 := by
      simpa [A, pStar, dDFace, fiveNodeLimitMultiplierCoefficientPoint]
        using hproduct
    _ ≤ A * (C0 * fiveNodeCompletionEnergyDefect data n) ^ 2 := by
      gcongr
    _ = K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K]
      ring

/-- The confluent derivative evaluation has the same quadratic scale. -/
theorem eventually_fiveNodeCompletion_faceCoefficientProduct_derivative_eval_remainder_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
          (pFace - pStar).2
      |((generalMonicPolynomial 3 pFace.1.1 *
              generalMonicPolynomial 3 pFace.1.2 - C pFace.2) -
            (generalMonicPolynomial 3 data.cEven *
              generalMonicPolynomial 3 data.cOdd - C data.energy) -
            dDFace).derivative.eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C0, hC0, hpoint⟩ :=
    eventually_norm_fiveNodeFaceMultiplierCoefficientPoint_sub_limit_le_energyDefect
      hlam hblock hnonzero data hcard hneutral
  let A := 2 * (1 + |t| + |t| ^ 2) * (1 + 2 * |t|)
  let K := A * C0 ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := mul_pos hA (sq_pos_of_pos hC0)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpoint] with n hn
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  have hproduct :=
    abs_fiveNodeMultiplierCoefficientProductDisplacement_derivative_eval_sub_firstVariation_le
      pFace pStar t
  have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hn' : ‖pFace - pStar‖ ≤
      C0 * fiveNodeCompletionEnergyDefect data n := by
    simpa only [mu, w, pFace, pStar] using hn
  change
    |((generalMonicPolynomial 3 pFace.1.1 *
            generalMonicPolynomial 3 pFace.1.2 - C pFace.2) -
          (generalMonicPolynomial 3 data.cEven *
            generalMonicPolynomial 3 data.cOdd - C data.energy) -
          dDFace).derivative.eval t| ≤
      K * fiveNodeCompletionEnergyDefect data n ^ 2
  calc
    _ ≤ A * ‖pFace - pStar‖ ^ 2 := by
      simpa [A, pStar, dDFace, fiveNodeLimitMultiplierCoefficientPoint]
        using hproduct
    _ ≤ A * (C0 * fiveNodeCompletionEnergyDefect data n) ^ 2 := by
      gcongr
    _ = K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K]
      ring

/-- The exact face divided difference differs from the coefficient
first variation at any fixed evaluation point by `O(X_n^2)`. -/
theorem eventually_abs_fiveNodeCompletion_faceFirstVariation_eval_sub_continuedDividedDifference_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
          (pFace - pStar).2
      let theta := fiveNodeCurrentRecoveryPivot mu (w n)
      let D := Lagrange.nodal Finset.univ mu
      let U := fiveNodeContinuedFactorNormalPolynomial mu alpha (w n)
      |dDFace.eval t -
          (sixNodeDividedDifference (D * U) theta).eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨K, hK, hrem⟩ :=
    eventually_fiveNodeCompletion_faceCoefficientProduct_eval_remainder_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral t
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfixed :
      generalMonicPolynomial 3 data.cEven *
            generalMonicPolynomial 3 data.cOdd - C data.energy =
        fiveNodeCompletedNodalPolynomial mu alpha := by
    rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three,
      ← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange, ← hnodal]
    simpa [threeStepCompletionPolynomial] using hfactor
  refine ⟨K, hK, ?_⟩
  filter_upwards
      [hrem,
        data.eventually_ordered_retraction_current_map_eval_ne_zero
          hlam hblock hcard] with n hn hreg
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  let theta := fiveNodeCurrentRecoveryPivot mu (w n)
  let D := Lagrange.nodal Finset.univ mu
  let U := fiveNodeContinuedFactorNormalPolynomial mu alpha (w n)
  have hfull :=
    fiveNodeFaceCoefficientProductDisplacement_eq_continuedDividedDifference
      hmu alpha (hw n) hreg.1 data.cEven data.cOdd data.energy hfixed
  have hn' :
      |(((threeStepWeightPolynomial mu (w n) *
                threeStepWeightPolynomial mu
                  (threeStepWeightMap mu (w n)) - C pFace.2) -
              (generalMonicPolynomial 3 data.cEven *
                generalMonicPolynomial 3 data.cOdd - C data.energy) -
              dDFace).eval t)| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa [mu, w, pFace, pStar, dDFace, threeStepWeightPolynomial,
      threeStepLimitPolynomial_eq_generalMonicPolynomial_three] using hn
  change |dDFace.eval t -
      (sixNodeDividedDifference (D * U) theta).eval t| ≤
    K * fiveNodeCompletionEnergyDefect data n ^ 2
  dsimp only at hfull
  rw [hfull] at hn'
  simpa only [Polynomial.eval_sub, abs_sub_comm] using hn'

/-- Confluent derivative version of the exact-face/first-variation bridge. -/
theorem eventually_abs_fiveNodeCompletion_faceFirstVariation_derivative_eval_sub_continuedDividedDifference_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
          (pFace - pStar).2
      let theta := fiveNodeCurrentRecoveryPivot mu (w n)
      let D := Lagrange.nodal Finset.univ mu
      let U := fiveNodeContinuedFactorNormalPolynomial mu alpha (w n)
      |dDFace.derivative.eval t -
          (sixNodeDividedDifference (D * U) theta).derivative.eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨K, hK, hrem⟩ :=
    eventually_fiveNodeCompletion_faceCoefficientProduct_derivative_eval_remainder_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral t
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfixed :
      generalMonicPolynomial 3 data.cEven *
            generalMonicPolynomial 3 data.cOdd - C data.energy =
        fiveNodeCompletedNodalPolynomial mu alpha := by
    rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three,
      ← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange, ← hnodal]
    simpa [threeStepCompletionPolynomial] using hfactor
  refine ⟨K, hK, ?_⟩
  filter_upwards
      [hrem,
        data.eventually_ordered_retraction_current_map_eval_ne_zero
          hlam hblock hcard] with n hn hreg
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  let theta := fiveNodeCurrentRecoveryPivot mu (w n)
  let D := Lagrange.nodal Finset.univ mu
  let U := fiveNodeContinuedFactorNormalPolynomial mu alpha (w n)
  have hfull :=
    fiveNodeFaceCoefficientProductDisplacement_eq_continuedDividedDifference
      hmu alpha (hw n) hreg.1 data.cEven data.cOdd data.energy hfixed
  have hn' :
      |(((threeStepWeightPolynomial mu (w n) *
                threeStepWeightPolynomial mu
                  (threeStepWeightMap mu (w n)) - C pFace.2) -
              (generalMonicPolynomial 3 data.cEven *
                generalMonicPolynomial 3 data.cOdd - C data.energy) -
              dDFace).derivative.eval t)| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa [mu, w, pFace, pStar, dDFace, threeStepWeightPolynomial,
      threeStepLimitPolynomial_eq_generalMonicPolynomial_three] using hn
  change |dDFace.derivative.eval t -
      (sixNodeDividedDifference (D * U) theta).derivative.eval t| ≤
    K * fiveNodeCompletionEnergyDefect data n ^ 2
  dsimp only at hfull
  rw [hfull] at hn'
  simpa only [Polynomial.derivative_sub, Polynomial.eval_sub,
    abs_sub_comm] using hn'

end

end ProofProject
