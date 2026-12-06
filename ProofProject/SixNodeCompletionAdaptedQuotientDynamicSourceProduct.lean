module

public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicProduct

@[expose] public section


/-!
# Dynamic-energy source/product assembly

The local signed-germ analysis naturally supplies the intrinsic coefficient, an absolute intrinsic remainder bound, and the increment of the
adapted coefficient. The sequence-level results in
`SixNodeCompletionAdaptedQuotientDynamicProduct` turn precisely those data into the
three product estimates consumed by the generic constructor.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- Minimal upper-face local input for the dynamic-energy assembly. In particular the fixed and change products are consequences,
not fields of this structure. -/
structure SixNodeUpperExceptionalFaceCoefficientAndQuotientDynamicLocalData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂ : ℕ → ℝ
  f₂_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B
  cIntrinsic : ℝ
  sourceCoeff : ℝ
  intrinsicAbsCoeff : ℝ
  kappaIncrementCoeff : ℝ
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  intrinsicAbsCoeff_nonnegative : 0 ≤ intrinsicAbsCoeff
  kappaIncrementCoeff_nonnegative : 0 ≤ kappaIncrementCoeff
  intrinsic : ∀ᶠ n in atTop,
    sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n ≤
      -cIntrinsic *
          (sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2) +
        sourceCoeff *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n *
              factorData.upperExceptionalPhysicalQ n|)
  intrinsic_abs : ∀ᶠ n in atTop,
    |sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n| ≤
      intrinsicAbsCoeff * sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData n
  kappa_increment : ∀ᶠ n in atTop,
    |sixNodeExceptionalAdaptedQuotientKappa f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n| ≤
      kappaIncrementCoeff *
        (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n| +
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n)

/-- All reduced upper source/product data follow from the minimal
dynamic local input, after one common tail shift. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_completionTail_upperExceptionalTailCocycleSourceProductData_of_dynamicLocal
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (data : SixNodeUpperExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) :
    ∃ M : ℕ, Nonempty (SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  obtain ⟨B, hB, hf₂⟩ := data.f₂_bounded
  obtain ⟨C, hC, hqRemainder⟩ :=
    factorData.exists_eventually_upperExceptionalFaceCoefficientQIncrementRemainder_abs_le_tail_of_intrinsic
      hlam hblock hnonzero completion hcard data.f₂
        data.intrinsicAbsCoeff_nonnegative data.intrinsic_abs hneutral hside
  obtain ⟨fixedProductCoeff, hfixedProductCoeff, hfixed⟩ :=
    factorData.exists_eventually_upperExceptionalDynamicAdaptedQuotientFixedProduct_of_faceCoefficientRemainder
      hlam hblock hnonzero completion hcard hsigma data.f₂ hB hC hf₂
        hqRemainder
  obtain ⟨changeProductCoeff, hchangeProductCoeff, hchange⟩ :=
    factorData.exists_eventually_upperExceptionalDynamicAdaptedQuotientKappaChangeProduct_of_faceCoefficientRemainder
      hlam hblock hnonzero completion hcard hsigma data.f₂
        (sixNodeExceptionalAdaptedQuotientKappa data.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData))
        hB hC data.kappaIncrementCoeff_nonnegative hf₂ hqRemainder
        data.kappa_increment
  obtain ⟨kappaBound, hkappaBound, hkappa⟩ :=
    factorData.exists_eventually_upperExceptionalDynamicAdaptedQuotientKappaBound_of_bounded_f₂
      hlam hblock completion hcard hsigma data.f₂ data.f₂_bounded
  obtain ⟨cExternal, externalTaylorCoeff, hcExternal,
      hexternalTaylorCoeff, hexternal, hTaylor⟩ :=
    factorData.exists_eventually_upperExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  let c0 := min data.cIntrinsic cExternal
  have hc0 : 0 < c0 := by
    exact lt_min data.cIntrinsic_pos hcExternal
  have hintrinsic : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData data.f₂ n ≤
        -c0 *
            (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          data.sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|) := by
    filter_upwards [data.intrinsic] with n hn
    have hX : 0 ≤
        sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
          factorData.upperExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have hmul : c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2) ≤
        data.cIntrinsic *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hX
    linarith
  have hexternal' : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i := by
    filter_upwards [hexternal] with n hn
    have hE : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hE).trans hn
  have hell : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦
      (factorData.upperExceptionalDynamicEnergySlope_pos
        hlam completion hcard n).ne'
  exact exists_completionTail_upperExceptionalTailCocycleSourceProductData
    hlam completion hcard factorData
      (sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData)
      data.f₂ c0 data.sourceCoeff kappaBound fixedProductCoeff
      changeProductCoeff externalTaylorCoeff hc0
      data.sourceCoeff_nonnegative hkappaBound hfixedProductCoeff
      hchangeProductCoeff hexternalTaylorCoeff hell hkappa hintrinsic
      hexternal' hfixed hchange hTaylor

/-- Reflected minimal local input for the dynamic-energy
assembly. -/
structure SixNodeLowerExceptionalFaceCoefficientAndQuotientDynamicLocalData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂ : ℕ → ℝ
  f₂_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B
  cIntrinsic : ℝ
  sourceCoeff : ℝ
  intrinsicAbsCoeff : ℝ
  kappaIncrementCoeff : ℝ
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  intrinsicAbsCoeff_nonnegative : 0 ≤ intrinsicAbsCoeff
  kappaIncrementCoeff_nonnegative : 0 ≤ kappaIncrementCoeff
  intrinsic : ∀ᶠ n in atTop,
    sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n ≤
      -cIntrinsic *
          (sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2) +
        sourceCoeff *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n *
              factorData.lowerExceptionalPhysicalQ n|)
  intrinsic_abs : ∀ᶠ n in atTop,
    |sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n| ≤
      intrinsicAbsCoeff * sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData n
  kappa_increment : ∀ᶠ n in atTop,
    |sixNodeExceptionalAdaptedQuotientKappa f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n| ≤
      kappaIncrementCoeff *
        (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n| +
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n)

/-- All reduced lower source/product data follow from the reflected
minimal dynamic local input, after one common tail shift. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_completionTail_lowerExceptionalTailCocycleSourceProductData_of_dynamicLocal
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (data : SixNodeLowerExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) :
    ∃ M : ℕ, Nonempty (SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  obtain ⟨B, hB, hf₂⟩ := data.f₂_bounded
  obtain ⟨C, hC, hqRemainder⟩ :=
    factorData.exists_eventually_lowerExceptionalFaceCoefficientQIncrementRemainder_abs_le_tail_of_intrinsic
      hlam hblock hnonzero completion hcard data.f₂
        data.intrinsicAbsCoeff_nonnegative data.intrinsic_abs hneutral hside
  obtain ⟨fixedProductCoeff, hfixedProductCoeff, hfixed⟩ :=
    factorData.exists_eventually_lowerExceptionalDynamicAdaptedQuotientFixedProduct_of_faceCoefficientRemainder
      hlam hblock hnonzero completion hcard hrho data.f₂ hB hC hf₂
        hqRemainder
  obtain ⟨changeProductCoeff, hchangeProductCoeff, hchange⟩ :=
    factorData.exists_eventually_lowerExceptionalDynamicAdaptedQuotientKappaChangeProduct_of_faceCoefficientRemainder
      hlam hblock hnonzero completion hcard hrho data.f₂
        (sixNodeExceptionalAdaptedQuotientKappa data.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData))
        hB hC data.kappaIncrementCoeff_nonnegative hf₂ hqRemainder
        data.kappa_increment
  obtain ⟨kappaBound, hkappaBound, hkappa⟩ :=
    factorData.exists_eventually_lowerExceptionalDynamicAdaptedQuotientKappaBound_of_bounded_f₂
      hlam hblock completion hcard hrho data.f₂ data.f₂_bounded
  obtain ⟨cExternal, externalTaylorCoeff, hcExternal,
      hexternalTaylorCoeff, hexternal, hTaylor⟩ :=
    factorData.exists_eventually_lowerExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  let c0 := min data.cIntrinsic cExternal
  have hc0 : 0 < c0 := by
    exact lt_min data.cIntrinsic_pos hcExternal
  have hintrinsic : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData data.f₂ n ≤
        -c0 *
            (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          data.sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|) := by
    filter_upwards [data.intrinsic] with n hn
    have hX : 0 ≤
        sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
          factorData.lowerExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have hmul : c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2) ≤
        data.cIntrinsic *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hX
    linarith
  have hexternal' : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i := by
    filter_upwards [hexternal] with n hn
    have hE : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hE).trans hn
  have hell : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦
      (factorData.lowerExceptionalDynamicEnergySlope_pos
        hlam completion hcard n).ne'
  exact exists_completionTail_lowerExceptionalTailCocycleSourceProductData
    hlam completion hcard factorData
      (sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData)
      data.f₂ c0 data.sourceCoeff kappaBound fixedProductCoeff
      changeProductCoeff externalTaylorCoeff hc0
      data.sourceCoeff_nonnegative hkappaBound hfixedProductCoeff
      hchangeProductCoeff hexternalTaylorCoeff hell hkappa hintrinsic
      hexternal' hfixed hchange hTaylor

/-! ## completion providers and cocycle witnesses -/

/-- Completion upper provider for the reduced dynamic local data. -/
def SixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ external,
      ThreeStepCompletionNeutralIndex completion external →
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 0)
        (orderedCompletionSpectrum hlam completion hcard 1) →
      (∀ k ∈ threeStepCompletionNeutralIndices completion,
        lam k < orderedCompletionSpectrum hlam completion hcard 3) →
      Tendsto sigma atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
      Nonempty (SixNodeUpperExceptionalFaceCoefficientAndQuotientDynamicLocalData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

/-- Reflected completion dynamic provider. -/
def SixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ external,
      ThreeStepCompletionNeutralIndex completion external →
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 4)
        (orderedCompletionSpectrum hlam completion hcard 5) →
      (∀ k ∈ threeStepCompletionNeutralIndices completion,
        orderedCompletionSpectrum hlam completion hcard 2 < lam k) →
      Tendsto rho atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
      Nonempty (SixNodeLowerExceptionalFaceCoefficientAndQuotientDynamicLocalData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

/-- Upper witness from the reduced dynamic local data and
the common sampled-primary tail. -/
theorem
    nonempty_sixNodeUpperExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (data : SixNodeUpperExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord) :
    Nonempty (SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external) := by
  have hneutralSet :
      (threeStepCompletionNeutralIndices completion).Nonempty :=
    ⟨external,
      (mem_threeStepCompletionNeutralIndices_iff completion external).2
        hneutral⟩
  obtain ⟨M, ⟨raw⟩⟩ :=
    factorData.exists_completionTail_upperExceptionalTailCocycleSourceProductData_of_dynamicLocal
      hlam hblock hnonzero completion hcard hneutralSet hside hsigma data
  let factorM := factorData.completionTail hlam completion hcard M
  obtain ⟨L, uniform, hprimaryRho, _hprimarySigma⟩ :=
    hprimary factorM
  let factorML := factorM.completionTail hlam completion hcard L
  let rawL := raw.completionTail hlam completion hcard L
  have hsigmaM : Tendsto (fun n ↦ sigma (M + n)) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
    have h := hsigma.comp (tendsto_add_atTop_nat M)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hsigmaML : Tendsto (fun n ↦ sigma (M + (L + n))) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
    have h := hsigmaM.comp (tendsto_add_atTop_nat L)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrootRhoM : Summable (fun n ↦
      |rho (M + (n + 1)) - rhoReturn (M + n)|) :=
    factorData.summable_shift_lowerRootCoordinateError M hrootRho
  have hrootRhoML : Summable (fun n ↦
      |rho (M + (L + (n + 1))) - rhoReturn (M + (L + n))|) := by
    simpa [factorM, Nat.add_assoc] using
      factorM.summable_shift_lowerRootCoordinateError L hrootRhoM
  let witnessML : SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard ((N + M) + L)
        (fun n ↦ rho (M + (L + n))) external :=
    sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
      hlam hblock hnonzero completion hcard factorML external hneutral
        hexternal hsigmaML hrootRhoML rawL hord uniform hprimaryRho
  let witnessM : SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ rho (M + n)) external :=
    SixNodeUpperExceptionalSummableCocycleWitness.of_completionTail
      hlam completion hcard witnessML
  exact ⟨SixNodeUpperExceptionalSummableCocycleWitness.of_completionTail
    hlam completion hcard witnessM⟩

/-- Reflected dynamic witness. -/
theorem
    nonempty_sixNodeLowerExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (data : SixNodeLowerExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord) :
    Nonempty (SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external) := by
  have hneutralSet :
      (threeStepCompletionNeutralIndices completion).Nonempty :=
    ⟨external,
      (mem_threeStepCompletionNeutralIndices_iff completion external).2
        hneutral⟩
  obtain ⟨M, ⟨raw⟩⟩ :=
    factorData.exists_completionTail_lowerExceptionalTailCocycleSourceProductData_of_dynamicLocal
      hlam hblock hnonzero completion hcard hneutralSet hside hrho data
  let factorM := factorData.completionTail hlam completion hcard M
  obtain ⟨L, uniform, _hprimaryRho, hprimarySigma⟩ :=
    hprimary factorM
  let factorML := factorM.completionTail hlam completion hcard L
  let rawL := raw.completionTail hlam completion hcard L
  have hrhoM : Tendsto (fun n ↦ rho (M + n)) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
    have h := hrho.comp (tendsto_add_atTop_nat M)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrhoML : Tendsto (fun n ↦ rho (M + (L + n))) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
    have h := hrhoM.comp (tendsto_add_atTop_nat L)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrootSigmaM : Summable (fun n ↦
      |sigma (M + (n + 1)) - sigmaReturn (M + n)|) :=
    factorData.summable_shift_upperRootCoordinateError M hrootSigma
  have hrootSigmaML : Summable (fun n ↦
      |sigma (M + (L + (n + 1))) - sigmaReturn (M + (L + n))|) := by
    simpa [factorM, Nat.add_assoc] using
      factorM.summable_shift_upperRootCoordinateError L hrootSigmaM
  let witnessML : SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard ((N + M) + L)
        (fun n ↦ sigma (M + (L + n))) external :=
    sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
      hlam hblock hnonzero completion hcard factorML external hneutral
        hexternal hrhoML hrootSigmaML rawL hord uniform hprimarySigma
  let witnessM : SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ sigma (M + n)) external :=
    SixNodeLowerExceptionalSummableCocycleWitness.of_completionTail
      hlam completion hcard witnessML
  exact ⟨SixNodeLowerExceptionalSummableCocycleWitness.of_completionTail
    hlam completion hcard witnessM⟩

end

end ProofProject
