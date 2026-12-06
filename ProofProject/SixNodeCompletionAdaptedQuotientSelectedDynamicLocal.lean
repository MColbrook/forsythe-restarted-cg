module

public import ProofProject.SixNodeCompletionFaceCoefficientAndQuotientParallelBoundary

@[expose] public section


/-!
# Selected-source dynamic boundary

The representation selects an analytic coefficient `f₂`; it does
not assert that every bounded representative has controlled increments.
Consequently the datum must depend on that selected source.

This module gives the boundary directly in terms of the
adapted coefficient

`kappa n = -f₂ n / ell_dynamic n`.

The dynamic normalization is essential here: the full omitted-mass remainder is already a theorem of the factor-sequence
infrastructure and needs no comparison between the incoming phase energy
and the limiting completion energy.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-! ## Increment of the coefficient selected by exceptional-face coefficient -/

/-- The upper obligation for one particular source.

The field is the increment of the coefficient that actually occurs in the adapted quotient, rather than separate increments for an arbitrary `f₂` and `ell`.
-/
structure SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) where
  kappaIncrementCoeff : ℝ
  kappaIncrementCoeff_nonnegative : 0 ≤ kappaIncrementCoeff
  kappa_increment : ∀ᶠ n in atTop,
    |sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa source.f₂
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

/-- Reflected obligation for the coefficient selected by the lower
representation. -/
structure SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) where
  kappaIncrementCoeff : ℝ
  kappaIncrementCoeff_nonnegative : 0 ≤ kappaIncrementCoeff
  kappa_increment : ∀ᶠ n in atTop,
    |sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa source.f₂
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

/-! ## Joint selected-source providers -/

/-- Correct upper completion boundary: select one source and
prove the dynamic `kappa` increment for that same source. -/
def SixNodeCompletionUpperFaceCoefficientAndQuotientSelectedDynamicKappaProvider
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
      ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
          hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
        Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
          hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
            source)

/-- Reflected joint selected-source boundary. -/
def SixNodeCompletionLowerFaceCoefficientAndQuotientSelectedDynamicKappaProvider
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
      ∃ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
          hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
        Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
          hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
            source)

/-! ## Exact adapters to the checked dynamic product assembly -/

namespace SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData

/-- Join the selected source and its direct `kappa` increment into
the existing minimal dynamic local package. -/
def toDynamicLocalData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    {source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData}
    (data : SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) :
    SixNodeUpperExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData where
  f₂ := source.f₂
  f₂_bounded := source.f₂_bounded
  cIntrinsic := source.cIntrinsic
  sourceCoeff := source.sourceCoeff
  intrinsicAbsCoeff := source.intrinsicAbsCoeff
  kappaIncrementCoeff := data.kappaIncrementCoeff
  cIntrinsic_pos := source.cIntrinsic_pos
  sourceCoeff_nonnegative := source.sourceCoeff_nonnegative
  intrinsicAbsCoeff_nonnegative := source.intrinsicAbsCoeff_nonnegative
  kappaIncrementCoeff_nonnegative := data.kappaIncrementCoeff_nonnegative
  intrinsic := source.intrinsic
  intrinsic_abs := source.intrinsic_abs
  kappa_increment := data.kappa_increment

end SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData

namespace SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData

/-- Reflected join into the checked dynamic local package. -/
def toDynamicLocalData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    {source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData}
    (data : SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) :
    SixNodeLowerExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData where
  f₂ := source.f₂
  f₂_bounded := source.f₂_bounded
  cIntrinsic := source.cIntrinsic
  sourceCoeff := source.sourceCoeff
  intrinsicAbsCoeff := source.intrinsicAbsCoeff
  kappaIncrementCoeff := data.kappaIncrementCoeff
  cIntrinsic_pos := source.cIntrinsic_pos
  sourceCoeff_nonnegative := source.sourceCoeff_nonnegative
  intrinsicAbsCoeff_nonnegative := source.intrinsicAbsCoeff_nonnegative
  kappaIncrementCoeff_nonnegative := data.kappaIncrementCoeff_nonnegative
  intrinsic := source.intrinsic
  intrinsic_abs := source.intrinsic_abs
  kappa_increment := data.kappa_increment

end SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData

/-- For one selected upper source, the direct `kappa` increment already
implies all reduced source/product estimates after a common tail
shift. In particular the remainder is supplied internally by the
dynamic-energy theorem, not by an additional field. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_completionTail_upperExceptionalTailCocycleSourceProductData_of_selectedKappa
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
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (data : SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) :
    ∃ M : ℕ, Nonempty (SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  exact
    factorData.exists_completionTail_upperExceptionalTailCocycleSourceProductData_of_dynamicLocal
      hlam hblock hnonzero completion hcard hneutral hside hsigma
        data.toDynamicLocalData

/-- Reflected selected-source product assembly. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_completionTail_lowerExceptionalTailCocycleSourceProductData_of_selectedKappa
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
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (data : SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) :
    ∃ M : ℕ, Nonempty (SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  exact
    factorData.exists_completionTail_lowerExceptionalTailCocycleSourceProductData_of_dynamicLocal
      hlam hblock hnonzero completion hcard hneutral hside hrho
        data.toDynamicLocalData

/-- The upper selected-source boundary supplies the existing
dynamic provider, whose compiled adapters derive all products. -/
theorem sixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider_of_selectedKappa
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider : SixNodeCompletionUpperFaceCoefficientAndQuotientSelectedDynamicKappaProvider
      hlam completion hcard) :
    SixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hsigma
  obtain ⟨source, ⟨kappaData⟩⟩ :=
    provider factorData external hneutral hexternal hside hsigma
  exact ⟨kappaData.toDynamicLocalData⟩

/-- Reflected selected-source-to-dynamic-provider adapter. -/
theorem sixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider_of_selectedKappa
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider : SixNodeCompletionLowerFaceCoefficientAndQuotientSelectedDynamicKappaProvider
      hlam completion hcard) :
    SixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hrho
  obtain ⟨source, ⟨kappaData⟩⟩ :=
    provider factorData external hneutral hexternal hside hrho
  exact ⟨kappaData.toDynamicLocalData⟩

/-! ## The remainder is independent of source selection -/

/-- The upper full omitted-mass remainder with the dynamic coefficient.
This requires no source and no coefficient-increment hypothesis. -/
theorem exists_eventually_upperExceptional_selectedDynamicVIncrementRemainder_le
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (sixNodeUpperExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| ≤
        C *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n| +
            sixNodeUpperExceptionalTailEnergy
              hlam completion hcard N factorData n) := by
  exact factorData.exists_eventually_upperExceptional_dynamicVIncrementRemainder_le
    hlam hblock hnonzero completion hcard

/-- Reflected source-independent dynamic remainder. -/
theorem exists_eventually_lowerExceptional_selectedDynamicVIncrementRemainder_le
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (sixNodeLowerExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| ≤
        C *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n| +
            sixNodeLowerExceptionalTailEnergy
              hlam completion hcard N factorData n) := by
  exact factorData.exists_eventually_lowerExceptional_dynamicVIncrementRemainder_le
    hlam hblock hnonzero completion hcard

end

end ProofProject
