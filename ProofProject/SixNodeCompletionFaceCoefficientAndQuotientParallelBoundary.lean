module

public import ProofProject.SixNodeCompletionAdaptedQuotientLocalData

@[expose] public section


/-!
# Composition of the exceptional estimates

The signed source/coercivity proof and the adapted-coefficient increment
proof are analytically independent once they agree on the coefficient `f₂`.
This module defines their data separately and proves their composition
through the common coefficient.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- The upper data, with no increment fields. -/
structure SixNodeUpperExceptionalFaceCoefficientIntrinsicData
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
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  intrinsicAbsCoeff_nonnegative : 0 ≤ intrinsicAbsCoeff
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

/-- The upper data for a fixed choice of `f₂`. -/
structure SixNodeUpperExceptionalAdaptedQuotientCoefficientIncrementData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn f₂ : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂IncrementCoeff : ℝ
  ellIncrementCoeff : ℝ
  f₂IncrementCoeff_nonnegative : 0 ≤ f₂IncrementCoeff
  ellIncrementCoeff_nonnegative : 0 ≤ ellIncrementCoeff
  f₂_increment : ∀ᶠ n in atTop,
    |f₂ (n + 1) - f₂ n| ≤
      f₂IncrementCoeff *
        (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n| +
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n)
  ell_increment : ∀ᶠ n in atTop,
    |sixNodeUpperExceptionalDynamicEnergySlope
          hlam completion hcard factorData (n + 1) -
        sixNodeUpperExceptionalDynamicEnergySlope
          hlam completion hcard factorData n| ≤
      ellIncrementCoeff *
        (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n| +
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n)

/-- Reflected data. -/
structure SixNodeLowerExceptionalFaceCoefficientIntrinsicData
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
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  intrinsicAbsCoeff_nonnegative : 0 ≤ intrinsicAbsCoeff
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

/-- Reflected data for the same `f₂`. -/
structure SixNodeLowerExceptionalAdaptedQuotientCoefficientIncrementData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn f₂ : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂IncrementCoeff : ℝ
  ellIncrementCoeff : ℝ
  f₂IncrementCoeff_nonnegative : 0 ≤ f₂IncrementCoeff
  ellIncrementCoeff_nonnegative : 0 ≤ ellIncrementCoeff
  f₂_increment : ∀ᶠ n in atTop,
    |f₂ (n + 1) - f₂ n| ≤
      f₂IncrementCoeff *
        (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n| +
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n)
  ell_increment : ∀ᶠ n in atTop,
    |sixNodeLowerExceptionalDynamicEnergySlope
          hlam completion hcard factorData (n + 1) -
        sixNodeLowerExceptionalDynamicEnergySlope
          hlam completion hcard factorData n| ≤
      ellIncrementCoeff *
        (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n| +
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n)

/-! ## Completion estimates -/

/-- Exact upper source/coercivity target for an independent contributor. -/
def SixNodeCompletionUpperFaceCoefficientIntrinsicProvider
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
      Nonempty (SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

/-- Exact reflected source/coercivity bridge target. -/
def SixNodeCompletionLowerFaceCoefficientIntrinsicProvider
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
      Nonempty (SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

/-- Upper increment target, parameterized by the source
choice so both developments use the same `f₂`. -/
def SixNodeCompletionUpperAdaptedQuotientCoefficientIncrementProvider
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
      ∀ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientCoefficientIncrementData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn source.f₂
          factorData)

/-- Reflected increment target. -/
def SixNodeCompletionLowerAdaptedQuotientCoefficientIncrementProvider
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
      ∀ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeLowerExceptionalAdaptedQuotientCoefficientIncrementData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn source.f₂
          factorData)

namespace SixNodeUpperExceptionalFaceCoefficientIntrinsicData

/-- Composition of the upper source and increment data. -/
def withCoefficientIncrements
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
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (increments : SixNodeUpperExceptionalAdaptedQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn source.f₂
        factorData) :
    SixNodeUpperExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData :=
  {
    f₂ := source.f₂
    f₂_bounded := source.f₂_bounded
    cIntrinsic := source.cIntrinsic
    sourceCoeff := source.sourceCoeff
    intrinsicAbsCoeff := source.intrinsicAbsCoeff
    f₂IncrementCoeff := increments.f₂IncrementCoeff
    ellIncrementCoeff := increments.ellIncrementCoeff
    cIntrinsic_pos := source.cIntrinsic_pos
    sourceCoeff_nonnegative := source.sourceCoeff_nonnegative
    intrinsicAbsCoeff_nonnegative := source.intrinsicAbsCoeff_nonnegative
    f₂IncrementCoeff_nonnegative := increments.f₂IncrementCoeff_nonnegative
    ellIncrementCoeff_nonnegative := increments.ellIncrementCoeff_nonnegative
    intrinsic := source.intrinsic
    intrinsic_abs := source.intrinsic_abs
    f₂_increment := increments.f₂_increment
    ell_increment := increments.ell_increment }

end SixNodeUpperExceptionalFaceCoefficientIntrinsicData

namespace SixNodeLowerExceptionalFaceCoefficientIntrinsicData

/-- Reflected conflict-free composition. -/
def withCoefficientIncrements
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
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (increments : SixNodeLowerExceptionalAdaptedQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn source.f₂
        factorData) :
    SixNodeLowerExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData :=
  {
    f₂ := source.f₂
    f₂_bounded := source.f₂_bounded
    cIntrinsic := source.cIntrinsic
    sourceCoeff := source.sourceCoeff
    intrinsicAbsCoeff := source.intrinsicAbsCoeff
    f₂IncrementCoeff := increments.f₂IncrementCoeff
    ellIncrementCoeff := increments.ellIncrementCoeff
    cIntrinsic_pos := source.cIntrinsic_pos
    sourceCoeff_nonnegative := source.sourceCoeff_nonnegative
    intrinsicAbsCoeff_nonnegative := source.intrinsicAbsCoeff_nonnegative
    f₂IncrementCoeff_nonnegative := increments.f₂IncrementCoeff_nonnegative
    ellIncrementCoeff_nonnegative := increments.ellIncrementCoeff_nonnegative
    intrinsic := source.intrinsic
    intrinsic_abs := source.intrinsic_abs
    f₂_increment := increments.f₂_increment
    ell_increment := increments.ell_increment }

end SixNodeLowerExceptionalFaceCoefficientIntrinsicData

/-- Compose independently proved upper providers. -/
theorem sixNodeCompletionUpperFaceCoefficientAndQuotientCoefficientIncrementProvider_of_parallel
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hsource : SixNodeCompletionUpperFaceCoefficientIntrinsicProvider
      hlam completion hcard)
    (hincrements : SixNodeCompletionUpperAdaptedQuotientCoefficientIncrementProvider
      hlam completion hcard) :
    SixNodeCompletionUpperFaceCoefficientAndQuotientCoefficientIncrementProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hsigma
  obtain ⟨source⟩ := hsource factorData external hneutral hexternal hside hsigma
  obtain ⟨increments⟩ :=
    hincrements factorData external hneutral hexternal hside hsigma source
  exact ⟨source.withCoefficientIncrements increments⟩

/-- Compose the reflected source and increment data. -/
theorem sixNodeCompletionLowerFaceCoefficientAndQuotientCoefficientIncrementProvider_of_parallel
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hsource : SixNodeCompletionLowerFaceCoefficientIntrinsicProvider
      hlam completion hcard)
    (hincrements : SixNodeCompletionLowerAdaptedQuotientCoefficientIncrementProvider
      hlam completion hcard) :
    SixNodeCompletionLowerFaceCoefficientAndQuotientCoefficientIncrementProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hrho
  obtain ⟨source⟩ := hsource factorData external hneutral hexternal hside hrho
  obtain ⟨increments⟩ :=
    hincrements factorData external hneutral hexternal hside hrho source
  exact ⟨source.withCoefficientIncrements increments⟩

end

end ProofProject
