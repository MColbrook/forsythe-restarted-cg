module

public import ProofProject.AdaptedQuotientIncrement
public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicSourceProduct

@[expose] public section


/-!
# Local estimates for the adapted quotient
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- Upper data with the two coefficient increments kept separate. -/
structure SixNodeUpperExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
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
  f₂IncrementCoeff : ℝ
  ellIncrementCoeff : ℝ
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  intrinsicAbsCoeff_nonnegative : 0 ≤ intrinsicAbsCoeff
  f₂IncrementCoeff_nonnegative : 0 ≤ f₂IncrementCoeff
  ellIncrementCoeff_nonnegative : 0 ≤ ellIncrementCoeff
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

/-- Reflected coefficient-increment package. -/
structure SixNodeLowerExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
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
  f₂IncrementCoeff : ℝ
  ellIncrementCoeff : ℝ
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  intrinsicAbsCoeff_nonnegative : 0 ≤ intrinsicAbsCoeff
  f₂IncrementCoeff_nonnegative : 0 ≤ f₂IncrementCoeff
  ellIncrementCoeff_nonnegative : 0 ≤ ellIncrementCoeff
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

/-! ## completion coefficient-increment providers -/

/-- Upper completion provider at the analytic-coefficient boundary
of the exceptional-face coefficient. -/
def SixNodeCompletionUpperFaceCoefficientAndQuotientCoefficientIncrementProvider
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
      Nonempty (SixNodeUpperExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

/-- Reflected completion provider at the same boundary. -/
def SixNodeCompletionLowerFaceCoefficientAndQuotientCoefficientIncrementProvider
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
      Nonempty (SixNodeLowerExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

namespace SixNodeUpperExceptionalFaceCoefficientAndQuotientCoefficientIncrementData

/-- The separate analytic coefficient increments imply the upper dynamic
local package. -/
theorem toDynamicLocalData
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
    (data : SixNodeUpperExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    Nonempty (SixNodeUpperExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) := by
  obtain ⟨B, hB, hf₂⟩ := data.f₂_bounded
  obtain ⟨ell0, hell0, hell⟩ :=
    factorData.exists_eventually_upperExceptionalDynamicEnergySlope_lowerBound
      hlam hblock completion hcard hsigma
  let S : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) rho n *
        |factorData.upperExceptionalPhysicalA n| +
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        |factorData.upperExceptionalPhysicalQ n| +
      sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData n
  have hS (n : ℕ) : 0 ≤ S n := by
    have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := by
      simpa [sixNodeUpperExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
    have hT := factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n
    dsimp only [S]
    exact add_nonneg
      (add_nonneg (mul_nonneg hd (abs_nonneg _))
        (mul_nonneg hv (abs_nonneg _))) hT
  let Ck := data.f₂IncrementCoeff / ell0 +
    B * data.ellIncrementCoeff / ell0 ^ 2
  have hCk : 0 ≤ Ck := by
    dsimp only [Ck]
    exact add_nonneg
      (div_nonneg data.f₂IncrementCoeff_nonnegative hell0.le)
      (div_nonneg
        (mul_nonneg hB data.ellIncrementCoeff_nonnegative)
        (sq_nonneg ell0))
  have hkappa : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa data.f₂
            (sixNodeUpperExceptionalDynamicEnergySlope
              hlam completion hcard factorData) (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa data.f₂
            (sixNodeUpperExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| ≤
        Ck * S n := by
    have h := eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_increment_le
      (f₂ := data.f₂)
      (ell := sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData)
      (S := S) hell0 hB data.f₂IncrementCoeff_nonnegative
        data.ellIncrementCoeff_nonnegative hS hf₂ hell
        (by simpa only [S] using data.f₂_increment)
        (by simpa only [S] using data.ell_increment)
    simpa only [Ck] using h
  exact ⟨{
    f₂ := data.f₂
    f₂_bounded := data.f₂_bounded
    cIntrinsic := data.cIntrinsic
    sourceCoeff := data.sourceCoeff
    intrinsicAbsCoeff := data.intrinsicAbsCoeff
    kappaIncrementCoeff := Ck
    cIntrinsic_pos := data.cIntrinsic_pos
    sourceCoeff_nonnegative := data.sourceCoeff_nonnegative
    intrinsicAbsCoeff_nonnegative := data.intrinsicAbsCoeff_nonnegative
    kappaIncrementCoeff_nonnegative := hCk
    intrinsic := data.intrinsic
    intrinsic_abs := data.intrinsic_abs
    kappa_increment := by simpa only [S] using hkappa }⟩

end SixNodeUpperExceptionalFaceCoefficientAndQuotientCoefficientIncrementData

namespace SixNodeLowerExceptionalFaceCoefficientAndQuotientCoefficientIncrementData

/-- Reflected quotient-rule assembly. -/
theorem toDynamicLocalData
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
    (data : SixNodeLowerExceptionalFaceCoefficientAndQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    Nonempty (SixNodeLowerExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) := by
  obtain ⟨B, hB, hf₂⟩ := data.f₂_bounded
  obtain ⟨ell0, hell0, hell⟩ :=
    factorData.exists_eventually_lowerExceptionalDynamicEnergySlope_lowerBound
      hlam hblock completion hcard hrho
  let S : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) sigma n *
        |factorData.lowerExceptionalPhysicalA n| +
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        |factorData.lowerExceptionalPhysicalQ n| +
      sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData n
  have hS (n : ℕ) : 0 ≤ S n := by
    have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := by
      simpa [sixNodeLowerExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
    have hT := factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n
    dsimp only [S]
    exact add_nonneg
      (add_nonneg (mul_nonneg hd (abs_nonneg _))
        (mul_nonneg hv (abs_nonneg _))) hT
  let Ck := data.f₂IncrementCoeff / ell0 +
    B * data.ellIncrementCoeff / ell0 ^ 2
  have hCk : 0 ≤ Ck := by
    dsimp only [Ck]
    exact add_nonneg
      (div_nonneg data.f₂IncrementCoeff_nonnegative hell0.le)
      (div_nonneg
        (mul_nonneg hB data.ellIncrementCoeff_nonnegative)
        (sq_nonneg ell0))
  have hkappa : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa data.f₂
            (sixNodeLowerExceptionalDynamicEnergySlope
              hlam completion hcard factorData) (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa data.f₂
            (sixNodeLowerExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| ≤
        Ck * S n := by
    have h := eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_increment_le
      (f₂ := data.f₂)
      (ell := sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData)
      (S := S) hell0 hB data.f₂IncrementCoeff_nonnegative
        data.ellIncrementCoeff_nonnegative hS hf₂ hell
        (by simpa only [S] using data.f₂_increment)
        (by simpa only [S] using data.ell_increment)
    simpa only [Ck] using h
  exact ⟨{
    f₂ := data.f₂
    f₂_bounded := data.f₂_bounded
    cIntrinsic := data.cIntrinsic
    sourceCoeff := data.sourceCoeff
    intrinsicAbsCoeff := data.intrinsicAbsCoeff
    kappaIncrementCoeff := Ck
    cIntrinsic_pos := data.cIntrinsic_pos
    sourceCoeff_nonnegative := data.sourceCoeff_nonnegative
    intrinsicAbsCoeff_nonnegative := data.intrinsicAbsCoeff_nonnegative
    kappaIncrementCoeff_nonnegative := hCk
    intrinsic := data.intrinsic
    intrinsic_abs := data.intrinsic_abs
    kappa_increment := by simpa only [S] using hkappa }⟩

end SixNodeLowerExceptionalFaceCoefficientAndQuotientCoefficientIncrementData

/-- Quotient-rule conversion of the upper completion provider. -/
theorem sixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider_of_coefficientIncrements
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (provider : SixNodeCompletionUpperFaceCoefficientAndQuotientCoefficientIncrementProvider
      hlam completion hcard) :
    SixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hsigma
  obtain ⟨data⟩ := provider factorData external hneutral hexternal hside hsigma
  exact data.toDynamicLocalData hblock hsigma

/-- Reflected quotient-rule conversion of the lower completion provider. -/
theorem sixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider_of_coefficientIncrements
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (provider : SixNodeCompletionLowerFaceCoefficientAndQuotientCoefficientIncrementProvider
      hlam completion hcard) :
    SixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hrho
  obtain ⟨data⟩ := provider factorData external hneutral hexternal hside hrho
  exact data.toDynamicLocalData hblock hrho

end

end ProofProject
