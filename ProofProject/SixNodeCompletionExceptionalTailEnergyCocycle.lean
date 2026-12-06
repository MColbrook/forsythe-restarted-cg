module

public import ProofProject.SixNodeCompletionExceptionalTailEnergyBounds

@[expose] public section

/-! # Adapted exceptional tail-energy cocycles -/

namespace ProofProject

noncomputable section

open Filter Set
open Asymptotics
open SixNodePseudoOrbitFactorSequenceData
open scoped BigOperators Topology

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Completion upper certificate constructor. discharge every tail field: the first remaining local input is precisely
`hstep`, the adapted return inequality with the displayed
remainder. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalAdaptedCocycleCertificate_of_tailCocycle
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
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hq : Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeUpperExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hrawError : Summable rawError)
    {external : iota}
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N rho external n -
        sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
        hlam completion hcard N rho external) := by
  obtain ⟨herror, herrorTail⟩ :=
    factorData.upperExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hsigma hC hepsilon
  exact
    { adapted := sixNodeUpperExceptionalAdaptedQ
        hlam completion hcard N factorData kappa
      transverse := sixNodeUpperExceptionalPhysicalTransverse
        hlam completion hcard N factorData
      dissipation := sixNodeUpperExceptionalBoundaryDissipation
        hlam completion hcard N factorData c
      descentError := sixNodeUpperExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon
      rawError := rawError
      adapted_tendsto_zero :=
        factorData.upperExceptionalAdaptedQ_tendsto_zero
          hlam hblock completion hcard kappa hsigma hq hkappa
      dissipation_nonnegative :=
        factorData.upperExceptionalBoundaryDissipation_nonnegative
          hlam completion hcard N hc
      descentError_summable := herror
      adapted_descent := hstep
      descentError_absoluteTail_isLittleO := herrorTail
      transverse_sub_adapted_isLittleO := htransverse
      rawError_summable := hrawError
      correctedFirstVariation_bound := hfirstVariation }

/-- Reflected certificate constructor. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalAdaptedCocycleCertificate_of_tailCocycle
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
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hq : Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeLowerExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hrawError : Summable rawError)
    {external : iota}
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N sigma external n -
        sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
        hlam completion hcard N sigma external) := by
  obtain ⟨herror, herrorTail⟩ :=
    factorData.lowerExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hrho hC hepsilon
  exact
    { adapted := sixNodeLowerExceptionalAdaptedQ
        hlam completion hcard N factorData kappa
      transverse := sixNodeLowerExceptionalPhysicalTransverse
        hlam completion hcard N factorData
      dissipation := sixNodeLowerExceptionalBoundaryDissipation
        hlam completion hcard N factorData c
      descentError := sixNodeLowerExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon
      rawError := rawError
      adapted_tendsto_zero :=
        factorData.lowerExceptionalAdaptedQ_tendsto_zero
          hlam hblock completion hcard kappa hrho hq hkappa
      dissipation_nonnegative :=
        factorData.lowerExceptionalBoundaryDissipation_nonnegative
          hlam completion hcard N hc
      descentError_summable := herror
      adapted_descent := hstep
      descentError_absoluteTail_isLittleO := herrorTail
      transverse_sub_adapted_isLittleO := htransverse
      rawError_summable := hrawError
      correctedFirstVariation_bound := hfirstVariation }

/-! ## Source-normalized exceptional certificates

The multiplier first variation is not normalized to have unit coefficient
in the face shear.  On a neutral upper lobe its coefficient is
`4 / (mu 4 - h)`; after order reflection it is `4 / (h - mu 1)`.  The
following scalar adapter multiplies the entire adapted descent by that
positive constant. -/

def scaledExceptionalAdaptedCocycleCertificate
    {defect corrected adapted transverse dissipation descentError rawError :
      ℕ → ℝ}
    (scale : ℝ) (hscale : 0 ≤ scale)
    (hadaptedZero : Tendsto adapted atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (hdescentError : Summable (fun n ↦ |descentError n|))
    (hdescentErrorNonnegative : ∀ n, 0 ≤ descentError n)
    (hstep : ∀ n, adapted (n + 1) - adapted n ≤
      -dissipation n + descentError n)
    (htail : absoluteTail descentError =o[atTop] defect)
    (happrox : (fun n ↦ transverse n - adapted n) =o[atTop] defect)
    (hrawError : Summable rawError)
    (hcancellation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |corrected n - scale * transverse n| ≤
        K * defect n ^ 2 + rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate defect corrected := by
  have hdescentError' : Summable descentError := by
    simpa only [abs_of_nonneg (hdescentErrorNonnegative _)] using
      hdescentError
  have hscaledErrorNonnegative (n : ℕ) :
      0 ≤ scale * descentError n :=
    mul_nonneg hscale (hdescentErrorNonnegative n)
  have hscaledError : Summable (fun n ↦
      |scale * descentError n|) := by
    have hsum := hdescentError'.mul_left scale
    simpa only [abs_of_nonneg (hscaledErrorNonnegative _)] using hsum
  have hscaledTail :
      absoluteTail (fun n ↦ scale * descentError n) =o[atTop] defect := by
    have hmul := htail.const_mul_left scale
    apply hmul.congr
    · intro n
      exact (absoluteTail_const_mul_eq hdescentError'
        hdescentErrorNonnegative hscale n).symm
    · intro n
      rfl
  have hscaledApprox : (fun n ↦
      scale * transverse n - scale * adapted n) =o[atTop] defect := by
    have hmul := happrox.const_mul_left scale
    apply hmul.congr
    · intro n
      ring
    · intro n
      rfl
  exact
    { adapted := fun n ↦ scale * adapted n
      transverse := fun n ↦ scale * transverse n
      dissipation := fun n ↦ scale * dissipation n
      descentError := fun n ↦ scale * descentError n
      rawError := rawError
      adapted_tendsto_zero := by
        simpa only [mul_zero] using
          (tendsto_const_nhds.mul hadaptedZero)
      dissipation_nonnegative := fun n ↦
        mul_nonneg hscale (hdissipation n)
      descentError_summable := hscaledError
      adapted_descent := by
        intro n
        calc
          scale * adapted (n + 1) - scale * adapted n =
              scale * (adapted (n + 1) - adapted n) := by ring
          _ ≤ scale * (-dissipation n + descentError n) :=
            mul_le_mul_of_nonneg_left (hstep n) hscale
          _ = -(scale * dissipation n) + scale * descentError n := by ring
      descentError_absoluteTail_isLittleO := hscaledTail
      transverse_sub_adapted_isLittleO := hscaledApprox
      rawError_summable := hrawError
      correctedFirstVariation_bound := hcancellation }

/-- Upper certificate with the exact neutral-cocycle shear
coefficient retained. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalScaledAdaptedCocycleCertificate_of_tailCocycle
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
    (scale : ℝ) (hscale : 0 ≤ scale)
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hq : Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeUpperExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hrawError : Summable rawError)
    {external : iota}
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N rho external n -
        scale * sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
        hlam completion hcard N rho external) := by
  obtain ⟨herror, herrorTail⟩ :=
    factorData.upperExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hsigma hC hepsilon
  apply scaledExceptionalAdaptedCocycleCertificate
    scale hscale
    (factorData.upperExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hsigma hq hkappa)
    (factorData.upperExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    herror
  · intro n
    unfold sixNodeUpperExceptionalTailCocycleRemainder
    exact add_nonneg
      (mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (abs_nonneg _)
        (factorData.upperExceptionalTailEnergy_nonnegative
          hlam completion hcard n))
  · exact hstep
  · exact herrorTail
  · exact htransverse
  · exact hrawError
  · exact hfirstVariation

/-- Reflected source-normalized certificate. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalScaledAdaptedCocycleCertificate_of_tailCocycle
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
    (scale : ℝ) (hscale : 0 ≤ scale)
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hq : Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeLowerExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hrawError : Summable rawError)
    {external : iota}
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N sigma external n -
        scale * sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
        hlam completion hcard N sigma external) := by
  obtain ⟨herror, herrorTail⟩ :=
    factorData.lowerExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hrho hC hepsilon
  apply scaledExceptionalAdaptedCocycleCertificate
    scale hscale
    (factorData.lowerExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hrho hq hkappa)
    (factorData.lowerExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    herror
  · intro n
    unfold sixNodeLowerExceptionalTailCocycleRemainder
    exact add_nonneg
      (mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (abs_nonneg _)
        (factorData.lowerExceptionalTailEnergy_nonnegative
          hlam completion hcard n))
  · exact hstep
  · exact herrorTail
  · exact htransverse
  · exact hrawError
  · exact hfirstVariation

/-! ## Exact exceptional witnesses from the local inputs -/

/-- The upper estimate, its source-coordinate comparison, and the
canonical first-variation cancellation now feed the existing radial bridge
all the way to the exact exceptional cocycle witness. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycle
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hq : Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeUpperExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hrawError : Summable rawError)
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N rho external n -
        sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external := by
  apply
    sixNodeUpperExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
      hlam hblock hnonzero completion hcard N rho external hneutral hexternal
  exact factorData.upperExceptionalAdaptedCocycleCertificate_of_tailCocycle
    hlam hblock completion hcard kappa epsilon rawError C c hsigma hq hkappa
      hepsilon hC hc hstep htransverse hrawError hfirstVariation

/-- Reflected exact exceptional cocycle witness. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycle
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hq : Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeLowerExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hrawError : Summable rawError)
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N sigma external n -
        sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external := by
  apply
    sixNodeLowerExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
      hlam hblock hnonzero completion hcard N sigma external hneutral hexternal
  exact factorData.lowerExceptionalAdaptedCocycleCertificate_of_tailCocycle
    hlam hblock completion hcard kappa epsilon rawError C c hrho hq hkappa
      hepsilon hC hc hstep htransverse hrawError hfirstVariation

/-- The exact remaining local upper-face data, after all
completion tail budgets have been discharged. -/
structure SixNodeUpperExceptionalTailCocycleLocalData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) where
  kappa : ℕ → ℝ
  epsilon : ℕ → ℝ
  rawError : ℕ → ℝ
  C : ℝ
  c : ℝ
  kappa_bounded : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K
  epsilon_tendsto_zero : Tendsto epsilon atTop (nhds 0)
  C_nonnegative : 0 ≤ C
  c_nonnegative : 0 ≤ c
  adapted_descent : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
    hlam completion hcard N factorData kappa
      (sixNodeUpperExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon) c
  rawError_summable : Summable rawError
  correctedFirstVariation_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard N rho rhoReturn external n -
      sixNodeUpperExceptionalCanonicalTransverseScale
          (orderedCompletionSpectrum hlam completion hcard) (lam external) *
        sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        rawError n

/-- Order-reflected local data. -/
structure SixNodeLowerExceptionalTailCocycleLocalData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) where
  kappa : ℕ → ℝ
  epsilon : ℕ → ℝ
  rawError : ℕ → ℝ
  C : ℝ
  c : ℝ
  kappa_bounded : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K
  epsilon_tendsto_zero : Tendsto epsilon atTop (nhds 0)
  C_nonnegative : 0 ≤ C
  c_nonnegative : 0 ≤ c
  adapted_descent : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
    hlam completion hcard N factorData kappa
      (sixNodeLowerExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon) c
  rawError_summable : Summable rawError
  correctedFirstVariation_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard N sigma sigmaReturn external n -
      sixNodeLowerExceptionalCanonicalTransverseScale
          (orderedCompletionSpectrum hlam completion hcard) (lam external) *
        sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        rawError n

/-- Local-data wrapper for the exact upper witness. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleLocalData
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (localData : SixNodeUpperExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external := by
  let scale := sixNodeUpperExceptionalCanonicalTransverseScale
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hscale : 0 ≤ scale := by
    exact (sixNodeUpperExceptionalCanonicalTransverseScale_pos
      (orderedCompletionSpectrum_strictMono hlam completion hcard)
      hexternal).le
  let rawError :=
    sixNodeUpperExceptionalCanonicalRawErrorFromExactReturn
      (orderedCompletionSpectrum hlam completion hcard) (lam external)
        rho rhoReturn localData.rawError
  have hcorrection :=
    factorData.summable_upperExceptionalCorrection_next_sub_return
      hlam completion hcard external hrootRho
  have hrawError : Summable rawError := by
    change Summable (fun n ↦ localData.rawError n +
      |sixNodeUpperExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (rho (n + 1)) -
        sixNodeUpperExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (rhoReturn n)|)
    exact localData.rawError_summable.add hcorrection
  have hfirstVariation :=
    sixNodeUpperExceptionalCanonicalBound_of_exactReturnBound
      hlam completion hcard N rho rhoReturn external scale
        (sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData)
        localData.rawError localData.correctedFirstVariation_bound
  apply
    sixNodeUpperExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
      hlam hblock hnonzero completion hcard N rho external hneutral hexternal
  exact factorData.upperExceptionalScaledAdaptedCocycleCertificate_of_tailCocycle
    hlam hblock completion hcard scale hscale
      localData.kappa localData.epsilon rawError
      localData.C localData.c hsigma
      (factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
        hlam hblock hnonzero completion hcard)
      localData.kappa_bounded localData.epsilon_tendsto_zero
      localData.C_nonnegative localData.c_nonnegative localData.adapted_descent
      (factorData.upperExceptionalPhysicalTransverse_sub_adapted_isLittleO
        hlam hblock completion hcard localData.kappa hsigma
          localData.kappa_bounded)
      hrawError
      (by simpa only [scale, rawError] using hfirstVariation)

/-- Reflected local-data witness wrapper. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleLocalData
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (localData : SixNodeLowerExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external := by
  let scale := sixNodeLowerExceptionalCanonicalTransverseScale
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hscale : 0 ≤ scale := by
    exact (sixNodeLowerExceptionalCanonicalTransverseScale_pos
      (orderedCompletionSpectrum_strictMono hlam completion hcard)
      hexternal).le
  let rawError :=
    sixNodeLowerExceptionalCanonicalRawErrorFromExactReturn
      (orderedCompletionSpectrum hlam completion hcard) (lam external)
        sigma sigmaReturn localData.rawError
  have hcorrection :=
    factorData.summable_lowerExceptionalCorrection_next_sub_return
      hlam completion hcard external hrootSigma
  have hrawError : Summable rawError := by
    change Summable (fun n ↦ localData.rawError n +
      |sixNodeLowerExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (sigma (n + 1)) -
        sixNodeLowerExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (sigmaReturn n)|)
    exact localData.rawError_summable.add hcorrection
  have hfirstVariation :=
    sixNodeLowerExceptionalCanonicalBound_of_exactReturnBound
      hlam completion hcard N sigma sigmaReturn external scale
        (sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData)
        localData.rawError localData.correctedFirstVariation_bound
  apply
    sixNodeLowerExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
      hlam hblock hnonzero completion hcard N sigma external hneutral hexternal
  exact factorData.lowerExceptionalScaledAdaptedCocycleCertificate_of_tailCocycle
    hlam hblock completion hcard scale hscale
      localData.kappa localData.epsilon rawError
      localData.C localData.c hrho
      (factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
        hlam hblock hnonzero completion hcard)
      localData.kappa_bounded localData.epsilon_tendsto_zero
      localData.C_nonnegative localData.c_nonnegative localData.adapted_descent
      (factorData.lowerExceptionalPhysicalTransverse_sub_adapted_isLittleO
        hlam hblock completion hcard localData.kappa hrho
          localData.kappa_bounded)
      hrawError
      (by simpa only [scale, rawError] using hfirstVariation)

/-! ## Raw exceptional chart packages for the final completion closure -/

/-- Transport only the displayed weight family of a factor sequence.  The
root sequences are unchanged.  Keeping this transport separate makes all
scalar normal coordinates insensitive to the dependent cast. -/
def SixNodePseudoOrbitFactorSequenceData.castWeight
    {mu : Fin 6 → ℝ} {w₁ w₂ : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (h : w₁ = w₂)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w₂ rho sigma rhoReturn sigmaReturn) :
    SixNodePseudoOrbitFactorSequenceData
      mu w₁ rho sigma rhoReturn sigmaReturn :=
  cast (congrArg (fun w ↦ SixNodePseudoOrbitFactorSequenceData
    mu w rho sigma rhoReturn sigmaReturn) h.symm) factorData

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.castWeight_lowerIncomingNormal
    {mu : Fin 6 → ℝ} {w₁ w₂ : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (h : w₁ = w₂)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w₂ rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    (factorData.castWeight h).lowerIncomingNormal n =
      factorData.lowerIncomingNormal n := by
  cases h
  rfl

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.castWeight_upperIncomingNormal
    {mu : Fin 6 → ℝ} {w₁ w₂ : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (h : w₁ = w₂)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w₂ rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    (factorData.castWeight h).upperIncomingNormal n =
      factorData.upperIncomingNormal n := by
  cases h
  rfl

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.castWeight_normal0_eval
    {mu : Fin 6 → ℝ} {w₁ w₂ : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (h : w₁ = w₂)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w₂ rho sigma rhoReturn sigmaReturn) (n : ℕ) (x : ℝ) :
    ((factorData.castWeight h).block n).normal0.eval x =
      (factorData.block n).normal0.eval x := by
  cases h
  rfl

/-- The completion-specific tail of a factor sequence. Unlike the generic
`shift`, its displayed weight index is reassociated to `(N + M) + n`; this is
the exact form expected by all completion exceptional chart
structures. -/
def SixNodePseudoOrbitFactorSequenceData.completionTail
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (M : ℕ) :
    SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        ((N + M) + n))
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n)) := by
  let h :
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        ((N + M) + n)) =
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        (N + (M + n))) := by
    funext n
    rw [Nat.add_assoc]
  exact (factorData.shift M).castWeight h

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperExceptionalPhysicalQ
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
    (factorData.completionTail hlam completion hcard M).upperExceptionalPhysicalQ n =
      factorData.upperExceptionalPhysicalQ (M + n) := by
  unfold completionTail upperExceptionalPhysicalQ
  dsimp only
  rw [SixNodePseudoOrbitFactorSequenceData.castWeight_upperIncomingNormal]
  rfl

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerExceptionalPhysicalQ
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
    (factorData.completionTail hlam completion hcard M).lowerExceptionalPhysicalQ n =
      factorData.lowerExceptionalPhysicalQ (M + n) := by
  unfold completionTail lowerExceptionalPhysicalQ
  dsimp only
  rw [SixNodePseudoOrbitFactorSequenceData.castWeight_lowerIncomingNormal]
  rfl

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperExceptionalPhysicalA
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
    (factorData.completionTail hlam completion hcard M).upperExceptionalPhysicalA n =
      factorData.upperExceptionalPhysicalA (M + n) := by
  unfold completionTail upperExceptionalPhysicalA
  dsimp only
  rw [SixNodePseudoOrbitFactorSequenceData.castWeight_lowerIncomingNormal]
  rfl

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerExceptionalPhysicalA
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
    (factorData.completionTail hlam completion hcard M).lowerExceptionalPhysicalA n =
      factorData.lowerExceptionalPhysicalA (M + n) := by
  unfold completionTail lowerExceptionalPhysicalA
  dsimp only
  rw [SixNodePseudoOrbitFactorSequenceData.castWeight_upperIncomingNormal]
  rfl

@[simp]
theorem completionTail_upperExceptionalOmittedMass
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N M n : ℕ) :
    sixNodeUpperExceptionalOmittedMass hlam completion hcard (N + M) n =
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N (M + n) := by
  simp only [sixNodeUpperExceptionalOmittedMass, Nat.add_assoc]

@[simp]
theorem completionTail_lowerExceptionalOmittedMass
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N M n : ℕ) :
    sixNodeLowerExceptionalOmittedMass hlam completion hcard (N + M) n =
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N (M + n) := by
  simp only [sixNodeLowerExceptionalOmittedMass, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperExternalTaylorRemainder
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
    sixNodeUpperExceptionalExternalTaylorRemainder
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeUpperExceptionalExternalTaylorRemainder
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeUpperExceptionalExternalTaylorRemainder,
    sixNodeUpperExceptionalExternalPhysicalQSlice,
    sixNodeUpperExceptionalExternalSourceCoefficient, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerExternalTaylorRemainder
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
    sixNodeLowerExceptionalExternalTaylorRemainder
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeLowerExceptionalExternalTaylorRemainder
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeLowerExceptionalExternalTaylorRemainder,
    sixNodeLowerExceptionalExternalPhysicalQSlice,
    sixNodeLowerExceptionalExternalSourceCoefficient, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperFaceCoefficientIntrinsicSource
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (M n : ℕ) :
    sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M)
        (fun j ↦ f₂ (M + j)) n =
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ (M + n) := by
  simp [sixNodeUpperExceptionalFaceCoefficientIntrinsicSource,
    sixNodeUpperExceptionalExternalPhysicalQSlice, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerFaceCoefficientIntrinsicSource
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (M n : ℕ) :
    sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M)
        (fun j ↦ f₂ (M + j)) n =
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ (M + n) := by
  simp [sixNodeLowerExceptionalFaceCoefficientIntrinsicSource,
    sixNodeLowerExceptionalExternalPhysicalQSlice, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperAdaptedQuotientaVIncrementRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell : ℕ → ℝ) (M n : ℕ) :
    sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M)
        (fun j ↦ ell (M + j)) n =
      sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData ell (M + n) := by
  simp [sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerAdaptedQuotientaVIncrementRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell : ℕ → ℝ) (M n : ℕ) :
    sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M)
        (fun j ↦ ell (M + j)) n =
      sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData ell (M + n) := by
  simp [sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperTailEnergy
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
    sixNodeUpperExceptionalTailEnergy
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeUpperExceptionalTailEnergy,
    sixNodeUpperExceptionalPivotDissipation, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerTailEnergy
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
    sixNodeLowerExceptionalTailEnergy
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeLowerExceptionalTailEnergy,
    sixNodeLowerExceptionalPivotDissipation, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperFactoredProductEnvelope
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
    sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeUpperExceptionalFactoredProductEnvelope,
    sixNodeUpperExceptionalPivotDissipation, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerFactoredProductEnvelope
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
    sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData (M + n) := by
  simp [sixNodeLowerExceptionalFactoredProductEnvelope,
    sixNodeLowerExceptionalPivotDissipation, Nat.add_assoc]

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_upperPhysicalTransverse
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
    sixNodeUpperExceptionalPhysicalTransverse
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeUpperExceptionalPhysicalTransverse
        hlam completion hcard N factorData (M + n) := by
  unfold sixNodeUpperExceptionalPhysicalTransverse upperExceptionalFaceE
    completionTail
  dsimp only
  rw [SixNodePseudoOrbitFactorSequenceData.castWeight_normal0_eval]
  rfl

@[simp]
theorem SixNodePseudoOrbitFactorSequenceData.completionTail_lowerPhysicalTransverse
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
    sixNodeLowerExceptionalPhysicalTransverse
        hlam completion hcard (N + M)
        (factorData.completionTail hlam completion hcard M) n =
      sixNodeLowerExceptionalPhysicalTransverse
        hlam completion hcard N factorData (M + n) := by
  unfold sixNodeLowerExceptionalPhysicalTransverse lowerExceptionalFaceE
    completionTail
  dsimp only
  rw [SixNodePseudoOrbitFactorSequenceData.castWeight_normal0_eval]
  rfl

@[simp]
theorem completionTail_upperExactReturnCorrectedFirstVariation
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N M : ℕ) (rho rhoReturn : ℕ → ℝ) (external : iota) (n : ℕ) :
    sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard (N + M)
        (fun j ↦ rho (M + j)) (fun j ↦ rhoReturn (M + j)) external n =
      sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard N rho rhoReturn external (M + n) := by
  simp [sixNodeUpperExceptionalExactReturnCorrectedFirstVariation,
    Nat.add_assoc]

@[simp]
theorem completionTail_lowerExactReturnCorrectedFirstVariation
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N M : ℕ) (sigma sigmaReturn : ℕ → ℝ) (external : iota) (n : ℕ) :
    sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard (N + M)
        (fun j ↦ sigma (M + j)) (fun j ↦ sigmaReturn (M + j)) external n =
      sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard N sigma sigmaReturn external (M + n) := by
  simp [sixNodeLowerExceptionalExactReturnCorrectedFirstVariation,
    Nat.add_assoc]

/-- Exact upper exceptional chart hypotheses remaining after the algebra,
external compactness, and tail-energy arguments in this file. The two
`correction_*` fields are the fixed-`kappa` and change-of-`kappa`
product groups, rather than a repackaged assumption. -/
structure SixNodeUpperExceptionalTailCocycleRawChartData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) where
  ell : ℕ → ℝ
  f₂ : ℕ → ℝ
  c0 : ℝ
  sourceCoeff : ℝ
  kappaBound : ℝ
  fixedProductCoeff : ℝ
  changeProductCoeff : ℝ
  externalTaylorCoeff : ℝ
  c0_pos : 0 < c0
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  kappaBound_nonnegative : 0 ≤ kappaBound
  fixedProductCoeff_nonnegative : 0 ≤ fixedProductCoeff
  changeProductCoeff_nonnegative : 0 ≤ changeProductCoeff
  externalTaylorCoeff_nonnegative : 0 ≤ externalTaylorCoeff
  ell_ne_zero : ∀ n, ell n ≠ 0
  kappa_bounded : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound
  signedSource : SixNodeUpperExceptionalFaceCoefficientSignedSourceData
    hlam completion hcard N factorData f₂ c0 sourceCoeff
  correction_fixed_product : ∀ n,
    |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData ell n| *
          |factorData.upperExceptionalPhysicalQ n| +
      |sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n| +
      |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n| ≤
      fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  correction_kappa_change : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N (n + 1)| *
        |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
      changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  externalTaylor : ∀ n,
    |sixNodeUpperExceptionalExternalTaylorRemainder
        hlam completion hcard N factorData n| ≤
      externalTaylorCoeff *
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2
  rawError : ℕ → ℝ
  rawError_summable : Summable rawError
  correctedFirstVariation_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard N rho rhoReturn external n -
      sixNodeUpperExceptionalCanonicalTransverseScale
          (orderedCompletionSpectrum hlam completion hcard) (lam external) *
        sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        rawError n

/-- Reflected raw exceptional chart package. -/
structure SixNodeLowerExceptionalTailCocycleRawChartData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) where
  ell : ℕ → ℝ
  f₂ : ℕ → ℝ
  c0 : ℝ
  sourceCoeff : ℝ
  kappaBound : ℝ
  fixedProductCoeff : ℝ
  changeProductCoeff : ℝ
  externalTaylorCoeff : ℝ
  c0_pos : 0 < c0
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  kappaBound_nonnegative : 0 ≤ kappaBound
  fixedProductCoeff_nonnegative : 0 ≤ fixedProductCoeff
  changeProductCoeff_nonnegative : 0 ≤ changeProductCoeff
  externalTaylorCoeff_nonnegative : 0 ≤ externalTaylorCoeff
  ell_ne_zero : ∀ n, ell n ≠ 0
  kappa_bounded : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound
  signedSource : SixNodeLowerExceptionalFaceCoefficientSignedSourceData
    hlam completion hcard N factorData f₂ c0 sourceCoeff
  correction_fixed_product : ∀ n,
    |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData ell n| *
          |factorData.lowerExceptionalPhysicalQ n| +
      |sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n| +
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n| ≤
      fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  correction_kappa_change : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N (n + 1)| *
        |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
      changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  externalTaylor : ∀ n,
    |sixNodeLowerExceptionalExternalTaylorRemainder
        hlam completion hcard N factorData n| ≤
      externalTaylorCoeff *
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2
  rawError : ℕ → ℝ
  rawError_summable : Summable rawError
  correctedFirstVariation_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
        hlam completion hcard N sigma sigmaReturn external n -
      sixNodeLowerExceptionalCanonicalTransverseScale
          (orderedCompletionSpectrum hlam completion hcard) (lam external) *
        sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        rawError n

/-- A single completion-tail shift turns the source's eventual upper-face
chart estimates into the all-indexed fields of `RawChartData`.
No finite-prefix inequality is added: the completion offset, all four root
sequences, the factor blocks, and the two chart coefficients are shifted
together. -/
theorem exists_completionTail_upperExceptionalTailCocycleRawChartData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (ell f₂ : ℕ → ℝ)
    (c0 sourceCoeff kappaBound fixedProductCoeff changeProductCoeff
      externalTaylorCoeff : ℝ)
    (hc0 : 0 < c0)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hkappaBound : 0 ≤ kappaBound)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hexternalTaylorCoeff : 0 ≤ externalTaylorCoeff)
    (hell : ∀ᶠ n in atTop, ell n ≠ 0)
    (hkappa : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound)
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|))
    (hexternal : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i)
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hTaylor : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2)
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N rho rhoReturn external n -
        sixNodeUpperExceptionalCanonicalTransverseScale
            (orderedCompletionSpectrum hlam completion hcard) (lam external) *
          sixNodeUpperExceptionalPhysicalTransverse
            hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    ∃ M : ℕ, Nonempty (SixNodeUpperExceptionalTailCocycleRawChartData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M) external) := by
  have hall : ∀ᶠ n in atTop,
      ell n ≠ 0 ∧
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound ∧
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|) ∧
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i ∧
      (|sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      (|sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 := by
    filter_upwards [hell, hkappa, hintrinsic, hexternal, hfixed, hchange,
      hTaylor] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  refine ⟨M, ⟨{
    ell := fun n ↦ ell (M + n)
    f₂ := fun n ↦ f₂ (M + n)
    c0 := c0
    sourceCoeff := sourceCoeff
    kappaBound := kappaBound
    fixedProductCoeff := fixedProductCoeff
    changeProductCoeff := changeProductCoeff
    externalTaylorCoeff := externalTaylorCoeff
    c0_pos := hc0
    sourceCoeff_nonnegative := hsourceCoeff
    kappaBound_nonnegative := hkappaBound
    fixedProductCoeff_nonnegative := hfixedProductCoeff
    changeProductCoeff_nonnegative := hchangeProductCoeff
    externalTaylorCoeff_nonnegative := hexternalTaylorCoeff
    ell_ne_zero := by
      intro n
      exact (hM (M + n) (Nat.le_add_right M n)).1
    kappa_bounded := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa] using hn
    signedSource := {
      intrinsic_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.1
        simpa [sixNodeUpperExceptionalPivotDissipation, Nat.add_assoc] using hn
      external_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.1
        simpa [sixNodeUpperExceptionalExternalSourceCoefficient,
          Nat.add_assoc] using hn }
    correction_fixed_product := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.1
      simpa [Nat.add_assoc] using hn
    correction_kappa_change := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa, Nat.add_assoc] using hn
    externalTaylor := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.2
      simpa [Nat.add_assoc] using hn
    rawError := fun n ↦ rawError (M + n)
    rawError_summable := by
      have htail := (summable_nat_add_iff M).2 hrawError
      simpa [Nat.add_comm] using htail
    correctedFirstVariation_bound := by
      obtain ⟨K, hK, hKevent⟩ := hfirst
      refine ⟨K, hK, ?_⟩
      obtain ⟨J, hJ⟩ := eventually_atTop.mp hKevent
      refine eventually_atTop.mpr ⟨J, fun n hn ↦ ?_⟩
      have hJn := hJ (M + n) (by omega)
      simpa [Nat.add_assoc] using hJn
  }⟩⟩

/-- Reflected common-tail constructor for the lower exceptional face. -/
theorem exists_completionTail_lowerExceptionalTailCocycleRawChartData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (ell f₂ : ℕ → ℝ)
    (c0 sourceCoeff kappaBound fixedProductCoeff changeProductCoeff
      externalTaylorCoeff : ℝ)
    (hc0 : 0 < c0)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hkappaBound : 0 ≤ kappaBound)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hexternalTaylorCoeff : 0 ≤ externalTaylorCoeff)
    (hell : ∀ᶠ n in atTop, ell n ≠ 0)
    (hkappa : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound)
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|))
    (hexternal : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i)
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hTaylor : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2)
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N sigma sigmaReturn external n -
        sixNodeLowerExceptionalCanonicalTransverseScale
            (orderedCompletionSpectrum hlam completion hcard) (lam external) *
          sixNodeLowerExceptionalPhysicalTransverse
            hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    ∃ M : ℕ, Nonempty (SixNodeLowerExceptionalTailCocycleRawChartData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M) external) := by
  have hall : ∀ᶠ n in atTop,
      ell n ≠ 0 ∧
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound ∧
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|) ∧
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i ∧
      (|sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      (|sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 := by
    filter_upwards [hell, hkappa, hintrinsic, hexternal, hfixed, hchange,
      hTaylor] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  refine ⟨M, ⟨{
    ell := fun n ↦ ell (M + n)
    f₂ := fun n ↦ f₂ (M + n)
    c0 := c0
    sourceCoeff := sourceCoeff
    kappaBound := kappaBound
    fixedProductCoeff := fixedProductCoeff
    changeProductCoeff := changeProductCoeff
    externalTaylorCoeff := externalTaylorCoeff
    c0_pos := hc0
    sourceCoeff_nonnegative := hsourceCoeff
    kappaBound_nonnegative := hkappaBound
    fixedProductCoeff_nonnegative := hfixedProductCoeff
    changeProductCoeff_nonnegative := hchangeProductCoeff
    externalTaylorCoeff_nonnegative := hexternalTaylorCoeff
    ell_ne_zero := by
      intro n
      exact (hM (M + n) (Nat.le_add_right M n)).1
    kappa_bounded := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa] using hn
    signedSource := {
      intrinsic_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.1
        simpa [sixNodeLowerExceptionalPivotDissipation, Nat.add_assoc] using hn
      external_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.1
        simpa [sixNodeLowerExceptionalExternalSourceCoefficient,
          Nat.add_assoc] using hn }
    correction_fixed_product := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.1
      simpa [Nat.add_assoc] using hn
    correction_kappa_change := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa, Nat.add_assoc] using hn
    externalTaylor := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.2
      simpa [Nat.add_assoc] using hn
    rawError := fun n ↦ rawError (M + n)
    rawError_summable := by
      have htail := (summable_nat_add_iff M).2 hrawError
      simpa [Nat.add_comm] using htail
    correctedFirstVariation_bound := by
      obtain ⟨K, hK, hKevent⟩ := hfirst
      refine ⟨K, hK, ?_⟩
      obtain ⟨J, hJ⟩ := eventually_atTop.mp hKevent
      refine eventually_atTop.mpr ⟨J, fun n hn ↦ ?_⟩
      have hJn := hJ (M + n) (by omega)
      simpa [Nat.add_assoc] using hJn
  }⟩⟩

/-- The actual upper completion supplies both external fields consumed by
the common-tail raw constructor. The endpoint-safe conormal law gives the
signed coefficient, while compactness inside the open regular locus
gives one uniform physical-`q` Taylor constant for the root-gap identity. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalActualExternalFields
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
      lam k < orderedCompletionSpectrum hlam completion hcard 3) :
    ∃ c0 A : ℝ, 0 < c0 ∧ 0 ≤ A ∧
      (∀ᶠ n in atTop,
        c0 * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ≤
          ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
              hlam completion hcard N factorData n i *
            sixNodeCompletionExternalMass completion (N + n) i) ∧
      (∀ᶠ n in atTop,
        |sixNodeUpperExceptionalExternalTaylorRemainder
            hlam completion hcard N factorData n| ≤
          A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N sigma
  let U : Set (SixNodeExternalReturnPoint iota) :=
    {p | SixNodeExternalReturnedMovingPhysicalQRegular mu lam p}
  obtain ⟨_, hupperOuter⟩ :=
    factorData.actualOuterMovingResponses hblock hnonzero
  have hlaw := factorData.upperMovingClusterConormalLaw_of_outerFaceResponse
    hblock hnonzero hside hupperOuter
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N sigma hsigma
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingPhysicalQRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : K ⊆ U := by
    intro p hp
    exact sixNodeCompletionZeroExternalMovingCluster_physicalQRegular
      hlam hblock hnonzero completion hcard N sigma hp
  have hpos : ∀ p ∈ K,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperSourceJoint mu lam) p)
            (sixNodeExternalJointDirection k) := by
    intro p hp k hk
    have hfacts :=
      sixNodeCompletionZeroExternalMovingCluster_physicalQ_facts
        hlam hblock hnonzero completion hcard N sigma hp
    obtain ⟨q, hq, rfl⟩ := hp
    change SixNodeExternalReturnedMovingPhysicalQRegular mu lam (q, 0) ∧
        0 < sixNodeExternalReturnedMovingRootGapJoint mu lam (q, 0) ∧
        sixNodeExternalReturnedMovingUpperNormalJoint mu lam (q, 0) = 0 ∧
        sixNodeExternalReturnedMovingLowerNormalJoint mu lam (q, 0) = 0
      at hfacts
    have hrect := sixNodeCompletionReturnBaseClusterSet_subset_rectangle
      hlam hnonzero completion hcard N sigma hsigma hq
    rw [fderiv_sixNodeExternalReturnedMovingUpperSourceJoint_apply_of_normal_zero
      (lam := mu) lam (orderedCompletionSpectrum_strictMono
        hlam completion hcard).injective hfacts.1.1 hfacts.1.2
          hfacts.2.2.1]
    exact div_pos
      (by simpa only [mu] using
        ((hlaw (q, 0) ⟨q, hq, rfl⟩).2 k hk
          ((hside k hk).trans_le hrect.2.1))) hfacts.2.1
  obtain ⟨delta, hdelta, htube⟩ :=
    hKcompact.exists_cthickening_subset_open hU hKU
  obtain ⟨c0, hc0, hc0event⟩ :=
    factorData.exists_eventually_upperExceptionalExternalSource_sum_coercive_of_movingClusterSigns
      hlam hblock hnonzero completion hcard hneutral hU hKU
        (fun p hp ↦ hp) hpos
  obtain ⟨A, hA, hAevent⟩ :=
    factorData.exists_eventually_upperExceptionalExternalTaylorRemainder_le_outside_sq
      hlam hblock hnonzero completion hcard hdelta
        (fun p hp ↦ htube hp)
  exact ⟨c0, A, hc0, hA, hc0event, hAevent⟩

/-- Reflected actual external-field provider. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalActualExternalFields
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
      orderedCompletionSpectrum hlam completion hcard 2 < lam k) :
    ∃ c0 A : ℝ, 0 < c0 ∧ 0 ≤ A ∧
      (∀ᶠ n in atTop,
        c0 * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ≤
          ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
              hlam completion hcard N factorData n i *
            sixNodeCompletionExternalMass completion (N + n) i) ∧
      (∀ᶠ n in atTop,
        |sixNodeLowerExceptionalExternalTaylorRemainder
            hlam completion hcard N factorData n| ≤
          A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N rho
  let U : Set (SixNodeExternalReturnPoint iota) :=
    {p | SixNodeExternalReturnedMovingPhysicalQRegular mu lam p}
  obtain ⟨hlowerOuter, _⟩ :=
    factorData.actualOuterMovingResponses hblock hnonzero
  have hlaw := factorData.lowerMovingClusterConormalLaw_of_outerFaceResponse
    hblock hnonzero hside hlowerOuter
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N rho hrho
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingPhysicalQRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : K ⊆ U := by
    intro p hp
    exact sixNodeCompletionZeroExternalMovingCluster_physicalQRegular
      hlam hblock hnonzero completion hcard N rho hp
  have hpos : ∀ p ∈ K,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerSourceJoint mu lam) p)
            (sixNodeExternalJointDirection k) := by
    intro p hp k hk
    have hfacts :=
      sixNodeCompletionZeroExternalMovingCluster_physicalQ_facts
        hlam hblock hnonzero completion hcard N rho hp
    obtain ⟨q, hq, rfl⟩ := hp
    change SixNodeExternalReturnedMovingPhysicalQRegular mu lam (q, 0) ∧
        0 < sixNodeExternalReturnedMovingRootGapJoint mu lam (q, 0) ∧
        sixNodeExternalReturnedMovingUpperNormalJoint mu lam (q, 0) = 0 ∧
        sixNodeExternalReturnedMovingLowerNormalJoint mu lam (q, 0) = 0
      at hfacts
    have hrect := sixNodeCompletionReturnBaseClusterSet_subset_rectangle
      hlam hnonzero completion hcard N rho hrho hq
    rw [fderiv_sixNodeExternalReturnedMovingLowerSourceJoint_apply_of_normal_zero
      (lam := mu) lam (orderedCompletionSpectrum_strictMono
        hlam completion hcard).injective hfacts.1.1 hfacts.1.2
          hfacts.2.2.2]
    exact div_pos
      (by simpa only [mu] using
        ((hlaw (q, 0) ⟨q, hq, rfl⟩).2 k hk
          (hrect.2.2.trans_lt (hside k hk)))) hfacts.2.1
  obtain ⟨delta, hdelta, htube⟩ :=
    hKcompact.exists_cthickening_subset_open hU hKU
  obtain ⟨c0, hc0, hc0event⟩ :=
    factorData.exists_eventually_lowerExceptionalExternalSource_sum_coercive_of_movingClusterSigns
      hlam hblock hnonzero completion hcard hneutral hU hKU
        (fun p hp ↦ hp) hpos
  obtain ⟨A, hA, hAevent⟩ :=
    factorData.exists_eventually_lowerExceptionalExternalTaylorRemainder_le_outside_sq
      hlam hblock hnonzero completion hcard hdelta
        (fun p hp ↦ htube hp)
  exact ⟨c0, A, hc0, hA, hc0event, hAevent⟩

/-! ### Actual-data constructors after root-gap identity

The next two declarations derive the external signed-source field, the
external Taylor field, `ell ≠ 0`, and the `kappa` bound used by the common-tail
constructor. The coefficient is fixed by its defining formula;
boundedness of the actual analytic `f₂` coefficient remains a hypothesis. -/

theorem SixNodePseudoOrbitFactorSequenceData.exists_completionTail_upperExceptionalTailCocycleRawChartData_of_actualExternal_LinearCoefficient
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
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (f₂ : ℕ → ℝ)
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (cIntrinsic sourceCoeff fixedProductCoeff changeProductCoeff : ℝ)
    (hcIntrinsic : 0 < cIntrinsic)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hintrinsic : ∀ᶠ n in atTop,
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
                factorData.upperExceptionalPhysicalQ n|))
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (fun j ↦ sixNodeUpperExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (sigma j)) n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeUpperExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (sigma j)) (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeUpperExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (sigma j)) n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N rho rhoReturn external n -
        sixNodeUpperExceptionalCanonicalTransverseScale
            (orderedCompletionSpectrum hlam completion hcard) (lam external) *
          sixNodeUpperExceptionalPhysicalTransverse
            hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    ∃ M : ℕ, Nonempty (SixNodeUpperExceptionalTailCocycleRawChartData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M) external) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let ell : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalEnergySlope mu completion.energy (sigma n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨cExternal, A, hcExternal, hA, hexternal, hTaylor⟩ :=
    factorData.exists_eventually_upperExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  obtain ⟨kappaBound, hkappaBound, hkappa⟩ :=
    exists_eventually_upperExceptionalAdaptedQuotientKappaBound_of_bounded_f₂
      hord completion.energy_pos hsigma hf₂
  let c0 := min cIntrinsic cExternal
  have hc0 : 0 < c0 := lt_min hcIntrinsic hcExternal
  have hell : ∀ᶠ n in atTop, ell n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦
      (factorData.upperExceptionalEnergySlope_pos
        hord completion.energy_pos n).ne'
  have hintrinsic' : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeUpperExceptionalPivotDissipation mu rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation mu rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|) := by
    filter_upwards [hintrinsic] with n hn
    have hD : 0 ≤ sixNodeUpperExceptionalPivotDissipation mu rho n *
        factorData.upperExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have hc : c0 ≤ cIntrinsic := min_le_left _ _
    nlinarith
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
  exact exists_completionTail_upperExceptionalTailCocycleRawChartData
    hlam completion hcard factorData external ell f₂ c0 sourceCoeff
      kappaBound fixedProductCoeff changeProductCoeff A hc0 hsourceCoeff
      hkappaBound hfixedProductCoeff hchangeProductCoeff hA hell hkappa
      hintrinsic' hexternal' hfixed hchange hTaylor rawError hrawError hfirst

/-- Reflected actual-data constructor after the fields
have been discharged. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_completionTail_lowerExceptionalTailCocycleRawChartData_of_actualExternal_LinearCoefficient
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
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (f₂ : ℕ → ℝ)
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (cIntrinsic sourceCoeff fixedProductCoeff changeProductCoeff : ℝ)
    (hcIntrinsic : 0 < cIntrinsic)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hintrinsic : ∀ᶠ n in atTop,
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
                factorData.lowerExceptionalPhysicalQ n|))
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (fun j ↦ sixNodeLowerExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (rho j)) n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeLowerExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (rho j)) (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeLowerExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (rho j)) n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N sigma sigmaReturn external n -
        sixNodeLowerExceptionalCanonicalTransverseScale
            (orderedCompletionSpectrum hlam completion hcard) (lam external) *
          sixNodeLowerExceptionalPhysicalTransverse
            hlam completion hcard N factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    ∃ M : ℕ, Nonempty (SixNodeLowerExceptionalTailCocycleRawChartData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M) external) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let ell : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalEnergySlope mu completion.energy (rho n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨cExternal, A, hcExternal, hA, hexternal, hTaylor⟩ :=
    factorData.exists_eventually_lowerExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  obtain ⟨kappaBound, hkappaBound, hkappa⟩ :=
    exists_eventually_lowerExceptionalAdaptedQuotientKappaBound_of_bounded_f₂
      hord completion.energy_pos hrho hf₂
  let c0 := min cIntrinsic cExternal
  have hc0 : 0 < c0 := lt_min hcIntrinsic hcExternal
  have hell : ∀ᶠ n in atTop, ell n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦
      (factorData.lowerExceptionalEnergySlope_pos
        hord completion.energy_pos n).ne'
  have hintrinsic' : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeLowerExceptionalPivotDissipation mu sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation mu sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|) := by
    filter_upwards [hintrinsic] with n hn
    have hD : 0 ≤ sixNodeLowerExceptionalPivotDissipation mu sigma n *
        factorData.lowerExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have hc : c0 ≤ cIntrinsic := min_le_left _ _
    nlinarith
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
  exact exists_completionTail_lowerExceptionalTailCocycleRawChartData
    hlam completion hcard factorData external ell f₂ c0 sourceCoeff
      kappaBound fixedProductCoeff changeProductCoeff A hc0 hsourceCoeff
      hkappaBound hfixedProductCoeff hchangeProductCoeff hA hell hkappa
      hintrinsic' hexternal' hfixed hchange hTaylor rawError hrawError hfirst

/-- The raw upper chart package canonically supplies the local payload consumed by the cardinality-six closure. The zero coordinatewise
Taylor coefficient is enough because the finite-external remainder
has already been bounded by `externalTaylorCoeff * outsideMass ^ 2`. -/
theorem SixNodeUpperExceptionalTailCocycleRawChartData.toLocalData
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
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (data : SixNodeUpperExceptionalTailCocycleRawChartData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) :
    Nonempty (SixNodeUpperExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) := by
  let kappa := sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell
  let correctionCoeff :=
    data.kappaBound * data.fixedProductCoeff + data.changeProductCoeff
  let chartCoeff := data.sourceCoeff + correctionCoeff
  let eta := data.c0 / 2
  let small : ℕ → iota → ℝ := fun _ _ ↦ 0
  let remainder := sixNodeUpperExceptionalExternalTaylorRemainder
    hlam completion hcard N factorData
  let remainderCoeff :=
    sixNodeExceptionalRootGapFiniteRemainderCoefficient
      completion N data.externalTaylorCoeff small
  let epsilon := sixNodeUpperExceptionalTailCocycleSmallCoefficient
    hlam completion hcard N factorData chartCoeff remainderCoeff
  let descentCoeff := chartCoeff + chartCoeff ^ 2 *
    (orderedCompletionSpectrum hlam completion hcard 2 -
      orderedCompletionSpectrum hlam completion hcard 1) ^ 2 / (4 * eta)
  let coercivity := data.c0 - eta
  have hcorrectionCoeff : 0 ≤ correctionCoeff := by
    dsimp only [correctionCoeff]
    exact add_nonneg
      (mul_nonneg data.kappaBound_nonnegative
        data.fixedProductCoeff_nonnegative)
      data.changeProductCoeff_nonnegative
  have hchartCoeff : 0 ≤ chartCoeff := by
    dsimp only [chartCoeff]
    exact add_nonneg data.sourceCoeff_nonnegative hcorrectionCoeff
  have heta : 0 < eta := by
    dsimp only [eta]
    linarith [data.c0_pos]
  have hcoercivity : 0 ≤ coercivity := by
    dsimp only [coercivity, eta]
    linarith [data.c0_pos]
  have hdescentCoeff : 0 ≤ descentCoeff := by
    dsimp only [descentCoeff]
    positivity
  have hcorrection : ∀ n,
      sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
        correctionCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [kappa, correctionCoeff] using
      factorData.upperExceptionalAdaptedQuotientCorrectionEnvelope_of_componentBounds
        hlam completion hcard data.ell
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.kappaBound data.fixedProductCoeff data.changeProductCoeff
          data.kappaBound_nonnegative data.fixedProductCoeff_nonnegative
          data.changeProductCoeff_nonnegative data.kappa_bounded
          data.correction_fixed_product data.correction_kappa_change
  have hliteral : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n +
        |remainder n| := by
    simpa only [kappa, chartCoeff, remainder] using
      factorData.upperExceptionalLiteralProductEnvelope_of_signedSourceData_and_correction
        hlam completion hcard data.ell data.f₂
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.c0 data.sourceCoeff correctionCoeff
          data.sourceCoeff_nonnegative data.signedSource hcorrection
  have hsmall : ∀ i,
      Tendsto (fun n ↦ small n i) atTop (nhds 0) := by
    intro i
    simp only [small, tendsto_const_nhds_iff]
  have hraw : ∀ n, |remainder n| ≤
      data.externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
        ∑ i, |small n i| *
          sixNodeCompletionExternalMass completion (N + n) i := by
    intro n
    simpa only [remainder, small, abs_zero, zero_mul, Finset.sum_const_zero,
      add_zero] using data.externalTaylor n
  have hproductEnvelope : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeUpperExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) rho n *
                  factorData.upperExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.upperExceptionalPhysicalQ n ^ 2 +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n| +
            (|factorData.upperExceptionalPhysicalA n| +
                |factorData.upperExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeUpperExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n| := by
    intro n
    simpa only [sixNodeUpperExceptionalFactoredProductEnvelope] using hliteral n
  obtain ⟨hepsilon, hdescent⟩ :=
    factorData.upperExceptionalBoundaryDissipationAdaptedDescent_of_literalProductEnvelope_and_finiteExternalTaylor
      hlam hblock hnonzero completion hcard hsigma data.ell data.f₂
        small remainder data.c0 chartCoeff data.externalTaylorCoeff eta
        data.ell_ne_zero hchartCoeff data.externalTaylorCoeff_nonnegative
        heta hsmall hraw hproductEnvelope
  refine ⟨{
    kappa := kappa
    epsilon := epsilon
    rawError := data.rawError
    C := descentCoeff
    c := coercivity
    kappa_bounded := ⟨data.kappaBound, Filter.Eventually.of_forall ?_⟩
    epsilon_tendsto_zero := ?_
    C_nonnegative := hdescentCoeff
    c_nonnegative := hcoercivity
    adapted_descent := ?_
    rawError_summable := data.rawError_summable
    correctedFirstVariation_bound := data.correctedFirstVariation_bound }⟩
  · intro n
    simpa only [kappa] using data.kappa_bounded n
  · simpa only [epsilon, remainderCoeff, small] using hepsilon
  · simpa only [kappa, epsilon, remainderCoeff, small, descentCoeff,
      chartCoeff, correctionCoeff, eta, coercivity] using hdescent

/-- Order-reflected raw-to-local construction. -/
theorem SixNodeLowerExceptionalTailCocycleRawChartData.toLocalData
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
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (data : SixNodeLowerExceptionalTailCocycleRawChartData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) :
    Nonempty (SixNodeLowerExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) := by
  let kappa := sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell
  let correctionCoeff :=
    data.kappaBound * data.fixedProductCoeff + data.changeProductCoeff
  let chartCoeff := data.sourceCoeff + correctionCoeff
  let eta := data.c0 / 2
  let small : ℕ → iota → ℝ := fun _ _ ↦ 0
  let remainder := sixNodeLowerExceptionalExternalTaylorRemainder
    hlam completion hcard N factorData
  let remainderCoeff :=
    sixNodeExceptionalRootGapFiniteRemainderCoefficient
      completion N data.externalTaylorCoeff small
  let epsilon := sixNodeLowerExceptionalTailCocycleSmallCoefficient
    hlam completion hcard N factorData chartCoeff remainderCoeff
  let descentCoeff := chartCoeff + chartCoeff ^ 2 *
    (orderedCompletionSpectrum hlam completion hcard 4 -
      orderedCompletionSpectrum hlam completion hcard 3) ^ 2 / (4 * eta)
  let coercivity := data.c0 - eta
  have hcorrectionCoeff : 0 ≤ correctionCoeff := by
    dsimp only [correctionCoeff]
    exact add_nonneg
      (mul_nonneg data.kappaBound_nonnegative
        data.fixedProductCoeff_nonnegative)
      data.changeProductCoeff_nonnegative
  have hchartCoeff : 0 ≤ chartCoeff := by
    dsimp only [chartCoeff]
    exact add_nonneg data.sourceCoeff_nonnegative hcorrectionCoeff
  have heta : 0 < eta := by
    dsimp only [eta]
    linarith [data.c0_pos]
  have hcoercivity : 0 ≤ coercivity := by
    dsimp only [coercivity, eta]
    linarith [data.c0_pos]
  have hdescentCoeff : 0 ≤ descentCoeff := by
    dsimp only [descentCoeff]
    positivity
  have hcorrection : ∀ n,
      sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
        correctionCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [kappa, correctionCoeff] using
      factorData.lowerExceptionalAdaptedQuotientCorrectionEnvelope_of_componentBounds
        hlam completion hcard data.ell
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.kappaBound data.fixedProductCoeff data.changeProductCoeff
          data.kappaBound_nonnegative data.fixedProductCoeff_nonnegative
          data.changeProductCoeff_nonnegative data.kappa_bounded
          data.correction_fixed_product data.correction_kappa_change
  have hliteral : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n +
        |remainder n| := by
    simpa only [kappa, chartCoeff, remainder] using
      factorData.lowerExceptionalLiteralProductEnvelope_of_signedSourceData_and_correction
        hlam completion hcard data.ell data.f₂
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.c0 data.sourceCoeff correctionCoeff
          data.sourceCoeff_nonnegative data.signedSource hcorrection
  have hsmall : ∀ i,
      Tendsto (fun n ↦ small n i) atTop (nhds 0) := by
    intro i
    simp only [small, tendsto_const_nhds_iff]
  have hraw : ∀ n, |remainder n| ≤
      data.externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
        ∑ i, |small n i| *
          sixNodeCompletionExternalMass completion (N + n) i := by
    intro n
    simpa only [remainder, small, abs_zero, zero_mul, Finset.sum_const_zero,
      add_zero] using data.externalTaylor n
  have hproductEnvelope : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeLowerExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) sigma n *
                  factorData.lowerExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.lowerExceptionalPhysicalQ n ^ 2 +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n| +
            (|factorData.lowerExceptionalPhysicalA n| +
                |factorData.lowerExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeLowerExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n| := by
    intro n
    simpa only [sixNodeLowerExceptionalFactoredProductEnvelope] using hliteral n
  obtain ⟨hepsilon, hdescent⟩ :=
    factorData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_literalProductEnvelope_and_finiteExternalTaylor
      hlam hblock hnonzero completion hcard hrho data.ell data.f₂
        small remainder data.c0 chartCoeff data.externalTaylorCoeff eta
        data.ell_ne_zero hchartCoeff data.externalTaylorCoeff_nonnegative
        heta hsmall hraw hproductEnvelope
  refine ⟨{
    kappa := kappa
    epsilon := epsilon
    rawError := data.rawError
    C := descentCoeff
    c := coercivity
    kappa_bounded := ⟨data.kappaBound, Filter.Eventually.of_forall ?_⟩
    epsilon_tendsto_zero := ?_
    C_nonnegative := hdescentCoeff
    c_nonnegative := hcoercivity
    adapted_descent := ?_
    rawError_summable := data.rawError_summable
    correctedFirstVariation_bound := data.correctedFirstVariation_bound }⟩
  · intro n
    simpa only [kappa] using data.kappa_bounded n
  · simpa only [epsilon, remainderCoeff, small] using hepsilon
  · simpa only [kappa, epsilon, remainderCoeff, small, descentCoeff,
      chartCoeff, correctionCoeff, eta, coercivity] using hdescent

/-! ## Exact boundary inequalities -/

/-- Three-way radial allocation: one half of the allowance controls the
adapted descent plus its physical-coordinate comparison, and one half
controls a final `o(X)` canonical first-variation error. -/
private theorem eventually_corrected_ge_neg_defect_div_of_adapted
    {adapted transverse corrected dissipation error defect : ℕ → ℝ}
    {H : ℝ} (hH : 0 < H)
    (hadaptedZero : Tendsto adapted atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n, adapted (n + 1) - adapted n ≤
      -dissipation n + error n)
    (hdefect : ∀ᶠ n in atTop, 0 ≤ defect n)
    (herrorTail : absoluteTail error =o[atTop] defect)
    (htransverse : (fun n ↦ transverse n - adapted n) =o[atTop] defect)
    (hcorrected : (fun n ↦ corrected n - transverse n) =o[atTop] defect) :
    ∀ᶠ n in atTop, -(defect n / H) ≤ corrected n := by
  have hphysical : ∀ᶠ n in atTop,
      -(defect n / (2 * H)) ≤ transverse n :=
    eventually_neg_defect_div_le_of_adapted_descent_and_approximation
      (H := 2 * H) (by positivity) hadaptedZero hdissipation herror hstep
        hdefect herrorTail htransverse
  have hcorrectedBound := hcorrected.bound
    (one_div_pos.mpr (by positivity : 0 < 2 * H))
  filter_upwards [hdefect, hphysical, hcorrectedBound] with n hX htrans hcorr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hX] at hcorr
  have hcorr' : |corrected n - transverse n| ≤
      defect n / (2 * H) := by
    calc
      |corrected n - transverse n| ≤ 1 / (2 * H) * defect n := hcorr
      _ = defect n / (2 * H) := by
        field_simp [hH.ne']
  have hlower : -(defect n / (2 * H)) ≤
      corrected n - transverse n := by
    exact (neg_le_neg hcorr').trans (neg_abs_le _)
  have hsplit : defect n / H =
      defect n / (2 * H) + defect n / (2 * H) := by
    field_simp [hH.ne']
    ring
  rw [hsplit]
  linarith

/-- Upper boundary inequality from the adapted
return and the final canonical first-variation `o(X)` comparison. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalBoundaryDissipationInequality_of_tailCocycle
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
    (external : iota) (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hq : Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeUpperExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hfirstVariation : (fun n ↦
      sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N rho external n -
        sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    SixNodeUpperExceptionalBoundaryDissipationInequality
      hlam completion hcard N rho external := by
  obtain ⟨herror, herrorTail⟩ :=
    factorData.upperExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hsigma hC hepsilon
  have hdefect : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionEnergyDefect completion (N + n) := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  exact eventually_corrected_ge_neg_defect_div_of_adapted
    completion.energy_pos
    (factorData.upperExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hsigma hq hkappa)
    (factorData.upperExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    herror hstep hdefect herrorTail htransverse hfirstVariation

/-- Reflected lower boundary inequality. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalBoundaryDissipationInequality_of_tailCocycle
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
    (external : iota) (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hq : Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (htransverse : (fun n ↦
      sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeLowerExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)))
    (hfirstVariation : (fun n ↦
      sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N sigma external n -
        sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    SixNodeLowerExceptionalBoundaryDissipationInequality
      hlam completion hcard N sigma external := by
  obtain ⟨herror, herrorTail⟩ :=
    factorData.lowerExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hrho hC hepsilon
  have hdefect : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionEnergyDefect completion (N + n) := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  exact eventually_corrected_ge_neg_defect_div_of_adapted
    completion.energy_pos
    (factorData.lowerExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hrho hq hkappa)
    (factorData.lowerExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    herror hstep hdefect herrorTail htransverse hfirstVariation

/-! ## Cardinality-six closure from the local data -/

/-- The ordinary returned-normal/colon chain and the two concrete local
payloads close the full cardinality-six completion case. All four
pseudo-orbit summability budgets are passed to the local payload providers,
while six-node normal form are discharged internally by this module. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_tailCocycleLocalData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (huniform :
      (threeStepCompletionNeutralIndices completion).Nonempty →
        ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
          ∀ factorData : SixNodePseudoOrbitFactorSequenceData
            (orderedCompletionSpectrum hlam completion hcard)
            (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
            rho sigma rhoReturn sigmaReturn,
            ∃ M : ℕ, Nonempty
              (UniformCurrentReturnRootNormalForm
                (by
                  have hmono := orderedCompletionSpectrum_strictMono
                    hlam completion hcard
                  exact ⟨hmono (by decide), hmono (by decide),
                    hmono (by decide), hmono (by decide), hmono (by decide)⟩)
                (factorData.shift M)))
    (hlowerCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n →
            0 ≤ factorData.lowerReturnedNormal n)
    (hupperCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n →
            0 ≤ factorData.upperReturnedNormal n)
    (hneutralFree :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        ∃ u v : iota → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    (hupperTailCocycle :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 0)
                (orderedCompletionSpectrum hlam completion hcard 1) →
              Tendsto sigma atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
                Nonempty (SixNodeUpperExceptionalTailCocycleLocalData
                  hlam completion hcard N rho sigma rhoReturn sigmaReturn
                    factorData external))
    (hlowerTailCocycle :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 4)
                (orderedCompletionSpectrum hlam completion hcard 5) →
              Tendsto rho atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
                Nonempty (SixNodeLowerExceptionalTailCocycleLocalData
                  hlam completion hcard N rho sigma rhoReturn sigmaReturn
                    factorData external)) :
    ∃ u v : iota → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  apply
    threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_neutralTailWitnessConstructors
      hlam hblock hnonzero completion hcard huniform hlowerCoreForward
        hupperCoreForward hneutralFree
  · intro N rho sigma rhoReturn sigmaReturn factorData
      hrootRho hrootSigma hnormalRho hnormalSigma external
      hneutral hexternal hsigma
    obtain ⟨localData⟩ := hupperTailCocycle N rho sigma rhoReturn sigmaReturn
      factorData hrootRho hrootSigma hnormalRho hnormalSigma external
        hneutral hexternal hsigma
    exact ⟨sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleLocalData
      hlam hblock hnonzero completion hcard factorData external
        hneutral hexternal hsigma hrootRho localData⟩
  · intro N rho sigma rhoReturn sigmaReturn factorData
      hrootRho hrootSigma hnormalRho hnormalSigma external
      hneutral hexternal hrho
    obtain ⟨localData⟩ := hlowerTailCocycle N rho sigma rhoReturn sigmaReturn
      factorData hrootRho hrootSigma hnormalRho hnormalSigma external
        hneutral hexternal hrho
    exact ⟨sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleLocalData
      hlam hblock hnonzero completion hcard factorData external
        hneutral hexternal hrho hrootSigma localData⟩

/-- Final cardinality-six wrapper at the raw-chart interface. All
tail energy, finite-external Taylor, adapted cancellation, Young absorption,
and cocycle construction are internal; the exceptional providers expose
only the two signed fields, the two chart-product bounds, and
the exact-return first-variation error recorded in `RawChartData`. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_tailCocycleRawChartData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (huniform :
      (threeStepCompletionNeutralIndices completion).Nonempty →
        ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
          ∀ factorData : SixNodePseudoOrbitFactorSequenceData
            (orderedCompletionSpectrum hlam completion hcard)
            (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
            rho sigma rhoReturn sigmaReturn,
            ∃ M : ℕ, Nonempty
              (UniformCurrentReturnRootNormalForm
                (by
                  have hmono := orderedCompletionSpectrum_strictMono
                    hlam completion hcard
                  exact ⟨hmono (by decide), hmono (by decide),
                    hmono (by decide), hmono (by decide), hmono (by decide)⟩)
                (factorData.shift M)))
    (hlowerCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n →
            0 ≤ factorData.lowerReturnedNormal n)
    (hupperCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n →
            0 ≤ factorData.upperReturnedNormal n)
    (hneutralFree :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        ∃ u v : iota → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    (hupperRaw :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 0)
                (orderedCompletionSpectrum hlam completion hcard 1) →
              Tendsto sigma atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
                Nonempty (SixNodeUpperExceptionalTailCocycleRawChartData
                  hlam completion hcard N rho sigma rhoReturn sigmaReturn
                    factorData external))
    (hlowerRaw :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 4)
                (orderedCompletionSpectrum hlam completion hcard 5) →
              Tendsto rho atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
                Nonempty (SixNodeLowerExceptionalTailCocycleRawChartData
                  hlam completion hcard N rho sigma rhoReturn sigmaReturn
                    factorData external)) :
    ∃ u v : iota → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  apply
    threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_tailCocycleLocalData
      hlam hblock hnonzero completion hcard huniform hlowerCoreForward
        hupperCoreForward hneutralFree
  · intro N rho sigma rhoReturn sigmaReturn factorData
      hrootRho hrootSigma hnormalRho hnormalSigma external
      _hneutral _hexternal hsigma
    obtain ⟨raw⟩ := hupperRaw N rho sigma rhoReturn sigmaReturn
      factorData hrootRho hrootSigma hnormalRho hnormalSigma external
        _hneutral _hexternal hsigma
    exact raw.toLocalData hlam hblock hnonzero completion hcard
      factorData external hsigma
  · intro N rho sigma rhoReturn sigmaReturn factorData
      hrootRho hrootSigma hnormalRho hnormalSigma external
      _hneutral _hexternal hrho
    obtain ⟨raw⟩ := hlowerRaw N rho sigma rhoReturn sigmaReturn
      factorData hrootRho hrootSigma hnormalRho hnormalSigma external
        _hneutral _hexternal hrho
    exact raw.toLocalData hlam hblock hnonzero completion hcard
      factorData external hrho

/-! ## Root-budget adapter for `RestartThreeCompletionClosure` -/

/-- In the two-outer-neutral branch the paired cluster theorem forces the
two labelled roots themselves to the inner endpoints. The existing paired
theorem is orbit; this root form is what the budget-level
global closure needs for an arbitrary supplied factor sequence. -/
theorem SixNodePseudoOrbitFactorSequenceData.roots_tendsto_of_completion_two_outer_neutral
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
    {externalLeft externalRight : iota}
    (hneutralLeft : ThreeStepCompletionNeutralIndex completion externalLeft)
    (hneutralRight : ThreeStepCompletionNeutralIndex completion externalRight)
    (hleft : lam externalLeft ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hright : lam externalRight ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5)) :
    Tendsto rho atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 2)) ∧
      Tendsto sigma atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 3)) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have h23 : mu 2 < mu 3 := hmono (by decide)
  have hrhoCluster : ∀ {rhoStar : ℝ},
      MapClusterPt rhoStar atTop rho → rhoStar = mu 2 := by
    intro rhoStar hrhoStar
    obtain ⟨phi, hphi, hrhoPhi⟩ := hrhoStar.tendsto_subseq
    have hsigmaFreq : ∃ᶠ n in atTop,
        (sigma ∘ phi) n ∈ Icc (mu 3) (mu 4) :=
      (Filter.Eventually.of_forall fun n ↦
        ⟨(factorData.root0 (phi n)).2.2.1.le,
          (factorData.root0 (phi n)).2.2.2.le⟩).frequently
    obtain ⟨sigmaStar, hsigmaStar, hsigmaCluster⟩ :=
      isCompact_Icc.exists_mapClusterPt_of_frequently hsigmaFreq
    obtain ⟨psi, hpsi, hsigmaPsi⟩ := hsigmaCluster.tendsto_subseq
    let theta : ℕ → ℕ := phi ∘ psi
    have htheta : StrictMono theta := hphi.comp hpsi
    have hrhoTheta : Tendsto (rho ∘ theta) atTop (nhds rhoStar) := by
      simpa [theta, Function.comp_def, Function.comp_assoc] using
        hrhoPhi.comp hpsi.tendsto_atTop
    have hsigmaTheta : Tendsto (sigma ∘ theta) atTop
        (nhds sigmaStar) := by
      simpa [theta, Function.comp_def, Function.comp_assoc] using hsigmaPsi
    obtain ⟨wStar, hwStar, hrecover⟩ :=
      completion.exists_shifted_sixNode_weightCluster_recovery_of_root_subsequence
        hlam hblock hnonzero hcard factorData htheta hrhoTheta hsigmaTheta
    have hinner := completion.sixNode_two_outer_neutral_cluster_inner_faces
      hlam hblock hnonzero hcard hneutralLeft hneutralRight hleft hright hwStar
    have hrec := hrecover (2 : Fin 6)
    rw [hinner.1, zero_mul] at hrec
    have hcoefficient : completion.energy *
        sixNodeNodalWeight mu (2 : Fin 6) ≠ 0 :=
      mul_ne_zero completion.energy_pos.ne'
        (sixNode_nodalWeight_ne_zero hmono.injective 2)
    have hproduct : (mu 2 - rhoStar) * (mu 2 - sigmaStar) = 0 :=
      (mul_eq_zero.mp hrec.symm).resolve_left hcoefficient
    rcases mul_eq_zero.mp hproduct with hrho | hsigma
    · exact (sub_eq_zero.mp hrho).symm
    · have hlt : mu 2 < sigmaStar := h23.trans_le hsigmaStar.1
      exact False.elim (hlt.ne (sub_eq_zero.mp hsigma))
  have hsigmaCluster : ∀ {sigmaStar : ℝ},
      MapClusterPt sigmaStar atTop sigma → sigmaStar = mu 3 := by
    intro sigmaStar hsigmaStar
    obtain ⟨phi, hphi, hsigmaPhi⟩ := hsigmaStar.tendsto_subseq
    have hrhoFreq : ∃ᶠ n in atTop,
        (rho ∘ phi) n ∈ Icc (mu 1) (mu 2) :=
      (Filter.Eventually.of_forall fun n ↦
        ⟨(factorData.root0 (phi n)).2.1.1.le,
          (factorData.root0 (phi n)).2.1.2.le⟩).frequently
    obtain ⟨rhoStar, hrhoStar, hrhoClusterPoint⟩ :=
      isCompact_Icc.exists_mapClusterPt_of_frequently hrhoFreq
    obtain ⟨psi, hpsi, hrhoPsi⟩ := hrhoClusterPoint.tendsto_subseq
    let theta : ℕ → ℕ := phi ∘ psi
    have htheta : StrictMono theta := hphi.comp hpsi
    have hrhoTheta : Tendsto (rho ∘ theta) atTop (nhds rhoStar) := by
      simpa [theta, Function.comp_def, Function.comp_assoc] using hrhoPsi
    have hsigmaTheta : Tendsto (sigma ∘ theta) atTop
        (nhds sigmaStar) := by
      simpa [theta, Function.comp_def, Function.comp_assoc] using
        hsigmaPhi.comp hpsi.tendsto_atTop
    obtain ⟨wStar, hwStar, hrecover⟩ :=
      completion.exists_shifted_sixNode_weightCluster_recovery_of_root_subsequence
        hlam hblock hnonzero hcard factorData htheta hrhoTheta hsigmaTheta
    have hinner := completion.sixNode_two_outer_neutral_cluster_inner_faces
      hlam hblock hnonzero hcard hneutralLeft hneutralRight hleft hright hwStar
    have hrec := hrecover (3 : Fin 6)
    rw [hinner.2, zero_mul] at hrec
    have hcoefficient : completion.energy *
        sixNodeNodalWeight mu (3 : Fin 6) ≠ 0 :=
      mul_ne_zero completion.energy_pos.ne'
        (sixNode_nodalWeight_ne_zero hmono.injective 3)
    have hproduct : (mu 3 - rhoStar) * (mu 3 - sigmaStar) = 0 :=
      (mul_eq_zero.mp hrec.symm).resolve_left hcoefficient
    rcases mul_eq_zero.mp hproduct with hrho | hsigma
    · have hlt : rhoStar < mu 3 := hrhoStar.2.trans_lt h23
      exact False.elim (hlt.ne' (sub_eq_zero.mp hrho))
    · exact (sub_eq_zero.mp hsigma).symm
  constructor
  · obtain ⟨rhoStar, _hrhoMem, hrho⟩ :=
      tendsto_of_compact_range_of_subsingleton_mapClusterPts
        (K := Icc (mu 1) (mu 2)) isCompact_Icc
        (fun n ↦ ⟨(factorData.root0 n).2.1.1.le,
          (factorData.root0 n).2.1.2.le⟩)
        (fun hx hz ↦ (hrhoCluster hx).trans (hrhoCluster hz).symm)
    have hrhoStar : rhoStar = mu 2 := hrhoCluster hrho.mapClusterPt
    simpa only [mu, hrhoStar] using hrho
  · obtain ⟨sigmaStar, _hsigmaMem, hsigma⟩ :=
      tendsto_of_compact_range_of_subsingleton_mapClusterPts
        (K := Icc (mu 3) (mu 4)) isCompact_Icc
        (fun n ↦ ⟨(factorData.root0 n).2.2.1.le,
          (factorData.root0 n).2.2.2.le⟩)
        (fun hx hz ↦ (hsigmaCluster hx).trans (hsigmaCluster hz).symm)
    have hsigmaStar : sigmaStar = mu 3 :=
      hsigmaCluster hsigma.mapClusterPt
    simpa only [mu, hsigmaStar] using hsigma

/-- Root version of the finite neutral-lobe case split. It mirrors
the existing orbit theorem but retains the two labelled limits, so
it can feed `SixNodeCompletionRootConvergenceFromBudgets` directly. -/
theorem SixNodePseudoOrbitFactorSequenceData.roots_tendsto_of_shifted_completion_neutralCaseSplit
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
    (huniform : ∃ M : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm
        (by
          have hmono := orderedCompletionSpectrum_strictMono
            hlam completion hcard
          exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
            hmono (by decide), hmono (by decide)⟩)
        (factorData.shift M)))
    (hlowerCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    (hupperCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
        factorData.upperIncomingNormal n ^ 2))
    (hupperExceptionalWitness :
      ∀ external,
        ThreeStepCompletionNeutralIndex completion external →
          lam external ∈ Ioo
              (orderedCompletionSpectrum hlam completion hcard 0)
              (orderedCompletionSpectrum hlam completion hcard 1) →
            (∀ k ∈ threeStepCompletionNeutralIndices completion,
              lam k < orderedCompletionSpectrum hlam completion hcard 3) →
            Tendsto sigma atTop
                (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
              Nonempty (SixNodeUpperExceptionalSummableCocycleWitness
                hlam completion hcard N rho external))
    (hlowerExceptionalWitness :
      ∀ external,
        ThreeStepCompletionNeutralIndex completion external →
          lam external ∈ Ioo
              (orderedCompletionSpectrum hlam completion hcard 4)
              (orderedCompletionSpectrum hlam completion hcard 5) →
            (∀ k ∈ threeStepCompletionNeutralIndices completion,
              orderedCompletionSpectrum hlam completion hcard 2 < lam k) →
            Tendsto rho atTop
                (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
              Nonempty (SixNodeLowerExceptionalSummableCocycleWitness
                hlam completion hcard N sigma external))
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty) :
    ∃ rhoStar sigmaStar : ℝ,
      Tendsto rho atTop (nhds rhoStar) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  let T := threeStepCompletionNeutralIndices completion
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have h12 : mu 1 < mu 2 := hmono (by decide)
  have h23 : mu 2 < mu 3 := hmono (by decide)
  have h34 : mu 3 < mu 4 := hmono (by decide)
  obtain ⟨hlowerOuterResponse, hupperOuterResponse⟩ :=
    factorData.actualOuterMovingResponses hblock hnonzero
  by_cases hL : ∃ k, k ∈ T ∧ lam k ∈ Ioo (mu 0) (mu 1)
  · obtain ⟨externalLeft, hleftNeutralMem, hleft⟩ := hL
    have hneutralLeft :
        ThreeStepCompletionNeutralIndex completion externalLeft :=
      mem_threeStepCompletionNeutralIndices_iff completion externalLeft |>.1
        (by simpa only [T] using hleftNeutralMem)
    by_cases hR : ∃ k, k ∈ T ∧ lam k ∈ Ioo (mu 4) (mu 5)
    · obtain ⟨externalRight, hrightNeutralMem, hright⟩ := hR
      have hneutralRight :
          ThreeStepCompletionNeutralIndex completion externalRight :=
        mem_threeStepCompletionNeutralIndices_iff completion externalRight |>.1
          (by simpa only [T] using hrightNeutralMem)
      obtain ⟨hrho, hsigma⟩ :=
        factorData.roots_tendsto_of_completion_two_outer_neutral
          hlam hblock hnonzero completion hcard hneutralLeft hneutralRight
            (by simpa only [mu] using hleft)
            (by simpa only [mu] using hright)
      exact ⟨mu 2, mu 3, hrho, hsigma⟩
    · have hupperSide : ∀ k ∈ threeStepCompletionNeutralIndices completion,
          lam k < orderedCompletionSpectrum hlam completion hcard 3 := by
        intro k hk
        have hneutralK :=
          mem_threeStepCompletionNeutralIndices_iff completion k |>.1 hk
        have hlobes := completion.ordered_sixNode_neutral_mem_negativeLobes
          hlam hcard hneutralK
        rcases hlobes with hkL | hkM | hkR
        · exact hkL.2.trans (h12.trans h23)
        · exact hkM.2
        · exfalso
          apply hR
          exact ⟨k, by simpa only [T] using hk,
            by simpa only [mu] using hkR⟩
      have hupperLaw :=
        factorData.upperMovingClusterConormalLaw_of_outerFaceResponse
          hblock hnonzero hupperSide hupperOuterResponse
      have honeSigma :=
        factorData.eventually_oneSided_upperIncoming_of_completion_movingConormalLaw
          hblock hnonzero hneutral hupperSide hupperLaw hupperCoreForward
      obtain ⟨_hsigmaVariation, sigmaStar, hsigmaMem, hsigma⟩ :=
        factorData.upperRoot_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
          hord huniform honeSigma hweightedRho hrootSigma
      by_cases hface : sigmaStar = mu 4
      · have hsigmaFace : Tendsto sigma atTop
            (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
          simpa only [mu, hface] using hsigma
        obtain ⟨witness⟩ := hupperExceptionalWitness externalLeft
          hneutralLeft (by simpa only [mu] using hleft) hupperSide hsigmaFace
        have hrho :=
          factorData.lowerRoot_tendsto_upperEndpoint_of_upperExceptionalSummableCocycle
            hblock hnonzero hneutralLeft hsigmaFace witness
        exact ⟨mu 2, sigmaStar, by simpa only [mu] using hrho, hsigma⟩
      · have hsigmaLt : sigmaStar < mu 4 :=
          lt_of_le_of_ne hsigmaMem.2 hface
        have hrho := completion.shifted_lowerRoot_tendsto_upperEndpoint_of_leftNeutral
          hlam hblock hnonzero hcard factorData hneutralLeft
            (by simpa only [mu] using hleft) hsigma
            (by simpa only [mu] using hsigmaLt)
        exact ⟨mu 2, sigmaStar, by simpa only [mu] using hrho, hsigma⟩
  · by_cases hR : ∃ k, k ∈ T ∧ lam k ∈ Ioo (mu 4) (mu 5)
    · obtain ⟨externalRight, hrightNeutralMem, hright⟩ := hR
      have hneutralRight :
          ThreeStepCompletionNeutralIndex completion externalRight :=
        mem_threeStepCompletionNeutralIndices_iff completion externalRight |>.1
          (by simpa only [T] using hrightNeutralMem)
      have hlowerSide : ∀ k ∈ threeStepCompletionNeutralIndices completion,
          orderedCompletionSpectrum hlam completion hcard 2 < lam k := by
        intro k hk
        have hneutralK :=
          mem_threeStepCompletionNeutralIndices_iff completion k |>.1 hk
        have hlobes := completion.ordered_sixNode_neutral_mem_negativeLobes
          hlam hcard hneutralK
        rcases hlobes with hkL | hkM | hkR
        · exfalso
          apply hL
          exact ⟨k, by simpa only [T] using hk,
            by simpa only [mu] using hkL⟩
        · exact hkM.1
        · exact h23.trans (h34.trans hkR.1)
      have hlowerLaw :=
        factorData.lowerMovingClusterConormalLaw_of_outerFaceResponse
          hblock hnonzero hlowerSide hlowerOuterResponse
      have honeRho :=
        factorData.eventually_oneSided_lowerIncoming_of_completion_movingConormalLaw
          hblock hnonzero hneutral hlowerSide hlowerLaw hlowerCoreForward
      obtain ⟨_hrhoVariation, rhoStar, hrhoMem, hrho⟩ :=
        factorData.lowerRoot_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
          hord huniform honeRho hweightedSigma hrootRho
      by_cases hface : rhoStar = mu 1
      · have hrhoFace : Tendsto rho atTop
            (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
          simpa only [mu, hface] using hrho
        obtain ⟨witness⟩ := hlowerExceptionalWitness externalRight
          hneutralRight (by simpa only [mu] using hright) hlowerSide hrhoFace
        have hsigma :=
          factorData.upperRoot_tendsto_lowerEndpoint_of_lowerExceptionalSummableCocycle
            hblock hnonzero hneutralRight hrhoFace witness
        exact ⟨rhoStar, mu 3, hrho, by simpa only [mu] using hsigma⟩
      · have hrhoGt : mu 1 < rhoStar :=
          lt_of_le_of_ne hrhoMem.1 (Ne.symm hface)
        have hsigma := completion.shifted_upperRoot_tendsto_lowerEndpoint_of_rightNeutral
          hlam hblock hnonzero hcard factorData hneutralRight
            (by simpa only [mu] using hright) hrho
            (by simpa only [mu] using hrhoGt)
        exact ⟨rhoStar, mu 3, hrho, by simpa only [mu] using hsigma⟩
    · have hmiddle : ∀ k ∈ threeStepCompletionNeutralIndices completion,
          lam k ∈ Ioo
            (orderedCompletionSpectrum hlam completion hcard 2)
            (orderedCompletionSpectrum hlam completion hcard 3) := by
        intro k hk
        have hneutralK :=
          mem_threeStepCompletionNeutralIndices_iff completion k |>.1 hk
        have hlobes := completion.ordered_sixNode_neutral_mem_negativeLobes
          hlam hcard hneutralK
        rcases hlobes with hkL | hkM | hkR
        · exfalso
          apply hL
          exact ⟨k, by simpa only [T] using hk,
            by simpa only [mu] using hkL⟩
        · simpa only [mu] using hkM
        · exfalso
          apply hR
          exact ⟨k, by simpa only [T] using hk,
            by simpa only [mu] using hkR⟩
      have hlowerLaw :=
        factorData.lowerMovingClusterConormalLaw_of_outerFaceResponse
          hblock hnonzero (fun k hk ↦ (hmiddle k hk).1)
            hlowerOuterResponse
      have hupperLaw :=
        factorData.upperMovingClusterConormalLaw_of_outerFaceResponse
          hblock hnonzero (fun k hk ↦ (hmiddle k hk).2)
            hupperOuterResponse
      have honeRho :=
        factorData.eventually_oneSided_lowerIncoming_of_completion_movingConormalLaw
          hblock hnonzero hneutral (fun k hk ↦ (hmiddle k hk).1)
            hlowerLaw hlowerCoreForward
      have honeSigma :=
        factorData.eventually_oneSided_upperIncoming_of_completion_movingConormalLaw
          hblock hnonzero hneutral (fun k hk ↦ (hmiddle k hk).2)
            hupperLaw hupperCoreForward
      obtain ⟨_hrhoVariation, _hsigmaVariation,
          ⟨rhoStar, _hrhoMem, hrho⟩,
          sigmaStar, _hsigmaMem, hsigma⟩ :=
        factorData.roots_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
          hord huniform honeRho honeSigma hweightedRho hweightedSigma
            hrootRho hrootSigma
      exact ⟨rhoStar, sigmaStar, hrho, hsigma⟩

/-- Exact constructor for the `hsix` proposition consumed by
`RestartThreeCompletionClosure`. The neutral branches are discharged by
the raw providers and the root case split above. The sole
separate premise is the different neutral-free root-budget
branch; an orbit-convergence conclusion for that branch is not logically
strong enough to recover arbitrary labelled roots. -/
theorem sixNodeCompletionRootConvergenceFromBudgets_of_tailCocycleRawChartData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (huniform :
      (threeStepCompletionNeutralIndices completion).Nonempty →
        ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
          ∀ factorData : SixNodePseudoOrbitFactorSequenceData
            (orderedCompletionSpectrum hlam completion hcard)
            (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
            rho sigma rhoReturn sigmaReturn,
            ∃ M : ℕ, Nonempty
              (UniformCurrentReturnRootNormalForm
                (by
                  have hmono := orderedCompletionSpectrum_strictMono
                    hlam completion hcard
                  exact ⟨hmono (by decide), hmono (by decide),
                    hmono (by decide), hmono (by decide), hmono (by decide)⟩)
                (factorData.shift M)))
    (hlowerCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n →
            0 ≤ factorData.lowerReturnedNormal n)
    (hupperCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n →
            0 ≤ factorData.upperReturnedNormal n)
    (hneutralFreeRoots :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        SixNodeCompletionRootConvergenceFromBudgets hlam completion hcard)
    (hupperRaw :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 0)
                (orderedCompletionSpectrum hlam completion hcard 1) →
              Tendsto sigma atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
                Nonempty (SixNodeUpperExceptionalTailCocycleRawChartData
                  hlam completion hcard N rho sigma rhoReturn sigmaReturn
                    factorData external))
    (hlowerRaw :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 4)
                (orderedCompletionSpectrum hlam completion hcard 5) →
              Tendsto rho atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
                Nonempty (SixNodeLowerExceptionalTailCocycleRawChartData
                  hlam completion hcard N rho sigma rhoReturn sigmaReturn
                    factorData external)) :
    SixNodeCompletionRootConvergenceFromBudgets hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData
    hrootRho hrootSigma hnormalRho hnormalSigma hweightedRho hweightedSigma
  by_cases hneutral :
      (threeStepCompletionNeutralIndices completion).Nonempty
  · apply factorData.roots_tendsto_of_shifted_completion_neutralCaseSplit
      hlam hblock hnonzero completion hcard
        (huniform hneutral N rho sigma rhoReturn sigmaReturn factorData)
        (hlowerCoreForward N rho sigma rhoReturn sigmaReturn factorData)
        (hupperCoreForward N rho sigma rhoReturn sigmaReturn factorData)
        hrootRho hrootSigma hweightedRho hweightedSigma
    · intro external hneutralExternal hexternal _hside hsigma
      obtain ⟨raw⟩ := hupperRaw N rho sigma rhoReturn sigmaReturn
        factorData hrootRho hrootSigma hnormalRho hnormalSigma external
          hneutralExternal hexternal hsigma
      obtain ⟨localData⟩ := raw.toLocalData hlam hblock hnonzero
        completion hcard factorData external hsigma
      exact ⟨sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleLocalData
        hlam hblock hnonzero completion hcard factorData external
          hneutralExternal hexternal hsigma hrootRho localData⟩
    · intro external hneutralExternal hexternal _hside hrho
      obtain ⟨raw⟩ := hlowerRaw N rho sigma rhoReturn sigmaReturn
        factorData hrootRho hrootSigma hnormalRho hnormalSigma external
          hneutralExternal hexternal hrho
      obtain ⟨localData⟩ := raw.toLocalData hlam hblock hnonzero
        completion hcard factorData external hrho
      exact ⟨sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleLocalData
        hlam hblock hnonzero completion hcard factorData external
          hneutralExternal hexternal hrho hrootSigma localData⟩
    · exact hneutral
  · exact hneutralFreeRoots hneutral N rho sigma rhoReturn sigmaReturn
      factorData hrootRho hrootSigma hnormalRho hnormalSigma
        hweightedRho hweightedSigma

/-! ## Exact factor-product bridge for the exceptional first variation

The cardinal-six exceptional face does not satisfy the cardinal-five
completion hypothesis used by the ordinary face-return comparison. Its
own factor equation gives the needed exact substitute: after subtracting
the nodal sextic and the returned energy, the current/next cubic product is
the monic quotient of `D * U` by the current recovered quadratic.
This is the polynomial identity for the return map. -/

/-- Exact product-defect quotient for one six-node factor step. -/
theorem IsSixNodeFactorNormalStep.cubicProduct_sub_nodal_sub_energy_eq_divByMonic
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U) :
    current.cubic * next.cubic - sixNodeNodalPolynomial lam -
        Polynomial.C next.energy =
      (sixNodeNodalPolynomial lam * U) /ₘ current.secondKind := by
  let D := sixNodeNodalPolynomial lam
  let K := current.secondKind
  let K₁ := next.secondKind
  let H₁ := next.energy
  let R := sixNodeFactorRemainder K (D * U)
  let Q := (D * U) /ₘ K
  have hupdate : K₁ - K = Polynomial.C (-(1 / H₁)) * R := by
    simpa only [D, K, K₁, H₁, R] using hstep.secondKind_update
  have henergyUpdate : Polynomial.C H₁ * (K₁ - K) = -R := by
    rw [hupdate]
    rw [← mul_assoc, ← Polynomial.C_mul]
    have hscalar : H₁ * (-(1 / H₁)) = -1 := by
      field_simp [show H₁ ≠ 0 from next.energy_ne]
    rw [hscalar]
    simp
  have hdivision : D * U = K * Q + R := by
    simpa only [D, K, R, Q] using
      sixNode_factorQuotient_remainder_identity K D U
  have hfactor : K * current.cubic * next.cubic =
      D * (K + U) + Polynomial.C H₁ * K₁ := by
    simpa only [D, K, K₁, H₁] using hstep.2
  have hmul :
      K * (current.cubic * next.cubic - D - Polynomial.C H₁) =
        K * Q := by
    calc
      K * (current.cubic * next.cubic - D - Polynomial.C H₁) =
          (K * current.cubic * next.cubic) - D * K -
            Polynomial.C H₁ * K := by ring
      _ = D * U + Polynomial.C H₁ * (K₁ - K) := by
        rw [hfactor]
        ring
      _ = D * U - R := by rw [henergyUpdate]; ring
      _ = K * Q := by rw [hdivision]; ring
  exact (mul_left_cancel₀ current.secondKind_monic.monic.ne_zero hmul)

/-- Evaluation of the factor-product bridge at any spectral node.  The
nodal sextic vanishes there, so the exact two-cubic multiplier is the next
energy plus the monic quotient. -/
theorem IsSixNodeFactorNormalStep.cubicProduct_eval_node_eq_energy_add_divByMonic
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U) (i : Fin 6) :
    current.cubic.eval (lam i) * next.cubic.eval (lam i) =
      next.energy +
        ((sixNodeNodalPolynomial lam * U) /ₘ
          current.secondKind).eval (lam i) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval (lam i))
    hstep.cubicProduct_sub_nodal_sub_energy_eq_divByMonic
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    sixNodeNodalPolynomial_eval_node] at h
  linarith

/-- Upper multiplier before squaring, with the quotient replaced by
the pivot/full-root physical normals from the root-gap identity. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalCubicProduct_eval_eq_energy_add_physical
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
    (factorData.block n).phase0.cubic.eval (mu 4) *
        (factorData.block n).phase1.cubic.eval (mu 4) =
      (factorData.block n).phase1.energy +
        DJ.eval (rho n) / (sigma n - rho n) *
            factorData.upperExceptionalPhysicalA n -
          DJ.eval (sigma n) * factorData.upperExceptionalPhysicalQ n := by
  dsimp only
  rw [(factorData.block n).chain.1.cubicProduct_eval_node_eq_energy_add_divByMonic]
  rw [factorData.upperExceptionalFactorQuotient_eval_eq_physical
    hlam completion hcard n]
  ring

/-- Reflected lower multiplier before squaring. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalCubicProduct_eval_eq_energy_add_physical
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
    (factorData.block n).phase0.cubic.eval (mu 1) *
        (factorData.block n).phase1.cubic.eval (mu 1) =
      (factorData.block n).phase1.energy +
        DJ.eval (rho n) * factorData.lowerExceptionalPhysicalQ n -
          DJ.eval (sigma n) / (sigma n - rho n) *
            factorData.lowerExceptionalPhysicalA n := by
  dsimp only
  rw [(factorData.block n).chain.1.cubicProduct_eval_node_eq_energy_add_divByMonic]
  rw [factorData.lowerExceptionalFactorQuotient_eval_eq_physical
    hlam completion hcard n]
  ring

/-- The upper zero-external return in the physical
`(a,q)` coordinates. This is an exact identity, before any Taylor
estimate or replacement of the two phase energies by the limiting
completion energy. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalZeroExternalNormalizedMass_eq_energy_add_physical_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
    sixNodeExternalReturnedCoreChart mu lam
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 4 /
        ∑ j, sixNodeExternalReturnedCoreChart mu lam
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 j =
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        ((factorData.block n).phase1.energy +
          DJ.eval (rho n) / (sigma n - rho n) *
              factorData.upperExceptionalPhysicalA n -
            DJ.eval (sigma n) *
              factorData.upperExceptionalPhysicalQ n) ^ 2 /
        ((factorData.block n).phase0.energy *
          (factorData.block n).phase1.energy) := by
  dsimp only
  rw [factorData.upperExceptionalZeroExternalNormalizedMass_eq_phaseMultiplier_sq
    hlam completion hcard lam n]
  rw [factorData.upperExceptionalCubicProduct_eval_eq_energy_add_physical
    hlam completion hcard n]

/-- Reflected exact zero-external return in physical coordinates. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalZeroExternalNormalizedMass_eq_energy_add_physical_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
    sixNodeExternalReturnedCoreChart mu lam
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 1 /
        ∑ j, sixNodeExternalReturnedCoreChart mu lam
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 j =
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        ((factorData.block n).phase1.energy +
          DJ.eval (rho n) * factorData.lowerExceptionalPhysicalQ n -
            DJ.eval (sigma n) / (sigma n - rho n) *
              factorData.lowerExceptionalPhysicalA n) ^ 2 /
        ((factorData.block n).phase0.energy *
          (factorData.block n).phase1.energy) := by
  dsimp only
  rw [factorData.lowerExceptionalZeroExternalNormalizedMass_eq_phaseMultiplier_sq
    hlam completion hcard lam n]
  rw [factorData.lowerExceptionalCubicProduct_eval_eq_energy_add_physical
    hlam completion hcard n]

/-- The actual upper omitted mass differs from the zero-external
multiplier by at most one constant times the total outside mass.
This is the finite-external component of the adapted quotient, uniformly through the
moving endpoint and every boundary cluster. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalOmittedMass_succ_sub_zeroExternalPhysicalMultiplier_le_outside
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
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            ((factorData.block n).phase1.energy +
              DJ.eval (rho n) / (sigma n - rho n) *
                  factorData.upperExceptionalPhysicalA n -
                DJ.eval (sigma n) *
                  factorData.upperExceptionalPhysicalQ n) ^ 2 /
              ((factorData.block n).phase0.energy *
                (factorData.block n).phase1.energy)| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le,
      (factorData.root0 n).2.2.2.le⟩
  obtain ⟨C, hC, hbound⟩ :=
    completion.exists_eventually_externalReturnedCoreNormalizedCoordinate_sub_zero_le_outside
      hlam hblock hnonzero hcard N sigma hsigma 4
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  have hactual :=
    factorData.upperExceptionalOmittedMass_succ_eq_normalized_externalReturnedCoreChart
      hlam hblock hnonzero completion hcard n
  have hzero :=
    factorData.upperExceptionalZeroExternalNormalizedMass_eq_energy_add_physical_sq
      hlam completion hcard n
  dsimp only at hzero
  rw [hactual, ← hzero]
  simpa [sixNodeExternalReturnedCoreNormalizedJointCoordinate,
    sixNodeExternalReturnedCoreJointChart, mu] using hn

/-- Reflected finite-external component of the adapted quotient. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalOmittedMass_succ_sub_zeroExternalPhysicalMultiplier_le_outside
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
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            ((factorData.block n).phase1.energy +
              DJ.eval (rho n) *
                  factorData.lowerExceptionalPhysicalQ n -
                DJ.eval (sigma n) / (sigma n - rho n) *
                  factorData.lowerExceptionalPhysicalA n) ^ 2 /
              ((factorData.block n).phase0.energy *
                (factorData.block n).phase1.energy)| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le,
      (factorData.root0 n).2.1.2.le⟩
  obtain ⟨C, hC, hbound⟩ :=
    completion.exists_eventually_externalReturnedCoreNormalizedCoordinate_sub_zero_le_outside
      hlam hblock hnonzero hcard N rho hrho 1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  have hactual :=
    factorData.lowerExceptionalOmittedMass_succ_eq_normalized_externalReturnedCoreChart
      hlam hblock hnonzero completion hcard n
  have hzero :=
    factorData.lowerExceptionalZeroExternalNormalizedMass_eq_energy_add_physical_sq
      hlam completion hcard n
  dsimp only at hzero
  rw [hactual, ← hzero]
  simpa [sixNodeExternalReturnedCoreNormalizedJointCoordinate,
    sixNodeExternalReturnedCoreJointChart, mu] using hn

/-- The coefficient point of the first exact factor step on the ordered
six-node completion face.  Its scalar coordinate is the returned energy of
that step, so its nonlinear product displacement is exactly the factor
quotient rather than an asymptotic surrogate. -/
def sixNodeCompletionFactorCoefficientPoint
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (n : ℕ) :
    FiveNodeMultiplierCoefficientPoint :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w := orderedCompletionRetraction hlam completion hcard n
  ((generalMonicCoefficients 3 mu w,
      generalMonicCoefficients 3 mu (threeStepWeightMap mu w)),
    threeStepWeightEnergy mu (threeStepWeightMap mu w))

/-- The odd energy lies between the geometric multiplier scale and one
even-to-odd energy increment above it.  This elementary estimate needs no
neutral node and is the summable scalar part of the actual-to-factor
coefficient-point error. -/
theorem threeStepOrbit_oddEnergy_sub_multiplierScale_nonnegative_le_increment
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (n : ℕ) :
    0 ≤ threeStepOrbitEnergy lam y (2 * n + 1) -
        Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1)) ∧
      threeStepOrbitEnergy lam y (2 * n + 1) -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
            threeStepOrbitEnergy lam y (2 * n + 1)) ≤
        threeStepOrbitEnergy lam y (2 * n + 1) -
          threeStepOrbitEnergy lam y (2 * n) := by
  let E₀ := threeStepOrbitEnergy lam y (2 * n)
  let E₁ := threeStepOrbitEnergy lam y (2 * n + 1)
  let a := Real.sqrt E₀
  let b := Real.sqrt E₁
  have hE₀ : 0 < E₀ := threeStepOrbit_energy_pos hblock (2 * n)
  have hE₁ : 0 < E₁ := threeStepOrbit_energy_pos hblock (2 * n + 1)
  have hmono : E₀ ≤ E₁ :=
    threeStepOrbit_energy_mono hblock (by omega)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt hmono
  have haSq : a ^ 2 = E₀ := Real.sq_sqrt hE₀.le
  have hbSq : b ^ 2 = E₁ := Real.sq_sqrt hE₁.le
  have hsqrt : Real.sqrt (E₀ * E₁) = a * b := by
    simpa [a, b] using Real.sqrt_mul hE₀.le E₁
  have hlower : E₀ ≤ a * b := by
    rw [← haSq, pow_two]
    exact mul_le_mul_of_nonneg_left hab ha
  have hupper : a * b ≤ E₁ := by
    rw [← hbSq, pow_two]
    exact mul_le_mul_of_nonneg_right hab hb
  dsimp only [E₀, E₁] at hsqrt hlower hupper ⊢
  rw [hsqrt]
  constructor <;> linarith

/-- The exact factor-face coefficient point differs from the actual orbit
coefficient point by at most one even-to-odd energy increment.  The face
retraction error is charged to the same increment by the ambient variance
budget, while the scalar geometric-mean error is bounded by the preceding
elementary inequality. -/
theorem ThreeStepCompletionData.exists_eventually_norm_factorCoefficientPoint_sub_orbit_le_energyIncrement
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ‖sixNodeCompletionFactorCoefficientPoint hlam completion hcard n -
          fiveNodeOrbitMultiplierCoefficientPoint lam y n‖ ≤
        C * (threeStepOrbitEnergy lam y (2 * n + 1) -
          threeStepOrbitEnergy lam y (2 * n)) := by
  let W : ℕ → iota → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → iota → ℝ :=
    fun n ↦ faceRetraction completion.completion (W n)
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ iota := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have houtZero : Tendsto
      (fun n ↦ weightOutsideMass completion.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using completion.even_outside_summable.tendsto_atTop_zero
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hstrong₀⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hstrong : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    have hd : 2 * delta = delta₀ := by dsimp only [delta]; ring
    have he : 2 * energy = energy₀ := by dsimp only [energy]; ring
    simpa [W, hd, he] using hstrong₀
  obtain ⟨M, _Lreturn, _hLreturn, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong houtZero
  obtain ⟨Kout, hKout, hout⟩ :=
    completion.exists_eventually_even_outsideMass_le_energyIncrement hblock
  obtain ⟨Lmap, hLmap, hmapLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightMap_regularCompact
      lam hdelta henergy
  obtain ⟨Lcoeff, hLcoeff, hcoeffLip⟩ :=
    exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
      lam hdelta (energy := energy)
  obtain ⟨LE, hLE, henergyLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightEnergy_regularCompact
      lam hdelta (energy := energy)
  let Ceven := 2 * Lcoeff * Kout
  let Codd := 2 * Lcoeff * Lmap * Kout
  let Cenergy := 2 * LE * Lmap * Kout
  let C := Ceven + Codd + Cenergy + 1
  have hCeven : 0 ≤ Ceven := by dsimp only [Ceven]; positivity
  have hCodd : 0 ≤ Codd := by dsimp only [Codd]; positivity
  have hCenergy : 0 ≤ Cenergy := by dsimp only [Cenergy]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hout, eventually_ge_atTop M] with n houtN hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht := htail k
  let dE := threeStepOrbitEnergy lam y (2 * (M + k) + 1) -
    threeStepOrbitEnergy lam y (2 * (M + k))
  have hdE : 0 ≤ dE := sub_nonneg.mpr
    (threeStepOrbit_energy_mono hblock (by omega))
  have hWR : dist (W (M + k)) (R (M + k)) ≤
      2 * weightOutsideMass completion.completion (W (M + k)) := by
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob (M + k)).1 (hprob (M + k)).2 (by
        simpa [weightOutsideMass] using ht.1)
  have hWRdE : dist (W (M + k)) (R (M + k)) ≤
      2 * (Kout * dE) := by
    calc
      _ ≤ 2 * weightOutsideMass completion.completion (W (M + k)) := hWR
      _ ≤ 2 * (Kout * dE) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [dE, W] using houtN
  have hevenAmbient :
      ‖generalMonicCoefficients 3 lam (R (M + k)) -
          generalMonicCoefficients 3 lam (W (M + k))‖ ≤ Ceven * dE := by
    calc
      _ = dist (generalMonicCoefficients 3 lam (W (M + k)))
          (generalMonicCoefficients 3 lam (R (M + k))) := by
        rw [dist_eq_norm, norm_sub_rev]
      _ ≤ Lcoeff * dist (W (M + k)) (R (M + k)) :=
        hcoeffLip _ ht.2.1.1 _ ht.2.2.1.1
      _ ≤ Lcoeff * (2 * (Kout * dE)) :=
        mul_le_mul_of_nonneg_left hWRdE hLcoeff
      _ = Ceven * dE := by dsimp only [Ceven]; ring
  have hmapAmbient :
      dist (threeStepWeightMap lam (W (M + k)))
          (threeStepWeightMap lam (R (M + k))) ≤
        Lmap * dist (W (M + k)) (R (M + k)) :=
    hmapLip _ ht.2.1.1 _ ht.2.2.1.1
  have hoddAmbient :
      ‖generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (R (M + k))) -
          generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (W (M + k)))‖ ≤ Codd * dE := by
    calc
      _ = dist
          (generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (W (M + k))))
          (generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (R (M + k)))) := by
        rw [dist_eq_norm, norm_sub_rev]
      _ ≤ Lcoeff * dist
          (threeStepWeightMap lam (W (M + k)))
          (threeStepWeightMap lam (R (M + k))) :=
        hcoeffLip _ ht.2.1.2 _ ht.2.2.1.2
      _ ≤ Lcoeff * (Lmap * dist (W (M + k)) (R (M + k))) := by
        gcongr
      _ ≤ Lcoeff * (Lmap * (2 * (Kout * dE))) := by
        gcongr
      _ = Codd * dE := by dsimp only [Codd]; ring
  have henergyAmbient :
      |threeStepWeightEnergy lam
            (threeStepWeightMap lam (R (M + k))) -
          threeStepWeightEnergy lam
            (threeStepWeightMap lam (W (M + k)))| ≤ Cenergy * dE := by
    calc
      _ = dist
          (threeStepWeightEnergy lam
            (threeStepWeightMap lam (W (M + k))))
          (threeStepWeightEnergy lam
            (threeStepWeightMap lam (R (M + k)))) := by
        rw [Real.dist_eq, abs_sub_comm]
      _ ≤ LE * dist
          (threeStepWeightMap lam (W (M + k)))
          (threeStepWeightMap lam (R (M + k))) :=
        henergyLip _ ht.2.1.2 _ ht.2.2.1.2
      _ ≤ LE * (Lmap * dist (W (M + k)) (R (M + k))) := by
        gcongr
      _ ≤ LE * (Lmap * (2 * (Kout * dE))) := by
        gcongr
      _ = Cenergy * dE := by dsimp only [Cenergy]; ring
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w := orderedCompletionRetraction hlam completion hcard
  have hevenFace :
      generalMonicCoefficients 3 mu (w (M + k)) =
        generalMonicCoefficients 3 lam (R (M + k)) := by
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam completion hcard]
    rw [orderedCompletionExtension_orderedCompletionRetraction]
  have hoddFace :
      generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w (M + k))) =
        generalMonicCoefficients 3 lam
          (threeStepWeightMap lam (R (M + k))) := by
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam completion hcard]
    rw [orderedCompletionExtension_threeStepWeightMap,
      orderedCompletionExtension_orderedCompletionRetraction]
  have hoddActual :
      threeStepCoefficients lam (y (2 * (M + k) + 1)) =
        generalMonicCoefficients 3 lam
          (threeStepWeightMap lam (W (M + k))) := by
    unfold threeStepCoefficients
    rw [spectralWeight_eq_threeStepWeightMap (hblock (2 * (M + k)))]
  have hfaceEnergy :
      threeStepWeightEnergy mu
          (threeStepWeightMap mu (w (M + k))) =
        threeStepWeightEnergy lam
          (threeStepWeightMap lam (R (M + k))) := by
    rw [threeStepWeightEnergy_orderedCompletionExtension
      hlam completion hcard]
    rw [orderedCompletionExtension_threeStepWeightMap,
      orderedCompletionExtension_orderedCompletionRetraction]
  have hactualEnergy :
      threeStepWeightEnergy lam
          (threeStepWeightMap lam (W (M + k))) =
        threeStepOrbitEnergy lam y (2 * (M + k) + 1) := by
    rw [← spectralWeight_eq_threeStepWeightMap
      (hblock (2 * (M + k))), threeStepWeightEnergy_spectralWeight]
    rfl
  have hscale :=
    threeStepOrbit_oddEnergy_sub_multiplierScale_nonnegative_le_increment
      hblock (M + k)
  have hscaleBound :
      |threeStepWeightEnergy mu
            (threeStepWeightMap mu (w (M + k))) -
          Real.sqrt
            (threeStepOrbitEnergy lam y (2 * (M + k)) *
              threeStepOrbitEnergy lam y (2 * (M + k) + 1))| ≤
        (Cenergy + 1) * dE := by
    calc
      _ ≤
          |threeStepWeightEnergy mu
              (threeStepWeightMap mu (w (M + k))) -
            threeStepOrbitEnergy lam y (2 * (M + k) + 1)| +
          |threeStepOrbitEnergy lam y (2 * (M + k) + 1) -
            Real.sqrt
              (threeStepOrbitEnergy lam y (2 * (M + k)) *
                threeStepOrbitEnergy lam y (2 * (M + k) + 1))| := by
        simpa using abs_sub_le _ _ _
      _ ≤ Cenergy * dE + dE := by
        apply add_le_add
        · simpa only [hfaceEnergy, hactualEnergy] using henergyAmbient
        · rw [abs_of_nonneg hscale.1]
          simpa only [dE] using hscale.2
      _ = (Cenergy + 1) * dE := by ring
  have heven :
      ‖generalMonicCoefficients 3 mu (w (M + k)) -
          threeStepCoefficients lam (y (2 * (M + k)))‖ ≤
        Ceven * dE := by
    simpa [threeStepCoefficients, W, hevenFace] using hevenAmbient
  have hodd :
      ‖generalMonicCoefficients 3 mu
            (threeStepWeightMap mu (w (M + k))) -
          threeStepCoefficients lam (y (2 * (M + k) + 1))‖ ≤
        Codd * dE := by
    simpa [hoddActual, hoddFace] using hoddAmbient
  have hCevenC : Ceven ≤ C := by dsimp only [C]; linarith
  have hCoddC : Codd ≤ C := by dsimp only [C]; linarith
  have hCenergyC : Cenergy + 1 ≤ C := by dsimp only [C]; linarith
  dsimp only [sixNodeCompletionFactorCoefficientPoint,
    fiveNodeOrbitMultiplierCoefficientPoint]
  simp only [Prod.sub_def, Prod.norm_def]
  exact max_le
    (max_le
      (heven.trans (mul_le_mul_of_nonneg_right hCevenC hdE))
      (hodd.trans (mul_le_mul_of_nonneg_right hCoddC hdE)))
    (hscaleBound.trans (mul_le_mul_of_nonneg_right hCenergyC hdE))

/-- The actual-to-factor coefficient-point discrepancy is absolutely
summable.  Thus every first-variation comparison across these two points can
be charged directly to the raw-error sequence. -/
theorem ThreeStepCompletionData.summable_norm_factorCoefficientPoint_sub_orbit
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    Summable (fun n ↦
      ‖sixNodeCompletionFactorCoefficientPoint hlam completion hcard n -
        fiveNodeOrbitMultiplierCoefficientPoint lam y n‖) := by
  obtain ⟨C, _hC, hbound⟩ :=
    completion.exists_eventually_norm_factorCoefficientPoint_sub_orbit_le_energyIncrement
      hlam hblock hcard
  have hfull : Summable (fun k ↦
      threeStepOrbitEnergy lam y (k + 1) -
        threeStepOrbitEnergy lam y k) :=
    (threeStepOrbit_energy_increment_hasSum
      hblock completion.energy_tendsto).summable
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) :=
    (strictMono_id.const_mul (by omega : 0 < 2)).injective
  have heven : Summable (fun n ↦
      threeStepOrbitEnergy lam y (2 * n + 1) -
        threeStepOrbitEnergy lam y (2 * n)) := by
    simpa [Function.comp_def] using hfull.comp_injective hinj
  have hmajor := heven.mul_left C
  apply hmajor.of_norm_bounded_eventually_nat
  filter_upwards [hbound] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hn

/-- The exact factor coefficient point itself is `O(X_n)` from the limiting
fixed-sheet point. -/
theorem ThreeStepCompletionData.exists_eventually_norm_factorCoefficientPoint_sub_limit_le_energyDefect
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ‖sixNodeCompletionFactorCoefficientPoint hlam completion hcard n -
          fiveNodeLimitMultiplierCoefficientPoint completion‖ ≤
        C * fiveNodeCompletionEnergyDefect completion n := by
  obtain ⟨Cfactor, hCfactor, hfactor⟩ :=
    completion.exists_eventually_norm_factorCoefficientPoint_sub_orbit_le_energyIncrement
      hlam hblock hcard
  obtain ⟨Corbit, hCorbit, horbit⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock completion
  let C := Cfactor + Corbit + 1
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfactor, horbit] with n hfactorN horbitN
  let pFactor := sixNodeCompletionFactorCoefficientPoint
    hlam completion hcard n
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let Xd := fiveNodeCompletionEnergyDefect completion n
  have hX : 0 ≤ Xd := by
    dsimp only [Xd, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hincrement :
      threeStepOrbitEnergy lam y (2 * n + 1) -
          threeStepOrbitEnergy lam y (2 * n) ≤ Xd := by
    dsimp only [Xd, fiveNodeCompletionEnergyDefect]
    have hodd : threeStepOrbitEnergy lam y (2 * n + 1) ≤
        completion.energy := by
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * n + 1, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
    linarith
  have hfactorN' : ‖pFactor - p‖ ≤ Cfactor * Xd :=
    hfactorN.trans
      (mul_le_mul_of_nonneg_left hincrement hCfactor.le)
  have horbitN' : ‖p - pStar‖ ≤ Corbit * Xd := by
    simpa only [p, pStar, Xd] using horbitN
  change ‖pFactor - pStar‖ ≤ C * Xd
  calc
    ‖pFactor - pStar‖ ≤ ‖pFactor - p‖ + ‖p - pStar‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (pFactor - p) (p - pStar)
    _ ≤ Cfactor * Xd + Corbit * Xd :=
      add_le_add hfactorN' horbitN'
    _ ≤ C * Xd := by
      dsimp only [C]
      nlinarith

/-- Completion form of the exact factor-product bridge. The full
nonlinear displacement of the face coefficient point from the limiting
fixed sheet is the monic quotient in the root-gap identity. -/
theorem SixNodePseudoOrbitFactorSequenceData.factorCoefficientProductDisplacement_eq_divByMonic
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) :
    let pFactor := sixNodeCompletionFactorCoefficientPoint
      hlam completion hcard (N + n)
    (generalMonicPolynomial 3 pFactor.1.1 *
          generalMonicPolynomial 3 pFactor.1.2 - Polynomial.C pFactor.2) -
        (generalMonicPolynomial 3 completion.cEven *
          generalMonicPolynomial 3 completion.cOdd -
            Polynomial.C completion.energy) =
      (sixNodeNodalPolynomial
            (orderedCompletionSpectrum hlam completion hcard) *
          (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w := orderedCompletionRetraction hlam completion hcard
  let pFactor := sixNodeCompletionFactorCoefficientPoint
    hlam completion hcard (N + n)
  have hpoly (v : Fin 6 → ℝ) :
      generalMonicPolynomial 3 (generalMonicCoefficients 3 mu v) =
        sixNodeCanonicalCubic mu v := by
    simp [sixNodeCanonicalCubic, generalMonicPolynomial,
      Fin.sum_univ_three]
    ring
  have heven : generalMonicPolynomial 3 pFactor.1.1 =
      (factorData.block n).phase0.cubic := by
    rw [show pFactor.1.1 = generalMonicCoefficients 3 mu (w (N + n)) by rfl,
      hpoly, (factorData.block n).phase0_canonical.cubic_eq]
    simp [sixNodeCanonicalWeightOrbit, mu, w]
  have hodd : generalMonicPolynomial 3 pFactor.1.2 =
      (factorData.block n).phase1.cubic := by
    rw [show pFactor.1.2 = generalMonicCoefficients 3 mu
        (threeStepWeightMap mu (w (N + n))) by rfl,
      hpoly, (factorData.block n).phase1_canonical.cubic_eq]
    simp [sixNodeCanonicalWeightOrbit, mu, w]
  have henergy : pFactor.2 = (factorData.block n).phase1.energy := by
    exact (factorData.block n).phase1_canonical.energy_eq.symm
  have hlimit :
      generalMonicPolynomial 3 completion.cEven *
            generalMonicPolynomial 3 completion.cOdd =
        sixNodeNodalPolynomial mu + Polynomial.C completion.energy := by
    rw [← threeStepLimitPolynomial_eq_generalMonicPolynomial_three,
      ← threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
    exact completion.ordered_cardSix_limit_fixedSheet hlam hcard
  dsimp only
  rw [show sixNodeCompletionFactorCoefficientPoint
      hlam completion hcard (N + n) = pFactor by rfl]
  rw [heven, hodd, henergy, hlimit]
  have hexact :=
    (factorData.block n).chain.1.cubicProduct_sub_nodal_sub_energy_eq_divByMonic
  calc
    (factorData.block n).phase0.cubic *
          (factorData.block n).phase1.cubic -
        Polynomial.C (factorData.block n).phase1.energy -
        (sixNodeNodalPolynomial mu + Polynomial.C completion.energy -
          Polynomial.C completion.energy) =
      (factorData.block n).phase0.cubic *
          (factorData.block n).phase1.cubic -
        sixNodeNodalPolynomial mu -
          Polynomial.C (factorData.block n).phase1.energy := by ring
    _ = _ := by simpa only [mu] using hexact

/-- The exact quotient supplied by the factor equation differs from the
coefficient first variation at any fixed evaluation point by `O(X_n²)`.
This is the collision-safe cardinal-six replacement for the ordinary
cardinal-five face-product remainder. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_abs_factorFirstVariation_eval_sub_divByMonic_le_energyDefect_sq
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
    (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let pFactor := sixNodeCompletionFactorCoefficientPoint
        hlam completion hcard (N + n)
      let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
      let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
        completion.cEven completion.cOdd
          (pFactor - pStar).1.1 (pFactor - pStar).1.2
            (pFactor - pStar).2
      |dDFactor.eval t -
          (((sixNodeNodalPolynomial
                (orderedCompletionSpectrum hlam completion hcard) *
              (factorData.block n).normal0) /ₘ
            (factorData.block n).phase0.secondKind).eval t)| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    completion.exists_eventually_norm_factorCoefficientPoint_sub_limit_le_energyDefect
      hlam hblock hcard
  let A := (1 + |t| + |t| ^ 2) ^ 2
  let K := A * C₀ ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := mul_pos hA (sq_pos_of_pos hC₀)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hpoint
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  have hpointN := hM (N + n) (by omega)
  let pFactor := sixNodeCompletionFactorCoefficientPoint
    hlam completion hcard (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (pFactor - pStar).1.1 (pFactor - pStar).1.2
        (pFactor - pStar).2
  have hX : 0 ≤ fiveNodeCompletionEnergyDefect completion (N + n) := by
    unfold fiveNodeCompletionEnergyDefect
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hpointN' : ‖pFactor - pStar‖ ≤
      C₀ * fiveNodeCompletionEnergyDefect completion (N + n) := by
    simpa only [pFactor, pStar] using hpointN
  have hproduct :=
    abs_fiveNodeMultiplierCoefficientProductDisplacement_eval_sub_firstVariation_le
      pFactor pStar t
  have hexact := factorData.factorCoefficientProductDisplacement_eq_divByMonic
    hlam completion hcard n
  dsimp only at hexact
  have hexact' :
      (generalMonicPolynomial 3 pFactor.1.1 *
            generalMonicPolynomial 3 pFactor.1.2 - Polynomial.C pFactor.2) -
          (generalMonicPolynomial 3 pStar.1.1 *
            generalMonicPolynomial 3 pStar.1.2 - Polynomial.C pStar.2) =
        (sixNodeNodalPolynomial
              (orderedCompletionSpectrum hlam completion hcard) *
            (factorData.block n).normal0) /ₘ
          (factorData.block n).phase0.secondKind := by
    simpa only [pFactor, pStar, fiveNodeLimitMultiplierCoefficientPoint]
      using hexact
  rw [hexact'] at hproduct
  change |dDFactor.eval t -
      (((sixNodeNodalPolynomial
            (orderedCompletionSpectrum hlam completion hcard) *
          (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval t)| ≤
    K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2
  calc
    _ ≤ A * ‖pFactor - pStar‖ ^ 2 := by
      simpa [A, dDFactor, pStar, fiveNodeLimitMultiplierCoefficientPoint,
        Polynomial.eval_sub, abs_sub_comm] using hproduct
    _ ≤ A *
        (C₀ * fiveNodeCompletionEnergyDefect completion (N + n)) ^ 2 := by
      gcongr
    _ = K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 := by
      dsimp only [K]
      ring

/-- Replacing the exact factor-face displacement by the actual orbit
displacement changes the first-variation evaluation by an absolutely
summable sequence.  This is precisely the ambient-retraction part of the
raw error in the exceptional canonical cancellation. -/
theorem ThreeStepCompletionData.summable_abs_actualFirstVariation_eval_sub_factorFirstVariation
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (t : ℝ) :
    Summable (fun n ↦
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
      let pFactor := sixNodeCompletionFactorCoefficientPoint
        hlam completion hcard (N + n)
      let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        completion.cEven completion.cOdd
          (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
      let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
        completion.cEven completion.cOdd
          (pFactor - pStar).1.1 (pFactor - pStar).1.2
            (pFactor - pStar).2
      |dD.eval t - dDFactor.eval t|) := by
  let A := (1 + |t| + |t| ^ 2) *
      (|monicCubicCoefficientEval completion.cOdd t| +
        |monicCubicCoefficientEval completion.cEven t|) + 1
  have hpoint := completion.summable_norm_factorCoefficientPoint_sub_orbit
    hlam hblock hcard
  have hshift : Summable (fun n ↦
      ‖sixNodeCompletionFactorCoefficientPoint
            hlam completion hcard (N + n) -
        fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)‖) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).2 hpoint
  have hmajor := hshift.mul_left A
  apply hmajor.of_norm_bounded_eventually_nat
  apply Filter.Eventually.of_forall
  intro n
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pFactor := sixNodeCompletionFactorCoefficientPoint
    hlam completion hcard (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
  let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (pFactor - pStar).1.1 (pFactor - pStar).1.2
        (pFactor - pStar).2
  have hraw := abs_fiveNodeCoefficientProductFirstVariation_eval_sub_le
    completion.cEven completion.cOdd
      (p - pStar).1.1 (p - pStar).1.2
      (pFactor - pStar).1.1 (pFactor - pStar).1.2
      (p - pStar).2 (pFactor - pStar).2 t
  have heven :
      (p - pStar).1.1 - (pFactor - pStar).1.1 =
        p.1.1 - pFactor.1.1 := by
    funext j
    simp only [Prod.sub_def, Pi.sub_apply]
    ring
  have hodd :
      (p - pStar).1.2 - (pFactor - pStar).1.2 =
        p.1.2 - pFactor.1.2 := by
    funext j
    simp only [Prod.sub_def, Pi.sub_apply]
    ring
  have hscale :
      (p - pStar).2 - (pFactor - pStar).2 = p.2 - pFactor.2 := by
    simp only [Prod.sub_def]
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
  calc
    |dD.eval t - dDFactor.eval t| ≤ A * ‖pFactor - p‖ := by
      simpa [A, dD, dDFactor, heven, hodd, hscale,
        Prod.norm_def, norm_sub_rev] using hraw
    _ = A *
        ‖sixNodeCompletionFactorCoefficientPoint
              hlam completion hcard (N + n) -
          fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)‖ := by
      rfl

/-! ## Reduction of the canonical cancellation to the moving-root shear

The preceding two estimates remove all coefficient-chart and ambient
retraction errors from the six-node normal form. What remains is the local
factor-side statement: the first jet of the exact returned root cancels the
`D_J(rho) a` (respectively `D_J(sigma) a`) part of the endpoint quotient.
The following residuals spell out that one source term literally. -/

/-- Upper factor-side remainder in the cancelled calculation. Its first summand is the exact quotient from the root-gap identity, its
second summand is the exact returned-lower-root logarithmic correction, and
the last summand removes the physical five-face shear. -/
def sixNodeUpperExceptionalFactorRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let quotient :=
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 4)
  (-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
        completion.energy * quotient) +
    (sixNodeUpperExceptionalCorrection mu (lam external) (rhoReturn n) -
      sixNodeUpperExceptionalCorrection mu (lam external) (rho n)) -
    sixNodeUpperExceptionalCanonicalTransverseScale mu (lam external) *
      sixNodeUpperExceptionalPhysicalTransverse
        hlam completion hcard N factorData n

/-- Reflected factor-side remainder. -/
def sixNodeLowerExceptionalFactorRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let quotient :=
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 1)
  (-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
        completion.energy * quotient) +
    (sixNodeLowerExceptionalCorrection mu (lam external) (sigmaReturn n) -
      sixNodeLowerExceptionalCorrection mu (lam external) (sigma n)) -
    sixNodeLowerExceptionalCanonicalTransverseScale mu (lam external) *
      sixNodeLowerExceptionalPhysicalTransverse
        hlam completion hcard N factorData n

/-- Exact upper decomposition before inserting the factor coefficient first
variation. -/
theorem sixNodeUpperExceptional_exactReturn_sub_scale_sub_factorRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    let quotient :=
      ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu 4)
    sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N rho rhoReturn external n -
        sixNodeUpperExceptionalCanonicalTransverseScale mu (lam external) *
          sixNodeUpperExceptionalPhysicalTransverse
            hlam completion hcard N factorData n -
        sixNodeUpperExceptionalFactorRootShearResidual
          hlam completion hcard factorData external n =
      (-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
          completion.energy) * (dD.eval (mu 4) - quotient) := by
  simp [sixNodeUpperExceptionalExactReturnCorrectedFirstVariation,
    sixNodeUpperExceptionalFactorRootShearResidual]
  ring

/-- Reflected exact decomposition. -/
theorem sixNodeLowerExceptional_exactReturn_sub_scale_sub_factorRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    let quotient :=
      ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu 1)
    sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N sigma sigmaReturn external n -
        sixNodeLowerExceptionalCanonicalTransverseScale mu (lam external) *
          sixNodeLowerExceptionalPhysicalTransverse
            hlam completion hcard N factorData n -
        sixNodeLowerExceptionalFactorRootShearResidual
          hlam completion hcard factorData external n =
      (-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
          completion.energy) * (dD.eval (mu 1) - quotient) := by
  simp [sixNodeLowerExceptionalExactReturnCorrectedFirstVariation,
    sixNodeLowerExceptionalFactorRootShearResidual]
  ring

/-- Explicit summable raw error caused by replacing the actual orbit
coefficient displacement with its exact face retraction.  The scalar
`coefficient` is kept generic so the same declaration serves both reflected
exceptional faces. -/
def sixNodeExceptionalCanonicalCoefficientTransportRawError
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (alpha : Fin 6) (coefficient : ℝ) (n : ℕ) : ℝ :=
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pFactor := sixNodeCompletionFactorCoefficientPoint
    hlam completion hcard (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
  let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (pFactor - pStar).1.1 (pFactor - pStar).1.2
        (pFactor - pStar).2
  |coefficient| * |dD.eval
    (orderedCompletionSpectrum hlam completion hcard alpha) -
      dDFactor.eval
        (orderedCompletionSpectrum hlam completion hcard alpha)|

/-- The displayed coefficient-transport error is summable. -/
theorem ThreeStepCompletionData.summable_exceptionalCanonicalCoefficientTransportRawError
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (alpha : Fin 6) (coefficient : ℝ) :
    Summable (sixNodeExceptionalCanonicalCoefficientTransportRawError
      hlam completion hcard N alpha coefficient) := by
  have hbase :=
    completion.summable_abs_actualFirstVariation_eval_sub_factorFirstVariation
      hlam hblock hcard N
        (orderedCompletionSpectrum hlam completion hcard alpha)
  have hsum := Summable.const_smul |coefficient| hbase
  refine hsum.congr (fun n ↦ ?_)
  simp only [sixNodeExceptionalCanonicalCoefficientTransportRawError,
    smul_eq_mul]

/-- All non-root pieces of the upper canonical cancellation are now
automatic. The sole premise is the factor-side moving-root
shear residual, bounded quadratically in the energy defect. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalCanonicalFirstVariation_of_factorRootShear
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
    (external : iota)
    (hrootShear : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let coefficient :=
      -2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
        completion.energy
    Summable (sixNodeExceptionalCanonicalCoefficientTransportRawError
        hlam completion hcard N 4 coefficient) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N rho rhoReturn external n -
          sixNodeUpperExceptionalCanonicalTransverseScale
              mu (lam external) *
            sixNodeUpperExceptionalPhysicalTransverse
              hlam completion hcard N factorData n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
            sixNodeExceptionalCanonicalCoefficientTransportRawError
              hlam completion hcard N 4 coefficient n := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
      completion.energy
  have hraw :=
    completion.summable_exceptionalCanonicalCoefficientTransportRawError
      hlam hblock hcard N 4 coefficient
  obtain ⟨Kroot, hKroot, hroot⟩ := hrootShear
  obtain ⟨Kquot, hKquot, hquot⟩ :=
    factorData.eventually_abs_factorFirstVariation_eval_sub_divByMonic_le_energyDefect_sq
      hlam hblock completion hcard (mu 4)
  let K := Kroot + |coefficient| * Kquot
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨by simpa only [mu, coefficient] using hraw, K, hK, ?_⟩
  filter_upwards [hroot, hquot] with n hrootN hquotN
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pFactor := sixNodeCompletionFactorCoefficientPoint
    hlam completion hcard (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
  let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (pFactor - pStar).1.1 (pFactor - pStar).1.2
        (pFactor - pStar).2
  let quotient :=
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 4)
  let residual := sixNodeUpperExceptionalFactorRootShearResidual
    hlam completion hcard factorData external n
  let X := fiveNodeCompletionEnergyDefect completion (N + n)
  have hdecompRaw :=
    sixNodeUpperExceptional_exactReturn_sub_scale_sub_factorRootShearResidual
      hlam completion hcard factorData external n
  have hdecomp :
      sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N rho rhoReturn external n -
          sixNodeUpperExceptionalCanonicalTransverseScale
              mu (lam external) *
            sixNodeUpperExceptionalPhysicalTransverse
              hlam completion hcard N factorData n =
        residual + coefficient * (dD.eval (mu 4) - quotient) := by
    dsimp only at hdecompRaw
    change _ - _ - residual =
      coefficient * (dD.eval (mu 4) - quotient) at hdecompRaw
    linarith
  have hquotN' : |dDFactor.eval (mu 4) - quotient| ≤ Kquot * X ^ 2 := by
    simpa only [mu, pFactor, pStar, dDFactor, quotient, X] using hquotN
  have hrootN' : |residual| ≤ Kroot * X ^ 2 := by
    simpa only [residual, X] using hrootN
  rw [hdecomp]
  calc
    |residual + coefficient * (dD.eval (mu 4) - quotient)| ≤
        |residual| + |coefficient| *
          (|dD.eval (mu 4) - dDFactor.eval (mu 4)| +
            |dDFactor.eval (mu 4) - quotient|) := by
      calc
        _ ≤ |residual| +
            |coefficient * (dD.eval (mu 4) - quotient)| :=
          abs_add_le _ _
        _ = |residual| + |coefficient| *
            |dD.eval (mu 4) - quotient| := by rw [abs_mul]
        _ ≤ |residual| + |coefficient| *
            (|dD.eval (mu 4) - dDFactor.eval (mu 4)| +
              |dDFactor.eval (mu 4) - quotient|) := by
          gcongr
          simpa only [sub_add_sub_cancel] using
            abs_add_le (dD.eval (mu 4) - dDFactor.eval (mu 4))
              (dDFactor.eval (mu 4) - quotient)
    _ ≤ Kroot * X ^ 2 + |coefficient| *
          (|dD.eval (mu 4) - dDFactor.eval (mu 4)| + Kquot * X ^ 2) := by
      gcongr
    _ = K * X ^ 2 +
        sixNodeExceptionalCanonicalCoefficientTransportRawError
          hlam completion hcard N 4 coefficient n := by
      dsimp only [K, X, coefficient, mu,
        sixNodeExceptionalCanonicalCoefficientTransportRawError,
        p, pFactor, pStar, dD, dDFactor]
      ring

/-- Reflected completion of the same reduction. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalCanonicalFirstVariation_of_factorRootShear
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
    (external : iota)
    (hrootShear : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let coefficient :=
      -2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
        completion.energy
    Summable (sixNodeExceptionalCanonicalCoefficientTransportRawError
        hlam completion hcard N 1 coefficient) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N sigma sigmaReturn external n -
          sixNodeLowerExceptionalCanonicalTransverseScale
              mu (lam external) *
            sixNodeLowerExceptionalPhysicalTransverse
              hlam completion hcard N factorData n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
            sixNodeExceptionalCanonicalCoefficientTransportRawError
              hlam completion hcard N 1 coefficient n := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
      completion.energy
  have hraw :=
    completion.summable_exceptionalCanonicalCoefficientTransportRawError
      hlam hblock hcard N 1 coefficient
  obtain ⟨Kroot, hKroot, hroot⟩ := hrootShear
  obtain ⟨Kquot, hKquot, hquot⟩ :=
    factorData.eventually_abs_factorFirstVariation_eval_sub_divByMonic_le_energyDefect_sq
      hlam hblock completion hcard (mu 1)
  let K := Kroot + |coefficient| * Kquot
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨by simpa only [mu, coefficient] using hraw, K, hK, ?_⟩
  filter_upwards [hroot, hquot] with n hrootN hquotN
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pFactor := sixNodeCompletionFactorCoefficientPoint
    hlam completion hcard (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
  let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd
      (pFactor - pStar).1.1 (pFactor - pStar).1.2
        (pFactor - pStar).2
  let quotient :=
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 1)
  let residual := sixNodeLowerExceptionalFactorRootShearResidual
    hlam completion hcard factorData external n
  let X := fiveNodeCompletionEnergyDefect completion (N + n)
  have hdecompRaw :=
    sixNodeLowerExceptional_exactReturn_sub_scale_sub_factorRootShearResidual
      hlam completion hcard factorData external n
  have hdecomp :
      sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N sigma sigmaReturn external n -
          sixNodeLowerExceptionalCanonicalTransverseScale
              mu (lam external) *
            sixNodeLowerExceptionalPhysicalTransverse
              hlam completion hcard N factorData n =
        residual + coefficient * (dD.eval (mu 1) - quotient) := by
    dsimp only at hdecompRaw
    change _ - _ - residual =
      coefficient * (dD.eval (mu 1) - quotient) at hdecompRaw
    linarith
  have hquotN' : |dDFactor.eval (mu 1) - quotient| ≤ Kquot * X ^ 2 := by
    simpa only [mu, pFactor, pStar, dDFactor, quotient, X] using hquotN
  have hrootN' : |residual| ≤ Kroot * X ^ 2 := by
    simpa only [residual, X] using hrootN
  rw [hdecomp]
  calc
    |residual + coefficient * (dD.eval (mu 1) - quotient)| ≤
        |residual| + |coefficient| *
          (|dD.eval (mu 1) - dDFactor.eval (mu 1)| +
            |dDFactor.eval (mu 1) - quotient|) := by
      calc
        _ ≤ |residual| +
            |coefficient * (dD.eval (mu 1) - quotient)| :=
          abs_add_le _ _
        _ = |residual| + |coefficient| *
            |dD.eval (mu 1) - quotient| := by rw [abs_mul]
        _ ≤ |residual| + |coefficient| *
            (|dD.eval (mu 1) - dDFactor.eval (mu 1)| +
              |dDFactor.eval (mu 1) - quotient|) := by
          gcongr
          simpa only [sub_add_sub_cancel] using
            abs_add_le (dD.eval (mu 1) - dDFactor.eval (mu 1))
              (dDFactor.eval (mu 1) - quotient)
    _ ≤ Kroot * X ^ 2 + |coefficient| *
          (|dD.eval (mu 1) - dDFactor.eval (mu 1)| + Kquot * X ^ 2) := by
      gcongr
    _ = K * X ^ 2 +
        sixNodeExceptionalCanonicalCoefficientTransportRawError
          hlam completion hcard N 1 coefficient n := by
      dsimp only [K, X, coefficient, mu,
        sixNodeExceptionalCanonicalCoefficientTransportRawError,
        p, pFactor, pStar, dD, dDFactor]
      ring

/-! ## moving transverse in six-node normal form

The exact quotient has coefficient `D_J(sigma_n)` (respectively
`D_J(rho_n)`) on the physical full-root normal. Keeping that coefficient
inside the transverse makes the root-shear remainder quadratic;
its replacement by the fixed neutral coefficient is only needed at the
later `o(X_n)` comparison. -/

/-- Deleting one node and applying the six-node interpolation identity to
the retained nodal polynomial leaves exactly the deleted-node summand. -/
theorem sixNodeLagrangeCoeff_mul_faceNodal_eval
    {mu : Fin 6 → ℝ} (hmu : Function.Injective mu)
    (alpha : Fin 6) (h : ℝ) :
    sixNodeLagrangeCoeff mu h alpha *
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum alpha mu)).eval (mu alpha) =
      (Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum alpha mu)).eval h := by
  let D := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum alpha mu)
  have hD : D.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D, Lagrange.natDegree_nodal]
  have hdegree : D.degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hD.monic.ne_zero,
      hD.natDegree_eq]
    norm_num
  have hnode (i : Fin 5) : D.eval (mu (alpha.succAbove i)) = 0 := by
    simpa [D, sixNodeFaceSpectrum] using
      Lagrange.eval_nodal_at_node
        (v := sixNodeFaceSpectrum alpha mu) (s := Finset.univ)
        (Finset.mem_univ i)
  have hinterp := sixNode_lagrange_eval hmu hdegree h
  rw [Fin.sum_univ_succAbove
    (fun i ↦ sixNodeLagrangeCoeff mu h i * D.eval (mu i)) alpha]
    at hinterp
  simp only [hnode, mul_zero, Finset.sum_const_zero, add_zero] at hinterp
  exact hinterp.symm

/-- The moving upper shear coefficient left by the exact quotient
after cancellation of its pivot-normal summand. -/
def sixNodeUpperExceptionalDynamicCanonicalCoefficient
    (mu : Fin 6 → ℝ) (h H : ℝ) (sigma : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * sixNodeUpperExceptionalBetaAlpha mu h *
      (Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 4 mu)).eval (sigma n) / H

/-- Reflected moving shear coefficient, expressed against the oriented
physical transverse `-e`. -/
def sixNodeLowerExceptionalDynamicCanonicalCoefficient
    (mu : Fin 6 → ℝ) (h H : ℝ) (rho : ℕ → ℝ) (n : ℕ) : ℝ :=
  -2 * sixNodeLowerExceptionalBetaAlpha mu h *
      (Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 1 mu)).eval (rho n) / H

/-- Upper moving coefficient times the physical full-root normal. -/
def sixNodeUpperExceptionalDynamicCanonicalTransverse
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) : ℝ :=
  sixNodeUpperExceptionalDynamicCanonicalCoefficient
      (orderedCompletionSpectrum hlam completion hcard) (lam external)
      completion.energy sigma n *
    factorData.upperExceptionalPhysicalQ n

/-- Reflected moving coefficient times the physical full-root normal. -/
def sixNodeLowerExceptionalDynamicCanonicalTransverse
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) : ℝ :=
  sixNodeLowerExceptionalDynamicCanonicalCoefficient
      (orderedCompletionSpectrum hlam completion hcard) (lam external)
      completion.energy rho n *
    factorData.lowerExceptionalPhysicalQ n

/-- The moving upper quotient coefficient converges to the fixed neutral
scale. -/
theorem ThreeStepCompletionData.tendsto_upperExceptionalDynamicCanonicalCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) {external : iota}
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    {sigma : ℕ → ℝ}
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    Tendsto (sixNodeUpperExceptionalDynamicCanonicalCoefficient
      (orderedCompletionSpectrum hlam completion hcard) (lam external)
      completion.energy sigma) atTop
      (nhds (sixNodeUpperExceptionalCanonicalTransverseScale
        (orderedCompletionSpectrum hlam completion hcard) (lam external))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  let beta := sixNodeUpperExceptionalBetaAlpha mu (lam external)
  let scale := sixNodeUpperExceptionalCanonicalTransverseScale
    mu (lam external)
  have hDJ : Tendsto (fun n ↦ DJ.eval (sigma n)) atTop
      (nhds (DJ.eval (mu 4))) :=
    (Polynomial.continuous DJ).continuousAt.tendsto.comp hsigma
  have hcoefficient : Tendsto
      (fun n ↦ 2 * beta * DJ.eval (sigma n) / completion.energy)
      atTop (nhds (2 * beta * DJ.eval (mu 4) / completion.energy)) := by
    simpa only [mul_assoc] using
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 2 * beta)
        atTop (nhds (2 * beta))).mul hDJ).div_const completion.energy)
  have hinterp : beta * DJ.eval (mu 4) = DJ.eval (lam external) := by
    dsimp only [beta, DJ, sixNodeUpperExceptionalBetaAlpha]
    exact sixNodeLagrangeCoeff_mul_faceNodal_eval
        (mu := mu)
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective 4 (lam external)
  have hscale := completion.upperExceptionalCanonicalTransverseScale_eq_faceNodal
    hlam hcard hneutral hexternal
  have hlimit : 2 * beta * DJ.eval (mu 4) / completion.energy = scale := by
    calc
      2 * beta * DJ.eval (mu 4) / completion.energy =
          2 * (beta * DJ.eval (mu 4)) / completion.energy := by ring
      _ = 2 * DJ.eval (lam external) / completion.energy := by rw [hinterp]
      _ = scale := by simpa only [mu, DJ, scale] using hscale
  rw [hlimit] at hcoefficient
  change Tendsto
    (fun n ↦ 2 * beta * DJ.eval (sigma n) / completion.energy)
    atTop (nhds scale)
  exact hcoefficient

/-- Reflected moving coefficient convergence. -/
theorem ThreeStepCompletionData.tendsto_lowerExceptionalDynamicCanonicalCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) {external : iota}
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    {rho : ℕ → ℝ}
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    Tendsto (sixNodeLowerExceptionalDynamicCanonicalCoefficient
      (orderedCompletionSpectrum hlam completion hcard) (lam external)
      completion.energy rho) atTop
      (nhds (sixNodeLowerExceptionalCanonicalTransverseScale
        (orderedCompletionSpectrum hlam completion hcard) (lam external))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  let beta := sixNodeLowerExceptionalBetaAlpha mu (lam external)
  let scale := sixNodeLowerExceptionalCanonicalTransverseScale
    mu (lam external)
  have hDJ : Tendsto (fun n ↦ DJ.eval (rho n)) atTop
      (nhds (DJ.eval (mu 1))) :=
    (Polynomial.continuous DJ).continuousAt.tendsto.comp hrho
  have hcoefficient : Tendsto
      (fun n ↦ -2 * beta * DJ.eval (rho n) / completion.energy)
      atTop (nhds (-2 * beta * DJ.eval (mu 1) / completion.energy)) := by
    simpa only [mul_assoc] using
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ -2 * beta)
        atTop (nhds (-2 * beta))).mul hDJ).div_const completion.energy)
  have hinterp : beta * DJ.eval (mu 1) = DJ.eval (lam external) := by
    dsimp only [beta, DJ, sixNodeLowerExceptionalBetaAlpha]
    exact sixNodeLagrangeCoeff_mul_faceNodal_eval
        (mu := mu)
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective 1 (lam external)
  have hscale := completion.lowerExceptionalCanonicalTransverseScale_eq_faceNodal
    hlam hcard hneutral hexternal
  have hlimit : -2 * beta * DJ.eval (mu 1) / completion.energy = scale := by
    calc
      -2 * beta * DJ.eval (mu 1) / completion.energy =
          -2 * (beta * DJ.eval (mu 1)) / completion.energy := by ring
      _ = -2 * DJ.eval (lam external) / completion.energy := by rw [hinterp]
      _ = scale := by simpa only [mu, DJ, scale] using hscale
  rw [hlimit] at hcoefficient
  change Tendsto
    (fun n ↦ -2 * beta * DJ.eval (rho n) / completion.energy)
    atTop (nhds scale)
  exact hcoefficient

/-- The moving upper transverse differs from the fixed neutral
scale times the source five-face transverse by `o(X_n)`. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicCanonicalTransverse_sub_scaledPhysical_isLittleO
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
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    (fun n ↦
      sixNodeUpperExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n -
        sixNodeUpperExceptionalCanonicalTransverseScale
            (orderedCompletionSpectrum hlam completion hcard) (lam external) *
          sixNodeUpperExceptionalPhysicalTransverse
            hlam completion hcard N factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let scale := sixNodeUpperExceptionalCanonicalTransverseScale
    mu (lam external)
  let coefficient := sixNodeUpperExceptionalDynamicCanonicalCoefficient
    mu (lam external) completion.energy sigma
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  have hcoefficient : Tendsto coefficient atTop (nhds scale) := by
    simpa only [coefficient, scale, mu] using
      completion.tendsto_upperExceptionalDynamicCanonicalCoefficient
        hlam hcard hneutral hexternal hsigma
  have hcoefficientZero : Tendsto (fun n ↦ coefficient n - scale)
      atTop (nhds 0) := by
    simpa only [sub_self] using hcoefficient.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ scale)
        atTop (nhds scale))
  obtain ⟨K, hK, hcoordinates⟩ :=
    factorData.exists_eventually_abs_exceptionalPhysicalCoordinates_le_energyDefect
      hlam hblock completion hcard
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hQ : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ n| ≤ K * X n := by
    simpa only [X] using hcoordinates.mono fun _ hn ↦ hn.2.1
  have hcoefficientQ : (fun n ↦
      (coefficient n - scale) *
        factorData.upperExceptionalPhysicalQ n) =o[atTop] X :=
    isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
      hcoefficientZero hK.le hX hQ
  have hphysical :=
    factorData.upperExceptionalPhysicalTransverse_sub_adapted_isLittleO
      hlam hblock completion hcard (fun _ ↦ 0) hsigma
        ⟨0, Filter.Eventually.of_forall (fun _ ↦ by simp)⟩
  have hqPhysical : (fun n ↦
      factorData.upperExceptionalPhysicalQ n -
        sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n) =o[atTop] X := by
    have hneg := hphysical.const_mul_left (-1 : ℝ)
    apply hneg.congr
    · intro n
      simp only [sixNodeUpperExceptionalAdaptedQ, zero_mul, zero_add]
      ring
    · intro n
      rfl
  have hscaleQPhysical := hqPhysical.const_mul_left scale
  have hadd := hcoefficientQ.add hscaleQPhysical
  apply hadd.congr
  · intro n
    dsimp only [sixNodeUpperExceptionalDynamicCanonicalTransverse,
      coefficient, scale, mu]
    ring
  · intro n
    rfl

/-- Reflected moving-to-fixed transverse comparison. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicCanonicalTransverse_sub_scaledPhysical_isLittleO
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
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    (fun n ↦
      sixNodeLowerExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n -
        sixNodeLowerExceptionalCanonicalTransverseScale
            (orderedCompletionSpectrum hlam completion hcard) (lam external) *
          sixNodeLowerExceptionalPhysicalTransverse
            hlam completion hcard N factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let scale := sixNodeLowerExceptionalCanonicalTransverseScale
    mu (lam external)
  let coefficient := sixNodeLowerExceptionalDynamicCanonicalCoefficient
    mu (lam external) completion.energy rho
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  have hcoefficient : Tendsto coefficient atTop (nhds scale) := by
    simpa only [coefficient, scale, mu] using
      completion.tendsto_lowerExceptionalDynamicCanonicalCoefficient
        hlam hcard hneutral hexternal hrho
  have hcoefficientZero : Tendsto (fun n ↦ coefficient n - scale)
      atTop (nhds 0) := by
    simpa only [sub_self] using hcoefficient.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ scale)
        atTop (nhds scale))
  obtain ⟨K, hK, hcoordinates⟩ :=
    factorData.exists_eventually_abs_exceptionalPhysicalCoordinates_le_energyDefect
      hlam hblock completion hcard
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hQ : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ n| ≤ K * X n := by
    simpa only [X] using hcoordinates.mono fun _ hn ↦ hn.2.2.2
  have hcoefficientQ : (fun n ↦
      (coefficient n - scale) *
        factorData.lowerExceptionalPhysicalQ n) =o[atTop] X :=
    isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
      hcoefficientZero hK.le hX hQ
  have hphysical :=
    factorData.lowerExceptionalPhysicalTransverse_sub_adapted_isLittleO
      hlam hblock completion hcard (fun _ ↦ 0) hrho
        ⟨0, Filter.Eventually.of_forall (fun _ ↦ by simp)⟩
  have hqPhysical : (fun n ↦
      factorData.lowerExceptionalPhysicalQ n -
        sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n) =o[atTop] X := by
    have hneg := hphysical.const_mul_left (-1 : ℝ)
    apply hneg.congr
    · intro n
      simp only [sixNodeLowerExceptionalAdaptedQ, zero_mul, zero_add]
      ring
    · intro n
      rfl
  have hscaleQPhysical := hqPhysical.const_mul_left scale
  have hadd := hcoefficientQ.add hscaleQPhysical
  apply hadd.congr
  · intro n
    dsimp only [sixNodeLowerExceptionalDynamicCanonicalTransverse,
      coefficient, scale, mu]
    ring
  · intro n
    rfl

/-- Upper root-shear residual after retaining the moving quotient
coefficient on the transverse normal. -/
def sixNodeUpperExceptionalDynamicFactorRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let quotient :=
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 4)
  (-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
        completion.energy * quotient) +
    (sixNodeUpperExceptionalCorrection mu (lam external) (rhoReturn n) -
      sixNodeUpperExceptionalCorrection mu (lam external) (rho n)) -
    sixNodeUpperExceptionalDynamicCanonicalTransverse
      hlam completion hcard N factorData external n

/-- Reflected dynamic root-shear residual. -/
def sixNodeLowerExceptionalDynamicFactorRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let quotient :=
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 1)
  (-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
        completion.energy * quotient) +
    (sixNodeLowerExceptionalCorrection mu (lam external) (sigmaReturn n) -
      sixNodeLowerExceptionalCorrection mu (lam external) (sigma n)) -
    sixNodeLowerExceptionalDynamicCanonicalTransverse
      hlam completion hcard N factorData external n

/-- Exact cancellation of the upper physical-`q` summand. The
right side is now only the lower returned-root increment minus its first jet. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicFactorRootShearResidual_eq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
    sixNodeUpperExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n =
      (-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
          completion.energy) *
          (DJ.eval (rho n) / (sigma n - rho n) *
            factorData.upperExceptionalPhysicalA n) +
        (sixNodeUpperExceptionalCorrection mu (lam external) (rhoReturn n) -
          sixNodeUpperExceptionalCorrection mu (lam external) (rho n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  have hquot := factorData.upperExceptionalFactorQuotient_eval_eq_physical
    hlam completion hcard n
  dsimp only at hquot ⊢
  simp only [sixNodeUpperExceptionalDynamicFactorRootShearResidual,
    sixNodeUpperExceptionalDynamicCanonicalTransverse,
    sixNodeUpperExceptionalDynamicCanonicalCoefficient]
  rw [hquot]
  ring

/-- Exact reflected cancellation of the physical-`q` summand. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicFactorRootShearResidual_eq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
    sixNodeLowerExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n =
      (2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
          completion.energy) *
          (DJ.eval (sigma n) / (sigma n - rho n) *
            factorData.lowerExceptionalPhysicalA n) +
        (sixNodeLowerExceptionalCorrection mu (lam external) (sigmaReturn n) -
          sixNodeLowerExceptionalCorrection mu (lam external) (sigma n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  have hquot := factorData.lowerExceptionalFactorQuotient_eval_eq_physical
    hlam completion hcard n
  dsimp only at hquot ⊢
  simp only [sixNodeLowerExceptionalDynamicFactorRootShearResidual,
    sixNodeLowerExceptionalDynamicCanonicalTransverse,
    sixNodeLowerExceptionalDynamicCanonicalCoefficient]
  rw [hquot]
  ring

/-- Exact upper decomposition with the moving transverse kept intact. -/
theorem sixNodeUpperExceptional_exactReturn_sub_dynamicTransverse_sub_dynamicRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    let quotient :=
      ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu 4)
    sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N rho rhoReturn external n -
        sixNodeUpperExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n -
        sixNodeUpperExceptionalDynamicFactorRootShearResidual
          hlam completion hcard factorData external n =
      (-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
          completion.energy) * (dD.eval (mu 4) - quotient) := by
  simp [sixNodeUpperExceptionalExactReturnCorrectedFirstVariation,
    sixNodeUpperExceptionalDynamicFactorRootShearResidual]
  ring

/-- Reflected exact moving-transverse decomposition. -/
theorem sixNodeLowerExceptional_exactReturn_sub_dynamicTransverse_sub_dynamicRootShearResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    let quotient :=
      ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu 1)
    sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N sigma sigmaReturn external n -
        sixNodeLowerExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n -
        sixNodeLowerExceptionalDynamicFactorRootShearResidual
          hlam completion hcard factorData external n =
      (-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
          completion.energy) * (dD.eval (mu 1) - quotient) := by
  simp [sixNodeLowerExceptionalExactReturnCorrectedFirstVariation,
    sixNodeLowerExceptionalDynamicFactorRootShearResidual]
  ring

/-- Common triangle estimate used after the exact dynamic-transverse
decomposition. -/
private theorem exists_eventually_abs_corrected_sub_transverse_le_sq_add_transport
    {corrected transverse residual actual factor quotient X raw : ℕ → ℝ}
    {coefficient : ℝ}
    (hdecomp : ∀ n, corrected n - transverse n =
      residual n + coefficient * (actual n - quotient n))
    (hraw : ∀ n, raw n = |coefficient| * |actual n - factor n|)
    (hresidual : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |residual n| ≤ K * X n ^ 2)
    (hfactor : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |factor n - quotient n| ≤ K * X n ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |corrected n - transverse n| ≤ K * X n ^ 2 + raw n := by
  obtain ⟨Kr, hKr, hresidual⟩ := hresidual
  obtain ⟨Kq, hKq, hfactor⟩ := hfactor
  let K := Kr + |coefficient| * Kq
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hresidual, hfactor] with n hr hq
  rw [hdecomp n]
  calc
    |residual n + coefficient * (actual n - quotient n)| ≤
        |residual n| + |coefficient| *
          (|actual n - factor n| + |factor n - quotient n|) := by
      calc
        _ ≤ |residual n| +
            |coefficient * (actual n - quotient n)| := abs_add_le _ _
        _ = |residual n| + |coefficient| *
            |actual n - quotient n| := by rw [abs_mul]
        _ ≤ |residual n| + |coefficient| *
            (|actual n - factor n| + |factor n - quotient n|) := by
          gcongr
          simpa only [sub_add_sub_cancel] using
            abs_add_le (actual n - factor n) (factor n - quotient n)
    _ ≤ Kr * X n ^ 2 + |coefficient| *
          (|actual n - factor n| + Kq * X n ^ 2) := by gcongr
    _ = K * X n ^ 2 + raw n := by rw [hraw n]; dsimp only [K]; ring

/-- All coefficient-chart and ambient-retraction errors in the upper
canonical first variation are automatic once the dynamic root
first-jet residual is quadratic. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicCanonicalFirstVariation_of_rootFirstJet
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
    (external : iota)
    (hrootFirstJet : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let coefficient :=
      -2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
        completion.energy
    Summable (sixNodeExceptionalCanonicalCoefficientTransportRawError
        hlam completion hcard N 4 coefficient) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N rho rhoReturn external n -
          sixNodeUpperExceptionalDynamicCanonicalTransverse
            hlam completion hcard N factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
            sixNodeExceptionalCanonicalCoefficientTransportRawError
              hlam completion hcard N 4 coefficient n := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
      completion.energy
  let actual : ℕ → ℝ := fun n ↦
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    dD.eval (mu 4)
  let factor : ℕ → ℝ := fun n ↦
    let pFactor := sixNodeCompletionFactorCoefficientPoint
      hlam completion hcard (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (pFactor - pStar).1.1 (pFactor - pStar).1.2
          (pFactor - pStar).2
    dDFactor.eval (mu 4)
  let quotient : ℕ → ℝ := fun n ↦
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 4)
  let corrected := sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
    hlam completion hcard N rho rhoReturn external
  let transverse := sixNodeUpperExceptionalDynamicCanonicalTransverse
    hlam completion hcard N factorData external
  let residual := sixNodeUpperExceptionalDynamicFactorRootShearResidual
    hlam completion hcard factorData external
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let raw := sixNodeExceptionalCanonicalCoefficientTransportRawError
    hlam completion hcard N 4 coefficient
  have hrawSummable : Summable raw := by
    simpa only [raw, coefficient, mu] using
      completion.summable_exceptionalCanonicalCoefficientTransportRawError
        hlam hblock hcard N 4 coefficient
  have hdecomp (n : ℕ) : corrected n - transverse n =
      residual n + coefficient * (actual n - quotient n) := by
    have h :=
      sixNodeUpperExceptional_exactReturn_sub_dynamicTransverse_sub_dynamicRootShearResidual
        hlam completion hcard factorData external n
    dsimp only at h
    dsimp only [corrected, transverse, residual, coefficient, actual,
      quotient, mu]
    linarith
  have hraw (n : ℕ) : raw n =
      |coefficient| * |actual n - factor n| := by
    rfl
  have hfactor : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |factor n - quotient n| ≤ K * X n ^ 2 := by
    obtain ⟨K, hK, hbound⟩ :=
      factorData.eventually_abs_factorFirstVariation_eval_sub_divByMonic_le_energyDefect_sq
        hlam hblock completion hcard (mu 4)
    refine ⟨K, hK.le, ?_⟩
    simpa only [factor, quotient, X, mu] using hbound
  have hbound :=
    exists_eventually_abs_corrected_sub_transverse_le_sq_add_transport
      hdecomp hraw (by simpa only [residual, X] using hrootFirstJet) hfactor
  exact ⟨hrawSummable, by
    simpa only [corrected, transverse, X, raw, coefficient, mu] using hbound⟩

/-- Reflected dynamic first-variation reduction. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicCanonicalFirstVariation_of_rootFirstJet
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
    (external : iota)
    (hrootFirstJet : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let coefficient :=
      -2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
        completion.energy
    Summable (sixNodeExceptionalCanonicalCoefficientTransportRawError
        hlam completion hcard N 1 coefficient) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N sigma sigmaReturn external n -
          sixNodeLowerExceptionalDynamicCanonicalTransverse
            hlam completion hcard N factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
            sixNodeExceptionalCanonicalCoefficientTransportRawError
              hlam completion hcard N 1 coefficient n := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
      completion.energy
  let actual : ℕ → ℝ := fun n ↦
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    dD.eval (mu 1)
  let factor : ℕ → ℝ := fun n ↦
    let pFactor := sixNodeCompletionFactorCoefficientPoint
      hlam completion hcard (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (pFactor - pStar).1.1 (pFactor - pStar).1.2
          (pFactor - pStar).2
    dDFactor.eval (mu 1)
  let quotient : ℕ → ℝ := fun n ↦
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 1)
  let corrected := sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
    hlam completion hcard N sigma sigmaReturn external
  let transverse := sixNodeLowerExceptionalDynamicCanonicalTransverse
    hlam completion hcard N factorData external
  let residual := sixNodeLowerExceptionalDynamicFactorRootShearResidual
    hlam completion hcard factorData external
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let raw := sixNodeExceptionalCanonicalCoefficientTransportRawError
    hlam completion hcard N 1 coefficient
  have hrawSummable : Summable raw := by
    simpa only [raw, coefficient, mu] using
      completion.summable_exceptionalCanonicalCoefficientTransportRawError
        hlam hblock hcard N 1 coefficient
  have hdecomp (n : ℕ) : corrected n - transverse n =
      residual n + coefficient * (actual n - quotient n) := by
    have h :=
      sixNodeLowerExceptional_exactReturn_sub_dynamicTransverse_sub_dynamicRootShearResidual
        hlam completion hcard factorData external n
    dsimp only at h
    dsimp only [corrected, transverse, residual, coefficient, actual,
      quotient, mu]
    linarith
  have hraw (n : ℕ) : raw n =
      |coefficient| * |actual n - factor n| := by
    rfl
  have hfactor : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |factor n - quotient n| ≤ K * X n ^ 2 := by
    obtain ⟨K, hK, hbound⟩ :=
      factorData.eventually_abs_factorFirstVariation_eval_sub_divByMonic_le_energyDefect_sq
        hlam hblock completion hcard (mu 1)
    refine ⟨K, hK.le, ?_⟩
    simpa only [factor, quotient, X, mu] using hbound
  have hbound :=
    exists_eventually_abs_corrected_sub_transverse_le_sq_add_transport
      hdecomp hraw (by simpa only [residual, X] using hrootFirstJet) hfactor
  exact ⟨hrawSummable, by
    simpa only [corrected, transverse, X, raw, coefficient, mu] using hbound⟩

/-- Scale an adapted descent while allowing the canonical transverse to
carry its moving coefficient. -/
def movingScaledExceptionalAdaptedCocycleCertificate
    {defect corrected adapted physical moving dissipation descentError rawError :
      ℕ → ℝ}
    (scale : ℝ) (hscale : 0 ≤ scale)
    (hadaptedZero : Tendsto adapted atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (hdescentError : Summable (fun n ↦ |descentError n|))
    (hdescentErrorNonnegative : ∀ n, 0 ≤ descentError n)
    (hstep : ∀ n, adapted (n + 1) - adapted n ≤
      -dissipation n + descentError n)
    (htail : absoluteTail descentError =o[atTop] defect)
    (hphysical : (fun n ↦ physical n - adapted n) =o[atTop] defect)
    (hmoving : (fun n ↦ moving n - scale * physical n) =o[atTop] defect)
    (hrawError : Summable rawError)
    (hcancellation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |corrected n - moving n| ≤ K * defect n ^ 2 + rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate defect corrected := by
  have hdescentError' : Summable descentError := by
    simpa only [abs_of_nonneg (hdescentErrorNonnegative _)] using
      hdescentError
  have hscaledErrorNonnegative (n : ℕ) :
      0 ≤ scale * descentError n :=
    mul_nonneg hscale (hdescentErrorNonnegative n)
  have hscaledError : Summable (fun n ↦ |scale * descentError n|) := by
    have hsum := hdescentError'.mul_left scale
    simpa only [abs_of_nonneg (hscaledErrorNonnegative _)] using hsum
  have hscaledTail :
      absoluteTail (fun n ↦ scale * descentError n) =o[atTop] defect := by
    have hmul := htail.const_mul_left scale
    apply hmul.congr
    · intro n
      exact (absoluteTail_const_mul_eq hdescentError'
        hdescentErrorNonnegative hscale n).symm
    · intro n
      rfl
  have hscaledPhysical : (fun n ↦
      scale * physical n - scale * adapted n) =o[atTop] defect := by
    have hmul := hphysical.const_mul_left scale
    apply hmul.congr
    · intro n
      ring
    · intro n
      rfl
  have hmovingAdapted : (fun n ↦
      moving n - scale * adapted n) =o[atTop] defect := by
    have hadd := hmoving.add hscaledPhysical
    apply hadd.congr
    · intro n
      ring
    · intro n
      rfl
  exact
    { adapted := fun n ↦ scale * adapted n
      transverse := moving
      dissipation := fun n ↦ scale * dissipation n
      descentError := fun n ↦ scale * descentError n
      rawError := rawError
      adapted_tendsto_zero := by
        simpa only [mul_zero] using
          (tendsto_const_nhds.mul hadaptedZero)
      dissipation_nonnegative := fun n ↦
        mul_nonneg hscale (hdissipation n)
      descentError_summable := hscaledError
      adapted_descent := by
        intro n
        calc
          scale * adapted (n + 1) - scale * adapted n =
              scale * (adapted (n + 1) - adapted n) := by ring
          _ ≤ scale * (-dissipation n + descentError n) :=
            mul_le_mul_of_nonneg_left (hstep n) hscale
          _ = -(scale * dissipation n) + scale * descentError n := by ring
      descentError_absoluteTail_isLittleO := hscaledTail
      transverse_sub_adapted_isLittleO := hmovingAdapted
      rawError_summable := hrawError
      correctedFirstVariation_bound := hcancellation }

/-- Upper certificate whose canonical transverse retains the
moving quotient coefficient. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicAdaptedCocycleCertificate_of_tailCocycle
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
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hq : Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hrawError : Summable rawError)
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N rho external n -
        sixNodeUpperExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
        hlam completion hcard N rho external) := by
  let scale := sixNodeUpperExceptionalCanonicalTransverseScale
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hscale : 0 ≤ scale :=
    (sixNodeUpperExceptionalCanonicalTransverseScale_pos
      (orderedCompletionSpectrum_strictMono hlam completion hcard)
      hexternal).le
  obtain ⟨herror, herrorTail⟩ :=
    factorData.upperExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hsigma hC hepsilon
  apply movingScaledExceptionalAdaptedCocycleCertificate
    scale hscale
    (factorData.upperExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hsigma hq hkappa)
    (factorData.upperExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    herror
  · intro n
    unfold sixNodeUpperExceptionalTailCocycleRemainder
    exact add_nonneg
      (mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (abs_nonneg _)
        (factorData.upperExceptionalTailEnergy_nonnegative
          hlam completion hcard n))
  · exact hstep
  · exact herrorTail
  · exact factorData.upperExceptionalPhysicalTransverse_sub_adapted_isLittleO
      hlam hblock completion hcard kappa hsigma hkappa
  · simpa only [scale] using
      factorData.upperExceptionalDynamicCanonicalTransverse_sub_scaledPhysical_isLittleO
        hlam hblock completion hcard external hneutral hexternal hsigma
  · exact hrawError
  · exact hfirstVariation

/-- Reflected dynamic-transverse certificate. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicAdaptedCocycleCertificate_of_tailCocycle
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
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (kappa epsilon rawError : ℕ → ℝ) (C c : ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hq : Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hrawError : Summable rawError)
    (hfirstVariation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N sigma external n -
        sixNodeLowerExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
        hlam completion hcard N sigma external) := by
  let scale := sixNodeLowerExceptionalCanonicalTransverseScale
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hscale : 0 ≤ scale :=
    (sixNodeLowerExceptionalCanonicalTransverseScale_pos
      (orderedCompletionSpectrum_strictMono hlam completion hcard)
      hexternal).le
  obtain ⟨herror, herrorTail⟩ :=
    factorData.lowerExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hrho hC hepsilon
  apply movingScaledExceptionalAdaptedCocycleCertificate
    scale hscale
    (factorData.lowerExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hrho hq hkappa)
    (factorData.lowerExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    herror
  · intro n
    unfold sixNodeLowerExceptionalTailCocycleRemainder
    exact add_nonneg
      (mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (abs_nonneg _)
        (factorData.lowerExceptionalTailEnergy_nonnegative
          hlam completion hcard n))
  · exact hstep
  · exact herrorTail
  · exact factorData.lowerExceptionalPhysicalTransverse_sub_adapted_isLittleO
      hlam hblock completion hcard kappa hrho hkappa
  · simpa only [scale] using
      factorData.lowerExceptionalDynamicCanonicalTransverse_sub_scaledPhysical_isLittleO
        hlam hblock completion hcard external hneutral hexternal hrho
  · exact hrawError
  · exact hfirstVariation

/-- Direct upper exceptional witness from the descent and
the single dynamic returned-root first-jet estimate. Coefficient transport
and pseudo-orbit root mismatch are inserted as explicit summable errors. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicRootFirstJet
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hrootFirstJet : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
      completion.energy
  let transport := sixNodeExceptionalCanonicalCoefficientTransportRawError
    hlam completion hcard N 4 coefficient
  obtain ⟨htransport, hexact⟩ :=
    factorData.upperExceptionalDynamicCanonicalFirstVariation_of_rootFirstJet
      hlam hblock completion hcard external hrootFirstJet
  let rawError := sixNodeUpperExceptionalCanonicalRawErrorFromExactReturn
    mu (lam external) rho rhoReturn transport
  have hcorrection :=
    factorData.summable_upperExceptionalCorrection_next_sub_return
      hlam completion hcard external hrootRho
  have hrawError : Summable rawError := by
    change Summable (fun n ↦ transport n +
      |sixNodeUpperExceptionalCorrection mu (lam external) (rho (n + 1)) -
        sixNodeUpperExceptionalCorrection mu (lam external) (rhoReturn n)|)
    have ht : Summable transport := by
      simpa only [transport, coefficient, mu] using htransport
    have hcorr : Summable (fun n ↦
        |sixNodeUpperExceptionalCorrection mu (lam external) (rho (n + 1)) -
          sixNodeUpperExceptionalCorrection mu (lam external)
            (rhoReturn n)|) := by
      simpa only [mu] using hcorrection
    exact ht.add hcorr
  have hexact' : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N rho rhoReturn external n -
        1 * sixNodeUpperExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          transport n := by
    simpa [transport, coefficient, mu] using hexact
  have hcurrent := sixNodeUpperExceptionalCanonicalBound_of_exactReturnBound
    hlam completion hcard N rho rhoReturn external 1
      (sixNodeUpperExceptionalDynamicCanonicalTransverse
        hlam completion hcard N factorData external)
      transport hexact'
  let certificate :=
    factorData.upperExceptionalDynamicAdaptedCocycleCertificate_of_tailCocycle
      hlam hblock completion hcard external hneutral hexternal
        kappa epsilon rawError C c hsigma
        (factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
          hlam hblock hnonzero completion hcard)
        hkappa hepsilon hC hc hstep hrawError
        (by simpa only [one_mul, rawError, transport, mu] using hcurrent)
  exact sixNodeUpperExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
    hlam hblock hnonzero completion hcard N rho external hneutral hexternal
      certificate

/-- Direct reflected exceptional witness from cocycle estimate and the dynamic
upper-root first jet. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicRootFirstJet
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hrootFirstJet : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
      completion.energy
  let transport := sixNodeExceptionalCanonicalCoefficientTransportRawError
    hlam completion hcard N 1 coefficient
  obtain ⟨htransport, hexact⟩ :=
    factorData.lowerExceptionalDynamicCanonicalFirstVariation_of_rootFirstJet
      hlam hblock completion hcard external hrootFirstJet
  let rawError := sixNodeLowerExceptionalCanonicalRawErrorFromExactReturn
    mu (lam external) sigma sigmaReturn transport
  have hcorrection :=
    factorData.summable_lowerExceptionalCorrection_next_sub_return
      hlam completion hcard external hrootSigma
  have hrawError : Summable rawError := by
    change Summable (fun n ↦ transport n +
      |sixNodeLowerExceptionalCorrection mu (lam external) (sigma (n + 1)) -
        sixNodeLowerExceptionalCorrection mu (lam external)
          (sigmaReturn n)|)
    have ht : Summable transport := by
      simpa only [transport, coefficient, mu] using htransport
    have hcorr : Summable (fun n ↦
        |sixNodeLowerExceptionalCorrection mu (lam external)
              (sigma (n + 1)) -
          sixNodeLowerExceptionalCorrection mu (lam external)
            (sigmaReturn n)|) := by
      simpa only [mu] using hcorrection
    exact ht.add hcorr
  have hexact' : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N sigma sigmaReturn external n -
        1 * sixNodeLowerExceptionalDynamicCanonicalTransverse
          hlam completion hcard N factorData external n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          transport n := by
    simpa [transport, coefficient, mu] using hexact
  have hcurrent := sixNodeLowerExceptionalCanonicalBound_of_exactReturnBound
    hlam completion hcard N sigma sigmaReturn external 1
      (sixNodeLowerExceptionalDynamicCanonicalTransverse
        hlam completion hcard N factorData external)
      transport hexact'
  let certificate :=
    factorData.lowerExceptionalDynamicAdaptedCocycleCertificate_of_tailCocycle
      hlam hblock completion hcard external hneutral hexternal
        kappa epsilon rawError C c hrho
        (factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
          hlam hblock hnonzero completion hcard)
        hkappa hepsilon hC hc hstep hrawError
        (by simpa only [one_mul, rawError, transport, mu] using hcurrent)
  exact sixNodeLowerExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
    hlam hblock hnonzero completion hcard N sigma external hneutral hexternal
      certificate

/-! ## Reduction of the dynamic shear to the raw returned-root first jet -/

/-- Lower-root first jet on the upper exceptional face.
The factor `(mu 4 - rho) * D_J(rho)` is `-D(rho)` and the physical
coordinate is `a = -U(rho)`, so this is exactly the clean two-block root
derivative `(-2/H) D(rho) U(rho) / (sigma-rho)`. -/
def sixNodeUpperExceptionalDynamicRootIncrementFirstJet
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  (-(2 : ℝ) / completion.energy) *
    ((mu 4 - rho n) * DJ.eval (rho n) / (sigma n - rho n)) *
      factorData.upperExceptionalPhysicalA n

/-- Reflected upper-root first jet. -/
def sixNodeLowerExceptionalDynamicRootIncrementFirstJet
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  (-(2 : ℝ) / completion.energy) *
    ((sigma n - mu 1) * DJ.eval (sigma n) / (sigma n - rho n)) *
      factorData.lowerExceptionalPhysicalA n

/-- The displayed upper-face jet is definitionally the source's full-nodal
clean-return derivative after the two physical sign conventions are
expanded. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicRootIncrementFirstJet_eq_fullNodal
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeUpperExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n =
      ((-(2 : ℝ) / completion.energy) *
          (sixNodeNodalPolynomial
            (orderedCompletionSpectrum hlam completion hcard)).eval (rho n) *
          (factorData.block n).normal0.eval (rho n)) /
        (sigma n - rho n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  have hfactor := sixNodeNodalPolynomial_eq_face_mul 4 mu
  have heval := congrArg (fun P : Polynomial ℝ ↦ P.eval (rho n)) hfactor
  have hD : (sixNodeNodalPolynomial mu).eval (rho n) =
      (rho n - mu 4) * DJ.eval (rho n) := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, DJ] using heval
  rw [sixNodeUpperExceptionalDynamicRootIncrementFirstJet]
  unfold SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA
    SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal
  dsimp only [mu, DJ]
  rw [hD]
  ring

/-- Reflected full-nodal form of the raw first jet. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicRootIncrementFirstJet_eq_fullNodal
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeLowerExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n =
      ((-(2 : ℝ) / completion.energy) *
          (sixNodeNodalPolynomial
            (orderedCompletionSpectrum hlam completion hcard)).eval (sigma n) *
          (factorData.block n).normal0.eval (sigma n)) /
        (rho n - sigma n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  have hfactor := sixNodeNodalPolynomial_eq_face_mul 1 mu
  have heval := congrArg (fun P : Polynomial ℝ ↦ P.eval (sigma n)) hfactor
  have hD : (sixNodeNodalPolynomial mu).eval (sigma n) =
      (sigma n - mu 1) * DJ.eval (sigma n) := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, DJ] using heval
  rw [sixNodeLowerExceptionalDynamicRootIncrementFirstJet]
  unfold SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA
    SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal
  dsimp only [mu, DJ]
  rw [hD]
  have hrs : rho n < sigma n :=
    (factorData.root0 n).2.1.2.trans
      ((orderedCompletionSpectrum_strictMono hlam completion hcard
        (show (2 : Fin 6) < 3 by decide)).trans
          (factorData.root0 n).2.2.1)
  have hgap : sigma n - rho n ≠ 0 := sub_ne_zero.mpr hrs.ne'
  have hgap' : rho n - sigma n ≠ 0 := sub_ne_zero.mpr hrs.ne
  field_simp [hgap, hgap', completion.energy_pos.ne']
  ring

/-- Endpoint-regular coefficient whose lower-root diagonal term is the
upper-exceptional first jet. Unlike the interior principal
coefficient, this expression stays defined when `rho` approaches either
endpoint of its fixed spectral interval. -/
def sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (_factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  (2 * sixNodeLowerNodalGapQuotient mu (rho n)) /
    (completion.energy * (rho n - sigma n))

/-- Reflected endpoint-regular coefficient for the upper labelled root. -/
def sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (_factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  (2 * sixNodeUpperNodalGapQuotient mu (sigma n)) /
    (completion.energy * (sigma n - rho n))

/-- The raw upper-exceptional jet is exactly endpoint gap times the
regularized primary coefficient times the incoming lower normal. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicRootIncrementFirstJet_eq_gap_mul_principal
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeUpperExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n =
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n *
        factorData.lowerIncomingNormal n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  rw [factorData.upperExceptionalDynamicRootIncrementFirstJet_eq_fullNodal
    hlam completion hcard n]
  rw [sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient]
  have hrs : rho n ≠ sigma n := by
    have hlt : rho n < sigma n :=
      (factorData.root0 n).2.1.2.trans
        ((orderedCompletionSpectrum_strictMono hlam completion hcard
          (show (2 : Fin 6) < 3 by decide)).trans
            (factorData.root0 n).2.2.1)
    exact hlt.ne
  unfold sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
  unfold SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal
  dsimp only [mu]
  field_simp [completion.energy_pos.ne', hrs, hrs.symm]
  ring

/-- Reflected exact endpoint-gap factorization of the jet. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicRootIncrementFirstJet_eq_gap_mul_principal
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeLowerExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n =
      sixNodeUpperRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n *
        factorData.upperIncomingNormal n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  rw [factorData.lowerExceptionalDynamicRootIncrementFirstJet_eq_fullNodal
    hlam completion hcard n]
  rw [sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient]
  have hrs : rho n ≠ sigma n := by
    have hlt : rho n < sigma n :=
      (factorData.root0 n).2.1.2.trans
        ((orderedCompletionSpectrum_strictMono hlam completion hcard
          (show (2 : Fin 6) < 3 by decide)).trans
            (factorData.root0 n).2.2.1)
    exact hlt.ne
  unfold sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
  unfold SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal
  dsimp only [mu]
  field_simp [completion.energy_pos.ne', hrs, hrs.symm]
  ring

/-- Scalar form of the only estimate needed after a current/return normal
form is known.  An `O(X)` primary-coefficient tracking rate times an `O(X)`
incoming normal is quadratic; the transverse term is already a bounded
coefficient times the square of the other `O(X)` normal. -/
private theorem exists_eventually_abs_currentReturn_sub_firstJet_le_sq_of_tracking
    {delta jet gap otherGap coefficient principal normal otherNormal cross
      X : ℕ → ℝ}
    {gapBound otherGapBound : ℝ}
    (hgapBound : 0 ≤ gapBound) (hotherGapBound : 0 ≤ otherGapBound)
    (hgap : ∀ n, 0 ≤ gap n ∧ gap n ≤ gapBound)
    (hotherGap : ∀ n, 0 ≤ otherGap n ∧
      otherGap n ≤ otherGapBound)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hnormal : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |normal n| ≤ B * X n ∧ |otherNormal n| ≤ B * X n)
    (hcoefficient : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |coefficient n - principal n| ≤ A * X n)
    (hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |cross n| ≤ C)
    (hdelta : ∀ n, delta n =
      gap n * coefficient n * normal n +
        gap n * otherGap n * otherNormal n ^ 2 * cross n)
    (hjet : ∀ n, jet n = gap n * principal n * normal n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |delta n - jet n| ≤ K * X n ^ 2 := by
  obtain ⟨B, hB, hnormal⟩ := hnormal
  obtain ⟨A, hA, hcoefficient⟩ := hcoefficient
  obtain ⟨C, hC, hcross⟩ := hcross
  let K := gapBound * A * B + gapBound * otherGapBound * B ^ 2 * C
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hX, hnormal, hcoefficient, hcross] with n
      hXn hnormalN hcoefficientN hcrossN
  have hgapN := hgap n
  have hotherGapN := hotherGap n
  have hgapAbs : |gap n| ≤ gapBound := by
    rw [abs_of_nonneg hgapN.1]
    exact hgapN.2
  have hotherGapAbs : |otherGap n| ≤ otherGapBound := by
    rw [abs_of_nonneg hotherGapN.1]
    exact hotherGapN.2
  have hnormalRight : 0 ≤ B * X n := mul_nonneg hB hXn
  have hcoefficientRight : 0 ≤ A * X n := mul_nonneg hA hXn
  have hfirst :
      |gap n * (coefficient n - principal n) * normal n| ≤
        (gapBound * A * B) * X n ^ 2 := by
    simp only [abs_mul]
    calc
      |gap n| * |coefficient n - principal n| * |normal n| ≤
          gapBound * |coefficient n - principal n| * |normal n| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hgapAbs
            (abs_nonneg (coefficient n - principal n)))
          (abs_nonneg (normal n))
      _ ≤ gapBound * (A * X n) * |normal n| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoefficientN hgapBound)
          (abs_nonneg (normal n))
      _ ≤
          gapBound * (A * X n) * (B * X n) := by
        exact mul_le_mul_of_nonneg_left hnormalN.1
          (mul_nonneg hgapBound hcoefficientRight)
      _ = (gapBound * A * B) * X n ^ 2 := by ring
  have hsecond :
      |gap n * otherGap n * otherNormal n ^ 2 * cross n| ≤
        (gapBound * otherGapBound * B ^ 2 * C) * X n ^ 2 := by
    simp only [abs_mul, abs_pow]
    have hotherSq : |otherNormal n| ^ 2 ≤ (B * X n) ^ 2 := by
      exact (sq_le_sq₀ (abs_nonneg _) hnormalRight).2 hnormalN.2
    calc
      |gap n| * |otherGap n| * |otherNormal n| ^ 2 * |cross n| ≤
          gapBound * |otherGap n| * |otherNormal n| ^ 2 * |cross n| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgapAbs
              (abs_nonneg (otherGap n)))
            (sq_nonneg |otherNormal n|))
          (abs_nonneg (cross n))
      _ ≤ gapBound * otherGapBound * |otherNormal n| ^ 2 * |cross n| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hotherGapAbs hgapBound)
            (sq_nonneg |otherNormal n|))
          (abs_nonneg (cross n))
      _ ≤ gapBound * otherGapBound * (B * X n) ^ 2 * |cross n| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hotherSq
            (mul_nonneg hgapBound hotherGapBound))
          (abs_nonneg (cross n))
      _ ≤
          gapBound * otherGapBound * (B * X n) ^ 2 * C := by
        exact mul_le_mul_of_nonneg_left hcrossN
          (mul_nonneg
            (mul_nonneg hgapBound hotherGapBound)
            (sq_nonneg (B * X n)))
      _ = (gapBound * otherGapBound * B ^ 2 * C) * X n ^ 2 := by ring
  rw [hdelta n, hjet n]
  have hrearrange :
      gap n * coefficient n * normal n +
            gap n * otherGap n * otherNormal n ^ 2 * cross n -
          gap n * principal n * normal n =
        gap n * (coefficient n - principal n) * normal n +
          gap n * otherGap n * otherNormal n ^ 2 * cross n := by ring
  rw [hrearrange]
  calc
    _ ≤ |gap n * (coefficient n - principal n) * normal n| +
        |gap n * otherGap n * otherNormal n ^ 2 * cross n| :=
      abs_add_le _ _
    _ ≤ (gapBound * A * B) * X n ^ 2 +
        (gapBound * otherGapBound * B ^ 2 * C) * X n ^ 2 :=
      add_le_add hfirst hsecond
    _ = K * X n ^ 2 := by
      dsimp only [K]
      ring

/-- A quantitative current/return normal form reduces the upper-face
root remainder to one new estimate: the recovered lower
primary coefficient must track its endpoint-regularized source value at
rate `O(X_n)`. All remaining factors are discharged from the completion
energy-defect bounds. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_abs_upperRootIncrement_sub_dynamicFirstJet_le_defect_sq_of_primary_tracking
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
    (hprimary : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientRho n -
          sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
            hlam completion hcard factorData n| ≤
        A * fiveNodeCompletionEnergyDefect completion (N + n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(rhoReturn n - rho n) -
          sixNodeUpperExceptionalDynamicRootIncrementFirstJet
            hlam completion hcard factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let lowerWidth := (mu 2 - mu 1) ^ 2
  let upperWidth := (mu 4 - mu 3) ^ 2
  have hlowerWidth : 0 ≤ lowerWidth := sq_nonneg _
  have hupperWidth : 0 ≤ upperWidth := sq_nonneg _
  have hlowerGap (n : ℕ) :
      0 ≤ sixNodeLowerRootGapWeight mu (rho n) ∧
        sixNodeLowerRootGapWeight mu (rho n) ≤ lowerWidth := by
    have hrho := (factorData.root0 n).2.1
    have hleft : rho n - mu 1 ≤ mu 2 - mu 1 :=
      sub_le_sub_right hrho.2.le (mu 1)
    have hright : mu 2 - rho n ≤ mu 2 - mu 1 :=
      sub_le_sub_left hrho.1.le (mu 2)
    constructor
    · exact (sixNodeLowerRootGapWeight_pos hrho).le
    · unfold sixNodeLowerRootGapWeight
      simpa only [lowerWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hrho.2.le) (sub_nonneg.mpr hord.2.1.le)
  have hupperGap (n : ℕ) :
      0 ≤ sixNodeUpperRootGapWeight mu (sigma n) ∧
        sixNodeUpperRootGapWeight mu (sigma n) ≤ upperWidth := by
    have hsigma := (factorData.root0 n).2.2
    have hleft : sigma n - mu 3 ≤ mu 4 - mu 3 :=
      sub_le_sub_right hsigma.2.le (mu 3)
    have hright : mu 4 - sigma n ≤ mu 4 - mu 3 :=
      sub_le_sub_left hsigma.1.le (mu 4)
    constructor
    · exact (sixNodeUpperRootGapWeight_pos hsigma).le
    · unfold sixNodeUpperRootGapWeight
      simpa only [upperWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hsigma.2.le)
        (sub_nonneg.mpr hord.2.2.2.1.le)
  have hX : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionEnergyDefect completion (N + n) :=
    Filter.Eventually.of_forall fun n ↦ by
      unfold fiveNodeCompletionEnergyDefect
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  obtain ⟨B, hB, hnormal⟩ :=
    factorData.exists_eventually_abs_incomingNormals_le_energyDefect
      hlam hblock completion hcard
  have hnormal' : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |factorData.lowerIncomingNormal n| ≤
          B * fiveNodeCompletionEnergyDefect completion (N + n) ∧
        |factorData.upperIncomingNormal n| ≤
          B * fiveNodeCompletionEnergyDefect completion (N + n) :=
    ⟨B, hB.le, hnormal⟩
  have hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.crossCoeffRho n| ≤ C :=
    ⟨uniform.crossBound, uniform.crossBound_nonneg,
      Filter.Eventually.of_forall uniform.crossCoeffRho_bound⟩
  exact exists_eventually_abs_currentReturn_sub_firstJet_le_sq_of_tracking
    (delta := fun n ↦ rhoReturn n - rho n)
    (jet := fun n ↦
      sixNodeUpperExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n)
    (gap := fun n ↦ sixNodeLowerRootGapWeight mu (rho n))
    (otherGap := fun n ↦ sixNodeUpperRootGapWeight mu (sigma n))
    (coefficient := uniform.normalForm.coefficientRho)
    (principal := fun n ↦
      sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
        hlam completion hcard factorData n)
    (normal := factorData.lowerIncomingNormal)
    (otherNormal := factorData.upperIncomingNormal)
    (cross := uniform.normalForm.crossCoeffRho)
    (X := fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
    hlowerWidth hupperWidth hlowerGap hupperGap hX hnormal' hprimary hcross
    uniform.normalForm.lower_currentToReturn
    (fun n ↦ factorData.upperExceptionalDynamicRootIncrementFirstJet_eq_gap_mul_principal
      hlam completion hcard n)

/-- Reflected reduction of the upper-root remainder to an `O(X)`
primary-coefficient tracking estimate. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_abs_lowerRootIncrement_sub_dynamicFirstJet_le_defect_sq_of_primary_tracking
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
    (hprimary : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientSigma n -
          sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
            hlam completion hcard factorData n| ≤
        A * fiveNodeCompletionEnergyDefect completion (N + n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(sigmaReturn n - sigma n) -
          sixNodeLowerExceptionalDynamicRootIncrementFirstJet
            hlam completion hcard factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let lowerWidth := (mu 2 - mu 1) ^ 2
  let upperWidth := (mu 4 - mu 3) ^ 2
  have hlowerWidth : 0 ≤ lowerWidth := sq_nonneg _
  have hupperWidth : 0 ≤ upperWidth := sq_nonneg _
  have hlowerGap (n : ℕ) :
      0 ≤ sixNodeLowerRootGapWeight mu (rho n) ∧
        sixNodeLowerRootGapWeight mu (rho n) ≤ lowerWidth := by
    have hrho := (factorData.root0 n).2.1
    have hleft : rho n - mu 1 ≤ mu 2 - mu 1 :=
      sub_le_sub_right hrho.2.le (mu 1)
    have hright : mu 2 - rho n ≤ mu 2 - mu 1 :=
      sub_le_sub_left hrho.1.le (mu 2)
    constructor
    · exact (sixNodeLowerRootGapWeight_pos hrho).le
    · unfold sixNodeLowerRootGapWeight
      simpa only [lowerWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hrho.2.le) (sub_nonneg.mpr hord.2.1.le)
  have hupperGap (n : ℕ) :
      0 ≤ sixNodeUpperRootGapWeight mu (sigma n) ∧
        sixNodeUpperRootGapWeight mu (sigma n) ≤ upperWidth := by
    have hsigma := (factorData.root0 n).2.2
    have hleft : sigma n - mu 3 ≤ mu 4 - mu 3 :=
      sub_le_sub_right hsigma.2.le (mu 3)
    have hright : mu 4 - sigma n ≤ mu 4 - mu 3 :=
      sub_le_sub_left hsigma.1.le (mu 4)
    constructor
    · exact (sixNodeUpperRootGapWeight_pos hsigma).le
    · unfold sixNodeUpperRootGapWeight
      simpa only [upperWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hsigma.2.le)
        (sub_nonneg.mpr hord.2.2.2.1.le)
  have hX : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionEnergyDefect completion (N + n) :=
    Filter.Eventually.of_forall fun n ↦ by
      unfold fiveNodeCompletionEnergyDefect
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  obtain ⟨B, hB, hnormal⟩ :=
    factorData.exists_eventually_abs_incomingNormals_le_energyDefect
      hlam hblock completion hcard
  have hnormal' : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |factorData.upperIncomingNormal n| ≤
          B * fiveNodeCompletionEnergyDefect completion (N + n) ∧
        |factorData.lowerIncomingNormal n| ≤
          B * fiveNodeCompletionEnergyDefect completion (N + n) :=
    ⟨B, hB.le, hnormal.mono fun _ hn ↦ ⟨hn.2, hn.1⟩⟩
  have hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.crossCoeffSigma n| ≤ C :=
    ⟨uniform.crossBound, uniform.crossBound_nonneg,
      Filter.Eventually.of_forall uniform.crossCoeffSigma_bound⟩
  exact exists_eventually_abs_currentReturn_sub_firstJet_le_sq_of_tracking
    (delta := fun n ↦ sigmaReturn n - sigma n)
    (jet := fun n ↦
      sixNodeLowerExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n)
    (gap := fun n ↦ sixNodeUpperRootGapWeight mu (sigma n))
    (otherGap := fun n ↦ sixNodeLowerRootGapWeight mu (rho n))
    (coefficient := uniform.normalForm.coefficientSigma)
    (principal := fun n ↦
      sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
        hlam completion hcard factorData n)
    (normal := factorData.upperIncomingNormal)
    (otherNormal := factorData.lowerIncomingNormal)
    (cross := uniform.normalForm.crossCoeffSigma)
    (X := fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
    hupperWidth hlowerWidth hupperGap hlowerGap hX hnormal' hprimary hcross
    uniform.normalForm.upper_currentToReturn
    (fun n ↦ factorData.lowerExceptionalDynamicRootIncrementFirstJet_eq_gap_mul_principal
      hlam completion hcard n)

/-! ## First-jet tracking at the continuity rate

The radial allowance in only needs the corrected transverse error to
be `o(X_n)`. Thus the primary coefficient need not track its source value
at the stronger `O(X_n)` rate used above: ordinary convergence of the
coefficient is enough, because it multiplies an incoming normal which is
already `O(X_n)`. The squared transverse-normal term is automatically
`o(X_n)` since `X_n → 0`. -/

/-- Scalar continuity-rate version of the current/return first-jet
estimate. -/
private theorem isLittleO_currentReturn_sub_firstJet_of_tracking_tendsto
    {delta jet gap otherGap coefficient principal normal otherNormal cross
      X : ℕ → ℝ}
    {gapBound otherGapBound : ℝ}
    (hgapBound : 0 ≤ gapBound) (hotherGapBound : 0 ≤ otherGapBound)
    (hgap : ∀ n, 0 ≤ gap n ∧ gap n ≤ gapBound)
    (hotherGap : ∀ n, 0 ≤ otherGap n ∧
      otherGap n ≤ otherGapBound)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXzero : Tendsto X atTop (nhds 0))
    (hnormal : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |normal n| ≤ B * X n ∧ |otherNormal n| ≤ B * X n)
    (hcoefficient : Tendsto (fun n ↦ coefficient n - principal n)
      atTop (nhds 0))
    (hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |cross n| ≤ C)
    (hdelta : ∀ n, delta n =
      gap n * coefficient n * normal n +
        gap n * otherGap n * otherNormal n ^ 2 * cross n)
    (hjet : ∀ n, jet n = gap n * principal n * normal n) :
    (fun n ↦ delta n - jet n) =o[atTop] X := by
  obtain ⟨B, hB, hnormal⟩ := hnormal
  obtain ⟨C, hC, hcross⟩ := hcross
  have hnormalO : normal =O[atTop] X := by
    apply IsBigO.of_bound B
    filter_upwards [hX, hnormal] with n hXn hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg hXn] using hn.1
  have hotherNormalO : otherNormal =O[atTop] X := by
    apply IsBigO.of_bound B
    filter_upwards [hX, hnormal] with n hXn hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg hXn] using hn.2
  have hgapO : gap =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound gapBound
    apply Filter.Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hgap n).1,
      abs_of_nonneg zero_le_one, mul_one]
    exact (hgap n).2
  have hotherGapO : otherGap =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound otherGapBound
    apply Filter.Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hotherGap n).1, abs_of_nonneg zero_le_one, mul_one]
    exact (hotherGap n).2
  have hcrossO : cross =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound C
    filter_upwards [hcross] with n hn
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using hn
  have hcoefficientNormal : (fun n ↦
      (coefficient n - principal n) * normal n) =o[atTop] X :=
    isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
      hcoefficient hB hX (hnormal.mono fun _ hn ↦ hn.1)
  have hfirst : (fun n ↦
      gap n * (coefficient n - principal n) * normal n) =o[atTop] X := by
    have hmul := hgapO.mul_isLittleO hcoefficientNormal
    simpa only [one_mul, mul_assoc] using hmul
  have hsecondO : (fun n ↦
      gap n * otherGap n * otherNormal n ^ 2 * cross n) =O[atTop]
        (fun n ↦ X n ^ 2) := by
    have hmul := ((hgapO.mul hotherGapO).mul (hotherNormalO.pow 2)).mul hcrossO
    simpa only [one_mul, mul_one, mul_assoc] using hmul
  have hXsq : (fun n ↦ X n ^ 2) =o[atTop] X := by
    apply IsLittleO.of_bound
    intro epsilon hepsilon
    have hXabs : Tendsto (fun n ↦ |X n|) atTop (nhds 0) := by
      simpa using hXzero.abs
    have hXsmall : ∀ᶠ n in atTop, |X n| ≤ epsilon :=
      (hXabs.eventually (eventually_lt_nhds hepsilon)).mono
        fun _ hn ↦ hn.le
    filter_upwards [hX, hXsmall] with n hXn hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg hXn]
    calc
      X n ^ 2 = X n * X n := by ring
      _ ≤ epsilon * X n :=
        mul_le_mul_of_nonneg_right (by simpa [abs_of_nonneg hXn] using hn) hXn
  have hsecond : (fun n ↦
      gap n * otherGap n * otherNormal n ^ 2 * cross n) =o[atTop] X :=
    hsecondO.trans_isLittleO hXsq
  have hadd := hfirst.add hsecond
  apply hadd.congr
  · intro n
    rw [hdelta n, hjet n]
    ring
  · intro n
    rfl

/-- Upper first-jet remainder from convergence, with no prescribed
rate, of the sampled primary coefficient to the endpoint-regular source
coefficient. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperRootIncrement_sub_dynamicFirstJet_isLittleO_of_primary_tendsto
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
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    (fun n ↦ (rhoReturn n - rho n) -
        sixNodeUpperExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let lowerWidth := (mu 2 - mu 1) ^ 2
  let upperWidth := (mu 4 - mu 3) ^ 2
  have hlowerGap (n : ℕ) :
      0 ≤ sixNodeLowerRootGapWeight mu (rho n) ∧
        sixNodeLowerRootGapWeight mu (rho n) ≤ lowerWidth := by
    have hrho := (factorData.root0 n).2.1
    have hleft : rho n - mu 1 ≤ mu 2 - mu 1 :=
      sub_le_sub_right hrho.2.le (mu 1)
    have hright : mu 2 - rho n ≤ mu 2 - mu 1 :=
      sub_le_sub_left hrho.1.le (mu 2)
    constructor
    · exact (sixNodeLowerRootGapWeight_pos hrho).le
    · unfold sixNodeLowerRootGapWeight
      simpa only [lowerWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hrho.2.le) (sub_nonneg.mpr hord.2.1.le)
  have hupperGap (n : ℕ) :
      0 ≤ sixNodeUpperRootGapWeight mu (sigma n) ∧
        sixNodeUpperRootGapWeight mu (sigma n) ≤ upperWidth := by
    have hsigma := (factorData.root0 n).2.2
    have hleft : sigma n - mu 3 ≤ mu 4 - mu 3 :=
      sub_le_sub_right hsigma.2.le (mu 3)
    have hright : mu 4 - sigma n ≤ mu 4 - mu 3 :=
      sub_le_sub_left hsigma.1.le (mu 4)
    constructor
    · exact (sixNodeUpperRootGapWeight_pos hsigma).le
    · unfold sixNodeUpperRootGapWeight
      simpa only [upperWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hsigma.2.le)
        (sub_nonneg.mpr hord.2.2.2.1.le)
  have hX : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionEnergyDefect completion (N + n) :=
    Filter.Eventually.of_forall fun n ↦ by
      unfold fiveNodeCompletionEnergyDefect
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hXzero : Tendsto
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      atTop (nhds 0) := by
    have heven : Tendsto
        (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds completion.energy) :=
      completion.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hshift := heven.comp (tendsto_add_atTop_nat N)
    have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
        atTop (nhds completion.energy) := tendsto_const_nhds
    simpa [fiveNodeCompletionEnergyDefect, Nat.add_comm] using
      hconst.sub hshift
  obtain ⟨B, hB, hnormal⟩ :=
    factorData.exists_eventually_abs_incomingNormals_le_energyDefect
      hlam hblock completion hcard
  have hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.crossCoeffRho n| ≤ C :=
    ⟨uniform.crossBound, uniform.crossBound_nonneg,
      Filter.Eventually.of_forall uniform.crossCoeffRho_bound⟩
  exact isLittleO_currentReturn_sub_firstJet_of_tracking_tendsto
    (delta := fun n ↦ rhoReturn n - rho n)
    (jet := fun n ↦ sixNodeUpperExceptionalDynamicRootIncrementFirstJet
      hlam completion hcard factorData n)
    (gap := fun n ↦ sixNodeLowerRootGapWeight mu (rho n))
    (otherGap := fun n ↦ sixNodeUpperRootGapWeight mu (sigma n))
    (coefficient := uniform.normalForm.coefficientRho)
    (principal := fun n ↦
      sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
        hlam completion hcard factorData n)
    (normal := factorData.lowerIncomingNormal)
    (otherNormal := factorData.upperIncomingNormal)
    (cross := uniform.normalForm.crossCoeffRho)
    (X := fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
    (sq_nonneg _) (sq_nonneg _) hlowerGap hupperGap hX hXzero
    ⟨B, hB.le, hnormal⟩ hprimary hcross
    uniform.normalForm.lower_currentToReturn
    (fun n ↦ factorData.upperExceptionalDynamicRootIncrementFirstJet_eq_gap_mul_principal
      hlam completion hcard n)

/-- Reflected continuity-rate first-jet remainder. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerRootIncrement_sub_dynamicFirstJet_isLittleO_of_primary_tendsto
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
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    (fun n ↦ (sigmaReturn n - sigma n) -
        sixNodeLowerExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let lowerWidth := (mu 2 - mu 1) ^ 2
  let upperWidth := (mu 4 - mu 3) ^ 2
  have hlowerGap (n : ℕ) :
      0 ≤ sixNodeLowerRootGapWeight mu (rho n) ∧
        sixNodeLowerRootGapWeight mu (rho n) ≤ lowerWidth := by
    have hrho := (factorData.root0 n).2.1
    have hleft : rho n - mu 1 ≤ mu 2 - mu 1 :=
      sub_le_sub_right hrho.2.le (mu 1)
    have hright : mu 2 - rho n ≤ mu 2 - mu 1 :=
      sub_le_sub_left hrho.1.le (mu 2)
    constructor
    · exact (sixNodeLowerRootGapWeight_pos hrho).le
    · unfold sixNodeLowerRootGapWeight
      simpa only [lowerWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hrho.2.le) (sub_nonneg.mpr hord.2.1.le)
  have hupperGap (n : ℕ) :
      0 ≤ sixNodeUpperRootGapWeight mu (sigma n) ∧
        sixNodeUpperRootGapWeight mu (sigma n) ≤ upperWidth := by
    have hsigma := (factorData.root0 n).2.2
    have hleft : sigma n - mu 3 ≤ mu 4 - mu 3 :=
      sub_le_sub_right hsigma.2.le (mu 3)
    have hright : mu 4 - sigma n ≤ mu 4 - mu 3 :=
      sub_le_sub_left hsigma.1.le (mu 4)
    constructor
    · exact (sixNodeUpperRootGapWeight_pos hsigma).le
    · unfold sixNodeUpperRootGapWeight
      simpa only [upperWidth, pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hsigma.2.le)
        (sub_nonneg.mpr hord.2.2.2.1.le)
  have hX : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionEnergyDefect completion (N + n) :=
    Filter.Eventually.of_forall fun n ↦ by
      unfold fiveNodeCompletionEnergyDefect
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hXzero : Tendsto
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      atTop (nhds 0) := by
    have heven : Tendsto
        (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds completion.energy) :=
      completion.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hshift := heven.comp (tendsto_add_atTop_nat N)
    have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
        atTop (nhds completion.energy) := tendsto_const_nhds
    simpa [fiveNodeCompletionEnergyDefect, Nat.add_comm] using
      hconst.sub hshift
  obtain ⟨B, hB, hnormal⟩ :=
    factorData.exists_eventually_abs_incomingNormals_le_energyDefect
      hlam hblock completion hcard
  have hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.crossCoeffSigma n| ≤ C :=
    ⟨uniform.crossBound, uniform.crossBound_nonneg,
      Filter.Eventually.of_forall uniform.crossCoeffSigma_bound⟩
  exact isLittleO_currentReturn_sub_firstJet_of_tracking_tendsto
    (delta := fun n ↦ sigmaReturn n - sigma n)
    (jet := fun n ↦ sixNodeLowerExceptionalDynamicRootIncrementFirstJet
      hlam completion hcard factorData n)
    (gap := fun n ↦ sixNodeUpperRootGapWeight mu (sigma n))
    (otherGap := fun n ↦ sixNodeLowerRootGapWeight mu (rho n))
    (coefficient := uniform.normalForm.coefficientSigma)
    (principal := fun n ↦
      sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
        hlam completion hcard factorData n)
    (normal := factorData.upperIncomingNormal)
    (otherNormal := factorData.lowerIncomingNormal)
    (cross := uniform.normalForm.crossCoeffSigma)
    (X := fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
    (sq_nonneg _) (sq_nonneg _) hupperGap hlowerGap hX hXzero
    ⟨B, hB.le, hnormal.mono fun _ hn ↦ ⟨hn.2, hn.1⟩⟩ hprimary hcross
    uniform.normalForm.upper_currentToReturn
    (fun n ↦ factorData.lowerExceptionalDynamicRootIncrementFirstJet_eq_gap_mul_principal
      hlam completion hcard n)

/-- A quadratic error around an `O(X)` first jet makes the actual increment
itself `O(X)`. -/
private theorem exists_eventually_abs_increment_le_defect_of_firstJet
    {delta jet X : ℕ → ℝ}
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXzero : Tendsto X atTop (nhds 0))
    (hjet : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |jet n| ≤ B * X n)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |delta n - jet n| ≤ K * X n ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |delta n| ≤ C * X n := by
  obtain ⟨B, hB, hjet⟩ := hjet
  obtain ⟨K, hK, hfirst⟩ := hfirst
  have hXsmall : ∀ᶠ n in atTop, X n ≤ 1 :=
    (hXzero.eventually (eventually_lt_nhds zero_lt_one)).mono
      fun _ hn ↦ hn.le
  refine ⟨K + B, add_nonneg hK hB, ?_⟩
  filter_upwards [hX, hXsmall, hjet, hfirst] with n hXn hXsmalln hj hf
  have hsq : X n ^ 2 ≤ X n := by nlinarith
  calc
    |delta n| = |(delta n - jet n) + jet n| := by ring_nf
    _ ≤ |delta n - jet n| + |jet n| := abs_add_le _ _
    _ ≤ K * X n ^ 2 + B * X n := add_le_add hf hj
    _ ≤ K * X n + B * X n :=
      add_le_add (mul_le_mul_of_nonneg_left hsq hK) le_rfl
    _ = (K + B) * X n := by ring

/-- The right-gap logarithmic correction turns a raw quadratic increment
first jet into a quadratic corrected shear. -/
private theorem exists_eventually_abs_rightGapLogCorrection_add_jet_le_sq
    {theta thetaPlus jet X : ℕ → ℝ}
    {ell r alpha beta : ℝ}
    (htheta : ∀ n, theta n ∈ Icc ell r)
    (hthetaPlus : ∀ n, thetaPlus n ∈ Icc ell r)
    (hralpha : r < alpha)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXzero : Tendsto X atTop (nhds 0))
    (hincrement : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |thetaPlus n - theta n| ≤ B * X n)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(thetaPlus n - theta n) - jet n| ≤ K * X n ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) +
        beta * jet n / (alpha - theta n)| ≤ K * X n ^ 2 := by
  obtain ⟨B, hB, hincrement⟩ := hincrement
  obtain ⟨Kr, hKr, hfirst⟩ := hfirst
  let gap := alpha - r
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hincrementZero : Tendsto
      (fun n ↦ thetaPlus n - theta n) atTop (nhds 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun n ↦ abs_nonneg _)
      hincrement
    simpa using (tendsto_const_nhds.mul hXzero :
      Tendsto (fun n ↦ B * X n) atTop (nhds (B * 0)))
  have hstep : ∀ᶠ n in atTop,
      |thetaPlus n - theta n| ≤ gap / 2 := by
    have hpos : 0 < gap / 2 := div_pos hgap (by norm_num)
    have ht : Tendsto (fun n ↦ |thetaPlus n - theta n|)
        atTop (nhds 0) := by simpa using hincrementZero.abs
    exact (ht.eventually (eventually_lt_nhds hpos)).mono fun _ hn ↦ hn.le
  let Klog := 2 * |beta| * (B / gap) ^ 2
  let Kfirst := |beta| * Kr / gap
  let K := Klog + Kfirst
  have hK : 0 ≤ K := by
    dsimp only [K, Klog, Kfirst]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hX, hincrement, hfirst, hstep] with n hXn hd hf hs
  let d := thetaPlus n - theta n
  have hlog := fiveNode_distinctGapLog_remainder_right
    (theta := theta n) (thetaPlus := thetaPlus n) (beta := beta)
    (htheta n) (hthetaPlus n) hralpha (by simpa only [d, gap] using hs)
  have hden : gap ≤ alpha - theta n := by
    dsimp only [gap]
    linarith [(htheta n).2]
  have hdenPos : 0 < alpha - theta n := hgap.trans_le hden
  have hdDiv : |d / gap| ≤ (B / gap) * X n := by
    rw [abs_div, abs_of_pos hgap]
    calc
      |d| / gap ≤ (B * X n) / gap :=
        div_le_div_of_nonneg_right (by simpa only [d] using hd) hgap.le
      _ = (B / gap) * X n := by ring
  have hright : 0 ≤ (B / gap) * X n :=
    mul_nonneg (div_nonneg hB hgap.le) hXn
  have hsq : (d / gap) ^ 2 ≤ ((B / gap) * X n) ^ 2 := by
    have hsquare := (sq_le_sq₀ (abs_nonneg (d / gap)) hright).2 hdDiv
    simpa only [sq_abs] using hsquare
  have hlog' :
      |beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) -
        (-beta * d / (alpha - theta n))| ≤ Klog * X n ^ 2 := by
    calc
      _ ≤ 2 * |beta| * (d / gap) ^ 2 := by
        simpa only [d, gap] using hlog
      _ ≤ 2 * |beta| * ((B / gap) * X n) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (by norm_num) (abs_nonneg beta))
      _ = Klog * X n ^ 2 := by
        dsimp only [Klog]
        ring
  have hfirst' : |jet n - d| ≤ Kr * X n ^ 2 := by
    simpa only [d, abs_sub_comm] using hf
  have hlinear :
      |beta * (jet n - d) / (alpha - theta n)| ≤
        Kfirst * X n ^ 2 := by
    calc
      _ = (|beta| * |jet n - d|) / (alpha - theta n) := by
        rw [abs_div, abs_mul, abs_of_pos hdenPos]
      _ ≤ (|beta| * (Kr * X n ^ 2)) / (alpha - theta n) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfirst' (abs_nonneg beta))
          hdenPos.le
      _ ≤ (|beta| * (Kr * X n ^ 2)) / gap :=
        div_le_div_of_nonneg_left
          (mul_nonneg (abs_nonneg beta)
            (mul_nonneg hKr (sq_nonneg (X n)))) hgap hden
      _ = Kfirst * X n ^ 2 := by
        dsimp only [Kfirst]
        ring
  have hdecomp :
      beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) +
          beta * jet n / (alpha - theta n) =
        (beta * (Real.log |alpha - thetaPlus n| -
            Real.log |alpha - theta n|) -
          (-beta * d / (alpha - theta n))) +
        beta * (jet n - d) / (alpha - theta n) := by ring
  rw [hdecomp]
  calc
    _ ≤
        |beta * (Real.log |alpha - thetaPlus n| -
            Real.log |alpha - theta n|) -
          (-beta * d / (alpha - theta n))| +
        |beta * (jet n - d) / (alpha - theta n)| := abs_add_le _ _
    _ ≤ Klog * X n ^ 2 + Kfirst * X n ^ 2 :=
      add_le_add hlog' hlinear
    _ = K * X n ^ 2 := by dsimp only [K]; ring

/-- Reflected left-gap logarithmic correction. -/
private theorem exists_eventually_abs_leftGapLogCorrection_sub_jet_le_sq
    {theta thetaPlus jet X : ℕ → ℝ}
    {ell r alpha beta : ℝ}
    (htheta : ∀ n, theta n ∈ Icc ell r)
    (hthetaPlus : ∀ n, thetaPlus n ∈ Icc ell r)
    (halphaell : alpha < ell)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXzero : Tendsto X atTop (nhds 0))
    (hincrement : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |thetaPlus n - theta n| ≤ B * X n)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(thetaPlus n - theta n) - jet n| ≤ K * X n ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) -
        beta * jet n / (theta n - alpha)| ≤ K * X n ^ 2 := by
  obtain ⟨B, hB, hincrement⟩ := hincrement
  obtain ⟨Kr, hKr, hfirst⟩ := hfirst
  let gap := ell - alpha
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hincrementZero : Tendsto
      (fun n ↦ thetaPlus n - theta n) atTop (nhds 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun n ↦ abs_nonneg _)
      hincrement
    simpa using (tendsto_const_nhds.mul hXzero :
      Tendsto (fun n ↦ B * X n) atTop (nhds (B * 0)))
  have hstep : ∀ᶠ n in atTop,
      |thetaPlus n - theta n| ≤ gap / 2 := by
    have hpos : 0 < gap / 2 := div_pos hgap (by norm_num)
    have ht : Tendsto (fun n ↦ |thetaPlus n - theta n|)
        atTop (nhds 0) := by simpa using hincrementZero.abs
    exact (ht.eventually (eventually_lt_nhds hpos)).mono fun _ hn ↦ hn.le
  let Klog := 2 * |beta| * (B / gap) ^ 2
  let Kfirst := |beta| * Kr / gap
  let K := Klog + Kfirst
  have hK : 0 ≤ K := by
    dsimp only [K, Klog, Kfirst]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hX, hincrement, hfirst, hstep] with n hXn hd hf hs
  let d := thetaPlus n - theta n
  have hlog := fiveNode_distinctGapLog_remainder_left
    (theta := theta n) (thetaPlus := thetaPlus n) (beta := beta)
    (htheta n) (hthetaPlus n) halphaell (by simpa only [d, gap] using hs)
  have hden : gap ≤ theta n - alpha := by
    dsimp only [gap]
    linarith [(htheta n).1]
  have hdenPos : 0 < theta n - alpha := hgap.trans_le hden
  have hdDiv : |d / gap| ≤ (B / gap) * X n := by
    rw [abs_div, abs_of_pos hgap]
    calc
      |d| / gap ≤ (B * X n) / gap :=
        div_le_div_of_nonneg_right (by simpa only [d] using hd) hgap.le
      _ = (B / gap) * X n := by ring
  have hright : 0 ≤ (B / gap) * X n :=
    mul_nonneg (div_nonneg hB hgap.le) hXn
  have hsq : (d / gap) ^ 2 ≤ ((B / gap) * X n) ^ 2 := by
    have hsquare := (sq_le_sq₀ (abs_nonneg (d / gap)) hright).2 hdDiv
    simpa only [sq_abs] using hsquare
  have hlog' :
      |beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) -
        (beta * d / (theta n - alpha))| ≤ Klog * X n ^ 2 := by
    calc
      _ ≤ 2 * |beta| * (d / gap) ^ 2 := by
        simpa only [d, gap] using hlog
      _ ≤ 2 * |beta| * ((B / gap) * X n) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (by norm_num) (abs_nonneg beta))
      _ = Klog * X n ^ 2 := by
        dsimp only [Klog]
        ring
  have hfirst' : |d - jet n| ≤ Kr * X n ^ 2 := by
    simpa only [d] using hf
  have hlinear :
      |beta * (d - jet n) / (theta n - alpha)| ≤
        Kfirst * X n ^ 2 := by
    calc
      _ = (|beta| * |d - jet n|) / (theta n - alpha) := by
        rw [abs_div, abs_mul, abs_of_pos hdenPos]
      _ ≤ (|beta| * (Kr * X n ^ 2)) / (theta n - alpha) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfirst' (abs_nonneg beta))
          hdenPos.le
      _ ≤ (|beta| * (Kr * X n ^ 2)) / gap :=
        div_le_div_of_nonneg_left
          (mul_nonneg (abs_nonneg beta)
            (mul_nonneg hKr (sq_nonneg (X n)))) hgap hden
      _ = Kfirst * X n ^ 2 := by
        dsimp only [Kfirst]
        ring
  have hdecomp :
      beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) -
          beta * jet n / (theta n - alpha) =
        (beta * (Real.log |alpha - thetaPlus n| -
            Real.log |alpha - theta n|) -
          beta * d / (theta n - alpha)) +
        beta * (d - jet n) / (theta n - alpha) := by ring
  rw [hdecomp]
  calc
    _ ≤
        |beta * (Real.log |alpha - thetaPlus n| -
            Real.log |alpha - theta n|) -
          beta * d / (theta n - alpha)| +
        |beta * (d - jet n) / (theta n - alpha)| := abs_add_le _ _
    _ ≤ Klog * X n ^ 2 + Kfirst * X n ^ 2 :=
      add_le_add hlog' hlinear
    _ = K * X n ^ 2 := by dsimp only [K]; ring

/-! ### Continuity-rate logarithmic root correction -/

/-- If a nonnegative scalar tends to zero, its square is little-oh of the
scalar. -/
private theorem sq_isLittleO_of_tendsto_zero_of_eventually_nonnegative
    {X : ℕ → ℝ} (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXzero : Tendsto X atTop (nhds 0)) :
    (fun n ↦ X n ^ 2) =o[atTop] X := by
  apply IsLittleO.of_bound
  intro epsilon hepsilon
  have hXabs : Tendsto (fun n ↦ |X n|) atTop (nhds 0) := by
    simpa using hXzero.abs
  have hXsmall : ∀ᶠ n in atTop, |X n| ≤ epsilon :=
    (hXabs.eventually (eventually_lt_nhds hepsilon)).mono
      fun _ hn ↦ hn.le
  filter_upwards [hX, hXsmall] with n hXn hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg hXn]
  calc
    X n ^ 2 = X n * X n := by ring
    _ ≤ epsilon * X n :=
      mul_le_mul_of_nonneg_right
        (by simpa [abs_of_nonneg hXn] using hn) hXn

/-- The right-gap logarithmic correction preserves an `o(X)` first-jet
remainder when the full increment is `O(X)`. -/
private theorem rightGapLogCorrection_add_jet_isLittleO
    {theta thetaPlus jet X : ℕ → ℝ}
    {ell r alpha beta : ℝ}
    (htheta : ∀ n, theta n ∈ Icc ell r)
    (hthetaPlus : ∀ n, thetaPlus n ∈ Icc ell r)
    (hralpha : r < alpha)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXzero : Tendsto X atTop (nhds 0))
    (hincrement : (fun n ↦ thetaPlus n - theta n) =O[atTop] X)
    (hfirst : (fun n ↦ (thetaPlus n - theta n) - jet n) =o[atTop] X) :
    (fun n ↦ beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) +
        beta * jet n / (alpha - theta n)) =o[atTop] X := by
  let d : ℕ → ℝ := fun n ↦ thetaPlus n - theta n
  let gap := alpha - r
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hdZero : Tendsto d atTop (nhds 0) := by
    have hXlittle : X =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 hXzero
    have hdO : d =O[atTop] X := by simpa only [d] using hincrement
    exact (isLittleO_one_iff ℝ).1 (hdO.trans_isLittleO hXlittle)
  have hstep : ∀ᶠ n in atTop, |d n| ≤ gap / 2 := by
    have hpos : 0 < gap / 2 := div_pos hgap (by norm_num)
    have ht : Tendsto (fun n ↦ |d n|) atTop (nhds 0) := by
      simpa using hdZero.abs
    exact (ht.eventually (eventually_lt_nhds hpos)).mono fun _ hn ↦ hn.le
  obtain ⟨B, hB, hBwith⟩ := hincrement.exists_pos
  have hbound := hBwith.bound
  let nonlinear : ℕ → ℝ := fun n ↦
    beta * (Real.log |alpha - thetaPlus n| -
      Real.log |alpha - theta n|) -
        (-beta * d n / (alpha - theta n))
  let K := 2 * |beta| * (B / gap) ^ 2
  have hKO : nonlinear =O[atTop] (fun n ↦ X n ^ 2) := by
    apply IsBigO.of_bound K
    filter_upwards [hX, hstep, hbound] with n hXn hstepN hboundN
    have hd : |d n| ≤ B * X n := by
      simpa only [d, Real.norm_eq_abs, abs_of_nonneg hXn] using hboundN
    have hlog := fiveNode_distinctGapLog_remainder_right
      (theta := theta n) (thetaPlus := thetaPlus n) (beta := beta)
      (htheta n) (hthetaPlus n) hralpha
      (by simpa only [gap] using hstepN)
    have hdDiv : |d n / gap| ≤ (B / gap) * X n := by
      rw [abs_div, abs_of_pos hgap]
      calc
        |d n| / gap ≤ (B * X n) / gap :=
          div_le_div_of_nonneg_right hd hgap.le
        _ = (B / gap) * X n := by ring
    have hright : 0 ≤ (B / gap) * X n :=
      mul_nonneg (div_nonneg hB.le hgap.le) hXn
    have hsq : (d n / gap) ^ 2 ≤ ((B / gap) * X n) ^ 2 := by
      have hsquare := (sq_le_sq₀ (abs_nonneg (d n / gap)) hright).2 hdDiv
      simpa only [sq_abs] using hsquare
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg hXn]
    calc
      |nonlinear n| ≤ 2 * |beta| * (d n / gap) ^ 2 := by
        simpa only [nonlinear, d, gap] using hlog
      _ ≤ 2 * |beta| * ((B / gap) * X n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (by norm_num) (abs_nonneg beta))
      _ = K * X n ^ 2 := by dsimp only [K]; ring
  have hnonlinear : nonlinear =o[atTop] X :=
    hKO.trans_isLittleO
      (sq_isLittleO_of_tendsto_zero_of_eventually_nonnegative hX hXzero)
  let coefficient : ℕ → ℝ := fun n ↦ beta / (alpha - theta n)
  have hcoefficient : coefficient =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound (|beta| / gap)
    apply Filter.Eventually.of_forall
    intro n
    have hden : gap ≤ alpha - theta n := by
      dsimp only [gap]
      linarith [(htheta n).2]
    have hdenPos : 0 < alpha - theta n := hgap.trans_le hden
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg zero_le_one,
      mul_one]
    dsimp only [coefficient]
    rw [abs_div, abs_of_pos hdenPos]
    exact div_le_div_of_nonneg_left (abs_nonneg beta) hgap hden
  have hfirstNeg : (fun n ↦ jet n - d n) =o[atTop] X := by
    have hneg := hfirst.const_mul_left (-1 : ℝ)
    apply hneg.congr
    · intro n
      dsimp only [d]
      ring
    · intro n
      rfl
  have hlinear : (fun n ↦
      beta * (jet n - d n) / (alpha - theta n)) =o[atTop] X := by
    have hmul := hcoefficient.mul_isLittleO hfirstNeg
    simpa only [coefficient, one_mul, div_mul_eq_mul_div] using hmul
  have hadd := hnonlinear.add hlinear
  apply hadd.congr
  · intro n
    dsimp only [nonlinear, d]
    ring
  · intro n
    rfl

/-- Reflected left-gap logarithmic correction at the continuity rate. -/
private theorem leftGapLogCorrection_sub_jet_isLittleO
    {theta thetaPlus jet X : ℕ → ℝ}
    {ell r alpha beta : ℝ}
    (htheta : ∀ n, theta n ∈ Icc ell r)
    (hthetaPlus : ∀ n, thetaPlus n ∈ Icc ell r)
    (halphaell : alpha < ell)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXzero : Tendsto X atTop (nhds 0))
    (hincrement : (fun n ↦ thetaPlus n - theta n) =O[atTop] X)
    (hfirst : (fun n ↦ (thetaPlus n - theta n) - jet n) =o[atTop] X) :
    (fun n ↦ beta * (Real.log |alpha - thetaPlus n| -
          Real.log |alpha - theta n|) -
        beta * jet n / (theta n - alpha)) =o[atTop] X := by
  let d : ℕ → ℝ := fun n ↦ thetaPlus n - theta n
  let gap := ell - alpha
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hdZero : Tendsto d atTop (nhds 0) := by
    have hXlittle : X =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 hXzero
    have hdO : d =O[atTop] X := by simpa only [d] using hincrement
    exact (isLittleO_one_iff ℝ).1 (hdO.trans_isLittleO hXlittle)
  have hstep : ∀ᶠ n in atTop, |d n| ≤ gap / 2 := by
    have hpos : 0 < gap / 2 := div_pos hgap (by norm_num)
    have ht : Tendsto (fun n ↦ |d n|) atTop (nhds 0) := by
      simpa using hdZero.abs
    exact (ht.eventually (eventually_lt_nhds hpos)).mono fun _ hn ↦ hn.le
  obtain ⟨B, hB, hBwith⟩ := hincrement.exists_pos
  have hbound := hBwith.bound
  let nonlinear : ℕ → ℝ := fun n ↦
    beta * (Real.log |alpha - thetaPlus n| -
      Real.log |alpha - theta n|) -
        beta * d n / (theta n - alpha)
  let K := 2 * |beta| * (B / gap) ^ 2
  have hKO : nonlinear =O[atTop] (fun n ↦ X n ^ 2) := by
    apply IsBigO.of_bound K
    filter_upwards [hX, hstep, hbound] with n hXn hstepN hboundN
    have hd : |d n| ≤ B * X n := by
      simpa only [d, Real.norm_eq_abs, abs_of_nonneg hXn] using hboundN
    have hlog := fiveNode_distinctGapLog_remainder_left
      (theta := theta n) (thetaPlus := thetaPlus n) (beta := beta)
      (htheta n) (hthetaPlus n) halphaell
      (by simpa only [gap] using hstepN)
    have hdDiv : |d n / gap| ≤ (B / gap) * X n := by
      rw [abs_div, abs_of_pos hgap]
      calc
        |d n| / gap ≤ (B * X n) / gap :=
          div_le_div_of_nonneg_right hd hgap.le
        _ = (B / gap) * X n := by ring
    have hright : 0 ≤ (B / gap) * X n :=
      mul_nonneg (div_nonneg hB.le hgap.le) hXn
    have hsq : (d n / gap) ^ 2 ≤ ((B / gap) * X n) ^ 2 := by
      have hsquare := (sq_le_sq₀ (abs_nonneg (d n / gap)) hright).2 hdDiv
      simpa only [sq_abs] using hsquare
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg hXn]
    calc
      |nonlinear n| ≤ 2 * |beta| * (d n / gap) ^ 2 := by
        simpa only [nonlinear, d, gap] using hlog
      _ ≤ 2 * |beta| * ((B / gap) * X n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (by norm_num) (abs_nonneg beta))
      _ = K * X n ^ 2 := by dsimp only [K]; ring
  have hnonlinear : nonlinear =o[atTop] X :=
    hKO.trans_isLittleO
      (sq_isLittleO_of_tendsto_zero_of_eventually_nonnegative hX hXzero)
  let coefficient : ℕ → ℝ := fun n ↦ beta / (theta n - alpha)
  have hcoefficient : coefficient =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound (|beta| / gap)
    apply Filter.Eventually.of_forall
    intro n
    have hden : gap ≤ theta n - alpha := by
      dsimp only [gap]
      linarith [(htheta n).1]
    have hdenPos : 0 < theta n - alpha := hgap.trans_le hden
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg zero_le_one,
      mul_one]
    dsimp only [coefficient]
    rw [abs_div, abs_of_pos hdenPos]
    exact div_le_div_of_nonneg_left (abs_nonneg beta) hgap hden
  have hlinear : (fun n ↦
      beta * (d n - jet n) / (theta n - alpha)) =o[atTop] X := by
    have hmul := hcoefficient.mul_isLittleO
      (by simpa only [d] using hfirst)
    simpa only [coefficient, one_mul, div_mul_eq_mul_div] using hmul
  have hadd := hnonlinear.add hlinear
  apply hadd.congr
  · intro n
    dsimp only [nonlinear, d]
    ring
  · intro n
    rfl

/-- The upper-face root jet is automatically `O(X)` on the
completion tail. -/
private theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_abs_upperExceptionalDynamicRootIncrementFirstJet_le_defect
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
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| ≤
        B * fiveNodeCompletionEnergyDefect completion (N + n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  let F : ℝ → ℝ := fun t ↦ |mu 4 - t| * |DJ.eval t|
  have hcontinuous : ContinuousOn F (Icc (mu 1) (mu 2)) := by
    dsimp only [F, DJ]
    fun_prop
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcontinuous
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hF (t : ℝ) (ht : t ∈ Icc (mu 1) (mu 2)) : F t ≤ M :=
    (hM₀ (mem_image_of_mem F ht)).trans (le_max_right _ _)
  let gap := mu 3 - mu 2
  have hgap : 0 < gap := sub_pos.mpr
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
  obtain ⟨A, hA, hcoordinates⟩ :=
    factorData.exists_eventually_abs_exceptionalPhysicalCoordinates_le_energyDefect
      hlam hblock completion hcard
  let B := (2 / completion.energy) * (M / gap) * A
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg
      (mul_nonneg (div_nonneg (by norm_num) completion.energy_pos.le)
        (div_nonneg hM hgap.le)) hA.le
  refine ⟨B, hB, ?_⟩
  filter_upwards [hcoordinates] with n hn
  let X := fiveNodeCompletionEnergyDefect completion (N + n)
  have hX : 0 ≤ X := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hrho : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hrootGap : gap ≤ sigma n - rho n := by
    dsimp only [gap]
    linarith [hrho.2, hsigma.1]
  have hrootGapPos : 0 < sigma n - rho n := hgap.trans_le hrootGap
  have hratio :
      (|mu 4 - rho n| * |DJ.eval (rho n)|) / (sigma n - rho n) ≤
        M / gap := by
    calc
      _ ≤ M / (sigma n - rho n) :=
        div_le_div_of_nonneg_right (hF (rho n) hrho) hrootGapPos.le
      _ ≤ M / gap :=
        div_le_div_of_nonneg_left hM hgap hrootGap
  have ha : |factorData.upperExceptionalPhysicalA n| ≤ A * X :=
    by simpa only [X] using hn.1
  have hrewrite :
      |sixNodeUpperExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| =
        (2 / completion.energy) *
          ((|mu 4 - rho n| * |DJ.eval (rho n)|) /
            (sigma n - rho n)) *
          |factorData.upperExceptionalPhysicalA n| := by
    simp only [sixNodeUpperExceptionalDynamicRootIncrementFirstJet,
      abs_mul, abs_div, abs_neg, abs_of_pos completion.energy_pos,
      abs_of_pos hrootGapPos]
    dsimp only [mu, DJ]
    norm_num
  rw [hrewrite]
  calc
    _ ≤ (2 / completion.energy) * (M / gap) *
        |factorData.upperExceptionalPhysicalA n| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio
          (div_nonneg (by norm_num) completion.energy_pos.le))
        (abs_nonneg _)
    _ ≤ (2 / completion.energy) * (M / gap) * (A * X) := by
      exact mul_le_mul_of_nonneg_left ha
        (mul_nonneg (div_nonneg (by norm_num) completion.energy_pos.le)
          (div_nonneg hM hgap.le))
    _ = B * X := by dsimp only [B]; ring

/-- Reflected `O(X)` bound for the upper-root jet. -/
private theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_abs_lowerExceptionalDynamicRootIncrementFirstJet_le_defect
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
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| ≤
        B * fiveNodeCompletionEnergyDefect completion (N + n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  let F : ℝ → ℝ := fun t ↦ |t - mu 1| * |DJ.eval t|
  have hcontinuous : ContinuousOn F (Icc (mu 3) (mu 4)) := by
    dsimp only [F, DJ]
    fun_prop
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcontinuous
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hF (t : ℝ) (ht : t ∈ Icc (mu 3) (mu 4)) : F t ≤ M :=
    (hM₀ (mem_image_of_mem F ht)).trans (le_max_right _ _)
  let gap := mu 3 - mu 2
  have hgap : 0 < gap := sub_pos.mpr
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
  obtain ⟨A, hA, hcoordinates⟩ :=
    factorData.exists_eventually_abs_exceptionalPhysicalCoordinates_le_energyDefect
      hlam hblock completion hcard
  let B := (2 / completion.energy) * (M / gap) * A
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg
      (mul_nonneg (div_nonneg (by norm_num) completion.energy_pos.le)
        (div_nonneg hM hgap.le)) hA.le
  refine ⟨B, hB, ?_⟩
  filter_upwards [hcoordinates] with n hn
  let X := fiveNodeCompletionEnergyDefect completion (N + n)
  have hX : 0 ≤ X := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hrho : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hrootGap : gap ≤ sigma n - rho n := by
    dsimp only [gap]
    linarith [hrho.2, hsigma.1]
  have hrootGapPos : 0 < sigma n - rho n := hgap.trans_le hrootGap
  have hratio :
      (|sigma n - mu 1| * |DJ.eval (sigma n)|) / (sigma n - rho n) ≤
        M / gap := by
    calc
      _ ≤ M / (sigma n - rho n) :=
        div_le_div_of_nonneg_right (hF (sigma n) hsigma) hrootGapPos.le
      _ ≤ M / gap :=
        div_le_div_of_nonneg_left hM hgap hrootGap
  have ha : |factorData.lowerExceptionalPhysicalA n| ≤ A * X :=
    by simpa only [X] using hn.2.2.1
  have hrewrite :
      |sixNodeLowerExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| =
        (2 / completion.energy) *
          ((|sigma n - mu 1| * |DJ.eval (sigma n)|) /
            (sigma n - rho n)) *
          |factorData.lowerExceptionalPhysicalA n| := by
    simp only [sixNodeLowerExceptionalDynamicRootIncrementFirstJet,
      abs_mul, abs_div, abs_neg, abs_of_pos completion.energy_pos,
      abs_of_pos hrootGapPos]
    dsimp only [mu, DJ]
    norm_num
  rw [hrewrite]
  calc
    _ ≤ (2 / completion.energy) * (M / gap) *
        |factorData.lowerExceptionalPhysicalA n| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio
          (div_nonneg (by norm_num) completion.energy_pos.le))
        (abs_nonneg _)
    _ ≤ (2 / completion.energy) * (M / gap) * (A * X) := by
      exact mul_le_mul_of_nonneg_left ha
        (mul_nonneg (div_nonneg (by norm_num) completion.energy_pos.le)
          (div_nonneg hM hgap.le))
    _ = B * X := by dsimp only [B]; ring

/-- A quadratic returned-root remainder is exactly the missing
quadratic upper dynamic shear bound. The logarithmic correction is handled
uniformly on the fixed completion gap. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicFactorRootShearResidual_bound_of_rootIncrementFirstJet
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
    (external : iota)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(rhoReturn n - rho n) -
        sixNodeUpperExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let beta := sixNodeUpperExceptionalBetaAlpha mu (lam external)
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let jet : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalDynamicRootIncrementFirstJet
      hlam completion hcard factorData n
  have hX : ∀ᶠ n in atTop, 0 ≤ X n :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp only [X, fiveNodeCompletionEnergyDefect]
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hXzero : Tendsto X atTop (nhds 0) := by
    have heven : Tendsto
        (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds completion.energy) :=
      completion.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hshift := heven.comp (tendsto_add_atTop_nat N)
    have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
        atTop (nhds completion.energy) := tendsto_const_nhds
    simpa [X, fiveNodeCompletionEnergyDefect, Nat.add_comm] using
      hconst.sub hshift
  have hjet :=
    factorData.exists_eventually_abs_upperExceptionalDynamicRootIncrementFirstJet_le_defect
      hlam hblock completion hcard
  have hincrement : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |rhoReturn n - rho n| ≤ B * X n :=
    exists_eventually_abs_increment_le_defect_of_firstJet
      hX hXzero (by simpa only [jet, X] using hjet)
        (by simpa only [jet, X] using hfirst)
  have hlog := exists_eventually_abs_rightGapLogCorrection_add_jet_le_sq
    (theta := rho) (thetaPlus := rhoReturn) (jet := jet) (X := X)
    (ell := mu 1) (r := mu 2) (alpha := mu 4) (beta := beta)
    (fun n ↦ ⟨(factorData.root0 n).2.1.1.le,
      (factorData.root0 n).2.1.2.le⟩)
    (fun n ↦ ⟨(factorData.rootReturn n).2.1.1.le,
      (factorData.rootReturn n).2.1.2.le⟩)
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
    hX hXzero hincrement (by simpa only [jet, X] using hfirst)
  obtain ⟨K, hK, hbound⟩ := hlog
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with n hn
  have hrootGap : sigma n - rho n ≠ 0 := by
    have hrs : rho n < sigma n :=
      (factorData.root0 n).2.1.2.trans
        ((orderedCompletionSpectrum_strictMono hlam completion hcard
          (show (2 : Fin 6) < 3 by decide)).trans
            (factorData.root0 n).2.2.1)
    exact sub_ne_zero.mpr hrs.ne'
  have hrightGap : mu 4 - rho n ≠ 0 := by
    have hr : rho n < mu 4 :=
      (factorData.root0 n).2.1.2.trans
        (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
    exact sub_ne_zero.mpr hr.ne'
  have hrightGap' :
      orderedCompletionSpectrum hlam completion hcard 4 - rho n ≠ 0 := by
    simpa only [mu] using hrightGap
  have hjetTerm :
      (-2 * beta / completion.energy) *
          ((Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)).eval
              (rho n) / (sigma n - rho n) *
            factorData.upperExceptionalPhysicalA n) =
        beta * jet n / (mu 4 - rho n) := by
    dsimp only [jet, beta, mu,
      sixNodeUpperExceptionalDynamicRootIncrementFirstJet]
    field_simp [hrootGap, hrightGap', completion.energy_pos.ne']
  have hid :
      sixNodeUpperExceptionalDynamicFactorRootShearResidual
          hlam completion hcard factorData external n =
        beta * (Real.log |mu 4 - rhoReturn n| -
          Real.log |mu 4 - rho n|) +
          beta * jet n / (mu 4 - rho n) := by
    rw [factorData.upperExceptionalDynamicFactorRootShearResidual_eq
      hlam completion hcard external n]
    rw [hjetTerm]
    dsimp only [sixNodeUpperExceptionalCorrection, beta, mu]
    ring
  rw [hid]
  simpa only [X] using hn

/-- Reflected reduction of the dynamic shear to the raw returned-root
first-jet remainder. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicFactorRootShearResidual_bound_of_rootIncrementFirstJet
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
    (external : iota)
    (hfirst : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(sigmaReturn n - sigma n) -
        sixNodeLowerExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let beta := sixNodeLowerExceptionalBetaAlpha mu (lam external)
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let jet : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalDynamicRootIncrementFirstJet
      hlam completion hcard factorData n
  have hX : ∀ᶠ n in atTop, 0 ≤ X n :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp only [X, fiveNodeCompletionEnergyDefect]
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hXzero : Tendsto X atTop (nhds 0) := by
    have heven : Tendsto
        (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds completion.energy) :=
      completion.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hshift := heven.comp (tendsto_add_atTop_nat N)
    have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
        atTop (nhds completion.energy) := tendsto_const_nhds
    simpa [X, fiveNodeCompletionEnergyDefect, Nat.add_comm] using
      hconst.sub hshift
  have hjet :=
    factorData.exists_eventually_abs_lowerExceptionalDynamicRootIncrementFirstJet_le_defect
      hlam hblock completion hcard
  have hincrement : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |sigmaReturn n - sigma n| ≤ B * X n :=
    exists_eventually_abs_increment_le_defect_of_firstJet
      hX hXzero (by simpa only [jet, X] using hjet)
        (by simpa only [jet, X] using hfirst)
  have hlog := exists_eventually_abs_leftGapLogCorrection_sub_jet_le_sq
    (theta := sigma) (thetaPlus := sigmaReturn) (jet := jet) (X := X)
    (ell := mu 3) (r := mu 4) (alpha := mu 1) (beta := beta)
    (fun n ↦ ⟨(factorData.root0 n).2.2.1.le,
      (factorData.root0 n).2.2.2.le⟩)
    (fun n ↦ ⟨(factorData.rootReturn n).2.2.1.le,
      (factorData.rootReturn n).2.2.2.le⟩)
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
    hX hXzero hincrement (by simpa only [jet, X] using hfirst)
  obtain ⟨K, hK, hbound⟩ := hlog
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with n hn
  have hrootGap : sigma n - rho n ≠ 0 := by
    have hrs : rho n < sigma n :=
      (factorData.root0 n).2.1.2.trans
        ((orderedCompletionSpectrum_strictMono hlam completion hcard
          (show (2 : Fin 6) < 3 by decide)).trans
            (factorData.root0 n).2.2.1)
    exact sub_ne_zero.mpr hrs.ne'
  have hleftGap : sigma n - mu 1 ≠ 0 := by
    have hr : mu 1 < sigma n :=
      (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide)).trans
        (factorData.root0 n).2.2.1
    exact sub_ne_zero.mpr hr.ne'
  have hleftGap' :
      sigma n - orderedCompletionSpectrum hlam completion hcard 1 ≠ 0 := by
    simpa only [mu] using hleftGap
  have hjetTerm :
      (2 * beta / completion.energy) *
          ((Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)).eval
              (sigma n) / (sigma n - rho n) *
            factorData.lowerExceptionalPhysicalA n) =
        -beta * jet n / (sigma n - mu 1) := by
    dsimp only [jet, beta, mu,
      sixNodeLowerExceptionalDynamicRootIncrementFirstJet]
    field_simp [hrootGap, hleftGap', completion.energy_pos.ne']
  have hid :
      sixNodeLowerExceptionalDynamicFactorRootShearResidual
          hlam completion hcard factorData external n =
        beta * (Real.log |mu 1 - sigmaReturn n| -
          Real.log |mu 1 - sigma n|) -
          beta * jet n / (sigma n - mu 1) := by
    rw [factorData.lowerExceptionalDynamicFactorRootShearResidual_eq
      hlam completion hcard external n]
    rw [hjetTerm]
    dsimp only [sixNodeLowerExceptionalCorrection, beta, mu]
    ring
  rw [hid]
  simpa only [X] using hn

/-- Continuity-rate upper dynamic shear: an `o(X)` returned-root first-jet
remainder remains `o(X)` after the fixed-gap logarithmic correction. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicFactorRootShearResidual_isLittleO_of_rootIncrementFirstJet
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
    (external : iota)
    (hfirst : (fun n ↦ (rhoReturn n - rho n) -
      sixNodeUpperExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    sixNodeUpperExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let beta := sixNodeUpperExceptionalBetaAlpha mu (lam external)
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let jet : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalDynamicRootIncrementFirstJet
      hlam completion hcard factorData n
  let delta : ℕ → ℝ := fun n ↦ rhoReturn n - rho n
  have hX : ∀ᶠ n in atTop, 0 ≤ X n :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp only [X, fiveNodeCompletionEnergyDefect]
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hXzero : Tendsto X atTop (nhds 0) := by
    have heven : Tendsto
        (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds completion.energy) :=
      completion.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hshift := heven.comp (tendsto_add_atTop_nat N)
    have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
        atTop (nhds completion.energy) := tendsto_const_nhds
    simpa [X, fiveNodeCompletionEnergyDefect, Nat.add_comm] using
      hconst.sub hshift
  obtain ⟨B, hB, hjetBound⟩ :=
    factorData.exists_eventually_abs_upperExceptionalDynamicRootIncrementFirstJet_le_defect
      hlam hblock completion hcard
  have hjetO : jet =O[atTop] X := by
    apply IsBigO.of_bound B
    filter_upwards [hX, hjetBound] with n hXn hn
    simpa only [jet, X, Real.norm_eq_abs, abs_of_nonneg hXn] using hn
  have hdeltaO : delta =O[atTop] X := by
    have hresO : (fun n ↦ delta n - jet n) =O[atTop] X := by
      simpa only [delta, jet, X] using hfirst.isBigO
    have hadd := hresO.add hjetO
    apply hadd.congr
    · intro n
      dsimp only [delta, jet]
      ring
    · intro n
      rfl
  have hlog := rightGapLogCorrection_add_jet_isLittleO
    (theta := rho) (thetaPlus := rhoReturn) (jet := jet) (X := X)
    (ell := mu 1) (r := mu 2) (alpha := mu 4) (beta := beta)
    (fun n ↦ ⟨(factorData.root0 n).2.1.1.le,
      (factorData.root0 n).2.1.2.le⟩)
    (fun n ↦ ⟨(factorData.rootReturn n).2.1.1.le,
      (factorData.rootReturn n).2.1.2.le⟩)
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
    hX hXzero (by simpa only [delta] using hdeltaO)
      (by simpa only [delta, jet, X] using hfirst)
  apply hlog.congr
  · intro n
    have hrootGap : sigma n - rho n ≠ 0 := by
      have hrs : rho n < sigma n :=
        (factorData.root0 n).2.1.2.trans
          ((orderedCompletionSpectrum_strictMono hlam completion hcard
            (show (2 : Fin 6) < 3 by decide)).trans
              (factorData.root0 n).2.2.1)
      exact sub_ne_zero.mpr hrs.ne'
    have hrightGap : mu 4 - rho n ≠ 0 := by
      have hr : rho n < mu 4 :=
        (factorData.root0 n).2.1.2.trans
          (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
      exact sub_ne_zero.mpr hr.ne'
    have hrightGap' :
        orderedCompletionSpectrum hlam completion hcard 4 - rho n ≠ 0 := by
      simpa only [mu] using hrightGap
    have hjetTerm :
        (-2 * beta / completion.energy) *
            ((Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)).eval
                (rho n) / (sigma n - rho n) *
              factorData.upperExceptionalPhysicalA n) =
          beta * jet n / (mu 4 - rho n) := by
      dsimp only [jet, beta, mu,
        sixNodeUpperExceptionalDynamicRootIncrementFirstJet]
      field_simp [hrootGap, hrightGap', completion.energy_pos.ne']
    rw [factorData.upperExceptionalDynamicFactorRootShearResidual_eq
      hlam completion hcard external n]
    rw [hjetTerm]
    dsimp only [sixNodeUpperExceptionalCorrection, beta, mu]
    ring
  · intro n
    rfl

/-- Reflected continuity-rate dynamic root shear. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicFactorRootShearResidual_isLittleO_of_rootIncrementFirstJet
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
    (external : iota)
    (hfirst : (fun n ↦ (sigmaReturn n - sigma n) -
      sixNodeLowerExceptionalDynamicRootIncrementFirstJet
        hlam completion hcard factorData n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    sixNodeLowerExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let beta := sixNodeLowerExceptionalBetaAlpha mu (lam external)
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let jet : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalDynamicRootIncrementFirstJet
      hlam completion hcard factorData n
  let delta : ℕ → ℝ := fun n ↦ sigmaReturn n - sigma n
  have hX : ∀ᶠ n in atTop, 0 ≤ X n :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp only [X, fiveNodeCompletionEnergyDefect]
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hXzero : Tendsto X atTop (nhds 0) := by
    have heven : Tendsto
        (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds completion.energy) :=
      completion.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hshift := heven.comp (tendsto_add_atTop_nat N)
    have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
        atTop (nhds completion.energy) := tendsto_const_nhds
    simpa [X, fiveNodeCompletionEnergyDefect, Nat.add_comm] using
      hconst.sub hshift
  obtain ⟨B, hB, hjetBound⟩ :=
    factorData.exists_eventually_abs_lowerExceptionalDynamicRootIncrementFirstJet_le_defect
      hlam hblock completion hcard
  have hjetO : jet =O[atTop] X := by
    apply IsBigO.of_bound B
    filter_upwards [hX, hjetBound] with n hXn hn
    simpa only [jet, X, Real.norm_eq_abs, abs_of_nonneg hXn] using hn
  have hdeltaO : delta =O[atTop] X := by
    have hresO : (fun n ↦ delta n - jet n) =O[atTop] X := by
      simpa only [delta, jet, X] using hfirst.isBigO
    have hadd := hresO.add hjetO
    apply hadd.congr
    · intro n
      dsimp only [delta, jet]
      ring
    · intro n
      rfl
  have hlog := leftGapLogCorrection_sub_jet_isLittleO
    (theta := sigma) (thetaPlus := sigmaReturn) (jet := jet) (X := X)
    (ell := mu 3) (r := mu 4) (alpha := mu 1) (beta := beta)
    (fun n ↦ ⟨(factorData.root0 n).2.2.1.le,
      (factorData.root0 n).2.2.2.le⟩)
    (fun n ↦ ⟨(factorData.rootReturn n).2.2.1.le,
      (factorData.rootReturn n).2.2.2.le⟩)
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
    hX hXzero (by simpa only [delta] using hdeltaO)
      (by simpa only [delta, jet, X] using hfirst)
  apply hlog.congr
  · intro n
    have hrootGap : sigma n - rho n ≠ 0 := by
      have hrs : rho n < sigma n :=
        (factorData.root0 n).2.1.2.trans
          ((orderedCompletionSpectrum_strictMono hlam completion hcard
            (show (2 : Fin 6) < 3 by decide)).trans
              (factorData.root0 n).2.2.1)
      exact sub_ne_zero.mpr hrs.ne'
    have hleftGap : sigma n - mu 1 ≠ 0 := by
      have hr : mu 1 < sigma n :=
        (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide)).trans
          (factorData.root0 n).2.2.1
      exact sub_ne_zero.mpr hr.ne'
    have hleftGap' :
        sigma n - orderedCompletionSpectrum hlam completion hcard 1 ≠ 0 := by
      simpa only [mu] using hleftGap
    have hjetTerm :
        (2 * beta / completion.energy) *
            ((Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)).eval
                (sigma n) / (sigma n - rho n) *
              factorData.lowerExceptionalPhysicalA n) =
          -beta * jet n / (sigma n - mu 1) := by
      dsimp only [jet, beta, mu,
        sixNodeLowerExceptionalDynamicRootIncrementFirstJet]
      field_simp [hrootGap, hleftGap', completion.energy_pos.ne']
    rw [factorData.lowerExceptionalDynamicFactorRootShearResidual_eq
      hlam completion hcard external n]
    rw [hjetTerm]
    dsimp only [sixNodeLowerExceptionalCorrection, beta, mu]
    ring
  · intro n
    rfl

/-! ### Canonical first variation modulo a summable signed transport -/

/-- Once the upper dynamic root shear is `o(X)`, all remaining passage to
the next-current canonical first variation is one explicitly summable
signed error. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_upperExceptionalCanonicalSignedError_of_dynamicShear_isLittleO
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
    (external : iota)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hshear : sixNodeUpperExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    ∃ signedError : ℕ → ℝ,
      Summable (fun n ↦ |signedError n|) ∧
      (fun n ↦
        sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
            hlam completion hcard N rho external n -
          sixNodeUpperExceptionalDynamicCanonicalTransverse
            hlam completion hcard N factorData external n -
          signedError n) =o[atTop]
        (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
      completion.energy
  let actual : ℕ → ℝ := fun n ↦
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    dD.eval (mu 4)
  let factor : ℕ → ℝ := fun n ↦
    let pFactor := sixNodeCompletionFactorCoefficientPoint
      hlam completion hcard (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (pFactor - pStar).1.1 (pFactor - pStar).1.2
          (pFactor - pStar).2
    dDFactor.eval (mu 4)
  let quotient : ℕ → ℝ := fun n ↦
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 4)
  let transport : ℕ → ℝ := fun n ↦
    coefficient * (actual n - factor n)
  let correctionError : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalCorrection mu (lam external) (rho (n + 1)) -
      sixNodeUpperExceptionalCorrection mu (lam external) (rhoReturn n)
  let signedError : ℕ → ℝ := fun n ↦
    transport n + correctionError n
  refine ⟨signedError, ?_, ?_⟩
  · have htransportRaw :=
      completion.summable_exceptionalCanonicalCoefficientTransportRawError
        hlam hblock hcard N 4 coefficient
    have htransport : Summable (fun n ↦ |transport n|) := by
      refine htransportRaw.congr (fun n ↦ ?_)
      dsimp [transport, coefficient, actual, factor, mu,
        sixNodeExceptionalCanonicalCoefficientTransportRawError]
      rw [abs_mul]
    have hcorrection :=
      factorData.summable_upperExceptionalCorrection_next_sub_return
        hlam completion hcard external hrootRho
    have hcorrection' : Summable (fun n ↦ |correctionError n|) := by
      simpa only [correctionError, mu] using hcorrection
    exact Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      (fun n ↦ by
        dsimp only [signedError]
        exact abs_add_le _ _)
      (htransport.add hcorrection')
  · let X : ℕ → ℝ := fun n ↦
      fiveNodeCompletionEnergyDefect completion (N + n)
    have hX : ∀ᶠ n in atTop, 0 ≤ X n :=
      Filter.Eventually.of_forall fun n ↦ by
        dsimp only [X, fiveNodeCompletionEnergyDefect]
        apply sub_nonneg.mpr
        apply ge_of_tendsto completion.energy_tendsto
        exact eventually_atTop.mpr
          ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
    have hXzero : Tendsto X atTop (nhds 0) := by
      have heven : Tendsto
          (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
          atTop (nhds completion.energy) :=
        completion.energy_tendsto.comp
          (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
      have hshift := heven.comp (tendsto_add_atTop_nat N)
      have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
          atTop (nhds completion.energy) := tendsto_const_nhds
      simpa [X, fiveNodeCompletionEnergyDefect, Nat.add_comm] using
        hconst.sub hshift
    obtain ⟨K, hK, hfactor⟩ :=
      factorData.eventually_abs_factorFirstVariation_eval_sub_divByMonic_le_energyDefect_sq
        hlam hblock completion hcard (mu 4)
    have hfactorO : (fun n ↦ factor n - quotient n) =O[atTop]
        (fun n ↦ X n ^ 2) := by
      apply IsBigO.of_bound K
      filter_upwards [hX, hfactor] with n hXn hn
      simpa only [factor, quotient, X, mu, Real.norm_eq_abs, abs_pow,
        abs_of_nonneg hXn] using hn
    have hfactorLittle : (fun n ↦
        coefficient * (factor n - quotient n)) =o[atTop] X := by
      exact (hfactorO.trans_isLittleO
        (sq_isLittleO_of_tendsto_zero_of_eventually_nonnegative hX hXzero)).const_mul_left
          coefficient
    have hshear' :
        sixNodeUpperExceptionalDynamicFactorRootShearResidual
            hlam completion hcard factorData external =o[atTop] X := by
      simpa only [X] using hshear
    have hadd := hshear'.add hfactorLittle
    apply hadd.congr
    · intro n
      have hexact :=
        sixNodeUpperExceptional_exactReturn_sub_dynamicTransverse_sub_dynamicRootShearResidual
          hlam completion hcard factorData external n
      dsimp only at hexact
      have hcurrent :
          sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
                hlam completion hcard N rho external n =
            sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
                hlam completion hcard N rho rhoReturn external n +
              correctionError n := by
        unfold sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
        dsimp only [correctionError, mu]
        ring
      rw [hcurrent]
      dsimp only [signedError, transport]
      dsimp only [actual, factor, quotient, coefficient, mu] at hexact ⊢
      linarith
    · intro n
      rfl

/-- Reflected canonical signed-error package. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_lowerExceptionalCanonicalSignedError_of_dynamicShear_isLittleO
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
    (external : iota)
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (hshear : sixNodeLowerExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    ∃ signedError : ℕ → ℝ,
      Summable (fun n ↦ |signedError n|) ∧
      (fun n ↦
        sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
            hlam completion hcard N sigma external n -
          sixNodeLowerExceptionalDynamicCanonicalTransverse
            hlam completion hcard N factorData external n -
          signedError n) =o[atTop]
        (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let coefficient :=
    -2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
      completion.energy
  let actual : ℕ → ℝ := fun n ↦
    let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dD := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (p - pStar).1.1 (p - pStar).1.2 (p - pStar).2
    dD.eval (mu 1)
  let factor : ℕ → ℝ := fun n ↦
    let pFactor := sixNodeCompletionFactorCoefficientPoint
      hlam completion hcard (N + n)
    let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
    let dDFactor := fiveNodeCoefficientProductFirstVariationPolynomial
      completion.cEven completion.cOdd
        (pFactor - pStar).1.1 (pFactor - pStar).1.2
          (pFactor - pStar).2
    dDFactor.eval (mu 1)
  let quotient : ℕ → ℝ := fun n ↦
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
      (factorData.block n).phase0.secondKind).eval (mu 1)
  let transport : ℕ → ℝ := fun n ↦
    coefficient * (actual n - factor n)
  let correctionError : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalCorrection mu (lam external) (sigma (n + 1)) -
      sixNodeLowerExceptionalCorrection mu (lam external) (sigmaReturn n)
  let signedError : ℕ → ℝ := fun n ↦
    transport n + correctionError n
  refine ⟨signedError, ?_, ?_⟩
  · have htransportRaw :=
      completion.summable_exceptionalCanonicalCoefficientTransportRawError
        hlam hblock hcard N 1 coefficient
    have htransport : Summable (fun n ↦ |transport n|) := by
      refine htransportRaw.congr (fun n ↦ ?_)
      dsimp [transport, coefficient, actual, factor, mu,
        sixNodeExceptionalCanonicalCoefficientTransportRawError]
      rw [abs_mul]
    have hcorrection :=
      factorData.summable_lowerExceptionalCorrection_next_sub_return
        hlam completion hcard external hrootSigma
    have hcorrection' : Summable (fun n ↦ |correctionError n|) := by
      simpa only [correctionError, mu] using hcorrection
    exact Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      (fun n ↦ by
        dsimp only [signedError]
        exact abs_add_le _ _)
      (htransport.add hcorrection')
  · let X : ℕ → ℝ := fun n ↦
      fiveNodeCompletionEnergyDefect completion (N + n)
    have hX : ∀ᶠ n in atTop, 0 ≤ X n :=
      Filter.Eventually.of_forall fun n ↦ by
        dsimp only [X, fiveNodeCompletionEnergyDefect]
        apply sub_nonneg.mpr
        apply ge_of_tendsto completion.energy_tendsto
        exact eventually_atTop.mpr
          ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
    have hXzero : Tendsto X atTop (nhds 0) := by
      have heven : Tendsto
          (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
          atTop (nhds completion.energy) :=
        completion.energy_tendsto.comp
          (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
      have hshift := heven.comp (tendsto_add_atTop_nat N)
      have hconst : Tendsto (fun _ : ℕ ↦ completion.energy)
          atTop (nhds completion.energy) := tendsto_const_nhds
      simpa [X, fiveNodeCompletionEnergyDefect, Nat.add_comm] using
        hconst.sub hshift
    obtain ⟨K, hK, hfactor⟩ :=
      factorData.eventually_abs_factorFirstVariation_eval_sub_divByMonic_le_energyDefect_sq
        hlam hblock completion hcard (mu 1)
    have hfactorO : (fun n ↦ factor n - quotient n) =O[atTop]
        (fun n ↦ X n ^ 2) := by
      apply IsBigO.of_bound K
      filter_upwards [hX, hfactor] with n hXn hn
      simpa only [factor, quotient, X, mu, Real.norm_eq_abs, abs_pow,
        abs_of_nonneg hXn] using hn
    have hfactorLittle : (fun n ↦
        coefficient * (factor n - quotient n)) =o[atTop] X := by
      exact (hfactorO.trans_isLittleO
        (sq_isLittleO_of_tendsto_zero_of_eventually_nonnegative hX hXzero)).const_mul_left
          coefficient
    have hshear' :
        sixNodeLowerExceptionalDynamicFactorRootShearResidual
            hlam completion hcard factorData external =o[atTop] X := by
      simpa only [X] using hshear
    have hadd := hshear'.add hfactorLittle
    apply hadd.congr
    · intro n
      have hexact :=
        sixNodeLowerExceptional_exactReturn_sub_dynamicTransverse_sub_dynamicRootShearResidual
          hlam completion hcard factorData external n
      dsimp only at hexact
      have hcurrent :
          sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
                hlam completion hcard N sigma external n =
            sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
                hlam completion hcard N sigma sigmaReturn external n +
              correctionError n := by
        unfold sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
        dsimp only [correctionError, mu]
        ring
      rw [hcurrent]
      dsimp only [signedError, transport]
      dsimp only [actual, factor, quotient, coefficient, mu] at hexact ⊢
      linarith
    · intro n
      rfl

/-- Direct upper exceptional witness whose only root-return analytic input is
the quadratic remainder around the source first jet. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_rawRootIncrementFirstJet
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hrootIncrementFirstJet : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(rhoReturn n - rho n) -
        sixNodeUpperExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external :=
  factorData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicRootFirstJet
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hsigma hrootRho kappa epsilon C c hkappa hepsilon hC hc hstep
      (factorData.upperExceptionalDynamicFactorRootShearResidual_bound_of_rootIncrementFirstJet
        hlam hblock completion hcard external hrootIncrementFirstJet)

/-- Reflected direct witness from the root-return
quadratic remainder. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_rawRootIncrementFirstJet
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hrootIncrementFirstJet : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |(sigmaReturn n - sigma n) -
        sixNodeLowerExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n| ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external :=
  factorData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicRootFirstJet
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hrho hrootSigma kappa epsilon C c hkappa hepsilon hC hc hstep
      (factorData.lowerExceptionalDynamicFactorRootShearResidual_bound_of_rootIncrementFirstJet
        hlam hblock completion hcard external hrootIncrementFirstJet)

/-! ## Completion witnesses from quantitative primary-coefficient tracking

The signed-colon normal form already supplies the exact current/return
identity and a bounded cross coefficient. Consequently the only extra
quantitative information needed to recover the quadratic
root remainder is `O(X_n)` tracking of its primary coefficient. The next
two declarations expose that smallest input directly at the exceptional
witness interface; no separate root-increment or canonical first-variation
hypothesis remains. -/

/-- Upper exceptional witness from cocycle estimate and the single `O(X)` tracking
estimate for the primary coefficient in a quantitative current/return
normal form. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTracking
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientRho n -
          sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
            hlam completion hcard factorData n| ≤
        A * fiveNodeCompletionEnergyDefect completion (N + n)) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external :=
  factorData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_rawRootIncrementFirstJet
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hsigma hrootRho kappa epsilon C c hkappa hepsilon hC hc hstep
      (factorData.exists_eventually_abs_upperRootIncrement_sub_dynamicFirstJet_le_defect_sq_of_primary_tracking
        hlam hblock completion hcard hord uniform hprimary)

/-- Reflected exceptional witness from the corresponding upper-root
primary-coefficient tracking estimate. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTracking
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientSigma n -
          sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
            hlam completion hcard factorData n| ≤
        A * fiveNodeCompletionEnergyDefect completion (N + n)) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external :=
  factorData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_rawRootIncrementFirstJet
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hrho hrootSigma kappa epsilon C c hkappa hepsilon hC hc hstep
      (factorData.exists_eventually_abs_lowerRootIncrement_sub_dynamicFirstJet_le_defect_sq_of_primary_tracking
        hlam hblock completion hcard hord uniform hprimary)

/-! ## Continuity-rate radial closure -/

/-- A summable signed transport does not have to be `o(X)`: after moving it
to the radial error budget, its absolute value preserves the lower bound
coming from the adapted certificate. -/
theorem eventually_neg_defect_div_le_corrected_add_abs_signedError_of_certificate
    {defect corrected moving signedError : ℕ → ℝ} {H : ℝ}
    (hH : 0 < H)
    (hdefect : ∀ᶠ n in atTop, 0 ≤ defect n)
    (certificate :
      SixNodeExceptionalAdaptedCocycleCertificate defect moving)
    (hcompare : (fun n ↦
      corrected n - certificate.transverse n - signedError n) =o[atTop]
        defect) :
    ∀ᶠ n in atTop,
      -(defect n / H) ≤ corrected n + |signedError n| := by
  have hcompare' : (fun n ↦
      (corrected n - signedError n) - certificate.transverse n) =o[atTop]
        defect := by
    apply hcompare.congr
    · intro n
      ring
    · intro n
      rfl
  have hbase : ∀ᶠ n in atTop,
      -(defect n / H) ≤ corrected n - signedError n :=
    eventually_corrected_ge_neg_defect_div_of_adapted
      hH certificate.adapted_tendsto_zero
      certificate.dissipation_nonnegative
      certificate.descentError_summable
      certificate.adapted_descent hdefect
      certificate.descentError_absoluteTail_isLittleO
      certificate.transverse_sub_adapted_isLittleO hcompare'
  filter_upwards [hbase] with n hn
  have herr : -signedError n ≤ |signedError n| := neg_le_abs _
  linarith

/-- The upper descent, with its moving canonical
coefficient, already gives a complete adapted certificate. No estimate
for the next-current canonical correction is used here. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalMovingAdaptedCocycleCertificate_of_tailCocycle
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
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hq : Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeUpperExceptionalDynamicCanonicalTransverse
        hlam completion hcard N factorData external) := by
  let scale := sixNodeUpperExceptionalCanonicalTransverseScale
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hscale : 0 ≤ scale :=
    (sixNodeUpperExceptionalCanonicalTransverseScale_pos
      (orderedCompletionSpectrum_strictMono hlam completion hcard)
      hexternal).le
  let hproperties :=
    factorData.upperExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hsigma hC hepsilon
  apply movingScaledExceptionalAdaptedCocycleCertificate
    (rawError := fun _ ↦ 0)
    scale hscale
    (factorData.upperExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hsigma hq hkappa)
    (factorData.upperExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    hproperties.1
  · intro n
    unfold sixNodeUpperExceptionalTailCocycleRemainder
    exact add_nonneg
      (mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (abs_nonneg _)
        (factorData.upperExceptionalTailEnergy_nonnegative
          hlam completion hcard n))
  · exact hstep
  · exact hproperties.2
  · exact factorData.upperExceptionalPhysicalTransverse_sub_adapted_isLittleO
      hlam hblock completion hcard kappa hsigma hkappa
  · simpa only [scale] using
      factorData.upperExceptionalDynamicCanonicalTransverse_sub_scaledPhysical_isLittleO
        hlam hblock completion hcard external hneutral hexternal hsigma
  · exact summable_zero
  · refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
    intro n
    simp

/-- Reflected moving-coefficient certificate. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalMovingAdaptedCocycleCertificate_of_tailCocycle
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
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hq : Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c) :
    SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))
      (sixNodeLowerExceptionalDynamicCanonicalTransverse
        hlam completion hcard N factorData external) := by
  let scale := sixNodeLowerExceptionalCanonicalTransverseScale
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hscale : 0 ≤ scale :=
    (sixNodeLowerExceptionalCanonicalTransverseScale_pos
      (orderedCompletionSpectrum_strictMono hlam completion hcard)
      hexternal).le
  let hproperties :=
    factorData.lowerExceptionalTailCocycleRemainder_properties
      hlam hblock completion hcard hrho hC hepsilon
  apply movingScaledExceptionalAdaptedCocycleCertificate
    (rawError := fun _ ↦ 0)
    scale hscale
    (factorData.lowerExceptionalAdaptedQ_tendsto_zero
      hlam hblock completion hcard kappa hrho hq hkappa)
    (factorData.lowerExceptionalBoundaryDissipation_nonnegative
      hlam completion hcard N hc)
    hproperties.1
  · intro n
    unfold sixNodeLowerExceptionalTailCocycleRemainder
    exact add_nonneg
      (mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (abs_nonneg _)
        (factorData.lowerExceptionalTailEnergy_nonnegative
          hlam completion hcard n))
  · exact hstep
  · exact hproperties.2
  · exact factorData.lowerExceptionalPhysicalTransverse_sub_adapted_isLittleO
      hlam hblock completion hcard kappa hrho hkappa
  · simpa only [scale] using
      factorData.lowerExceptionalDynamicCanonicalTransverse_sub_scaledPhysical_isLittleO
        hlam hblock completion hcard external hneutral hexternal hrho
  · exact summable_zero
  · refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
    intro n
    simp

/-- Upper exceptional cocycle witness from the descent and
the continuity-rate root shear. The signed summable
current/return correction is absorbed in the radial error budget rather
than being incorrectly required to be `o(X)`. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicShear_isLittleO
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hshear : sixNodeUpperExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external := by
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let moving : ℕ → ℝ :=
    sixNodeUpperExceptionalDynamicCanonicalTransverse
      hlam completion hcard N factorData external
  let corrected : ℕ → ℝ :=
    sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
      hlam completion hcard N rho external
  let certificate :=
    factorData.upperExceptionalMovingAdaptedCocycleCertificate_of_tailCocycle
      hlam hblock completion hcard external hneutral hexternal
        kappa epsilon C c hsigma
        (factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
          hlam hblock hnonzero completion hcard)
        hkappa hepsilon hC hc hstep
  have hsigned :=
    factorData.exists_upperExceptionalCanonicalSignedError_of_dynamicShear_isLittleO
      hlam hblock completion hcard external hrootRho hshear
  let signedError : ℕ → ℝ := Classical.choose hsigned
  have herror : Summable (fun n ↦ |signedError n|) :=
    (Classical.choose_spec hsigned).1
  have hcompare := (Classical.choose_spec hsigned).2
  have hdefect : ∀ᶠ n in atTop, 0 ≤ X n :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp only [X, fiveNodeCompletionEnergyDefect]
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hcompare' : (fun n ↦
      corrected n - certificate.transverse n - signedError n) =o[atTop]
        X := by
    simpa only [corrected, certificate, moving, X,
      SixNodePseudoOrbitFactorSequenceData.upperExceptionalMovingAdaptedCocycleCertificate_of_tailCocycle,
      movingScaledExceptionalAdaptedCocycleCertificate] using hcompare
  have hlower : ∀ᶠ n in atTop,
      -(X n / completion.energy) ≤ corrected n + |signedError n| :=
    eventually_neg_defect_div_le_corrected_add_abs_signedError_of_certificate
      completion.energy_pos hdefect certificate hcompare'
  apply sixNodeUpperExceptionalSummableCocycleWitness_of_radialCertificate
    hlam hblock hnonzero completion hcard N rho external hneutral hexternal
      (fun n ↦ corrected n + |signedError n|)
      (fun n ↦ |signedError n|) herror
  · simpa only [X, corrected] using hlower
  · refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
    intro n
    simp only [corrected,
      sixNodeUpperExceptionalCanonicalCorrectedFirstVariation,
      zero_mul, zero_add]
    ring_nf <;> simp

/-- Reflected continuity-rate radial closure. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicShear_isLittleO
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hshear : sixNodeLowerExceptionalDynamicFactorRootShearResidual
        hlam completion hcard factorData external =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n))) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external := by
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let moving : ℕ → ℝ :=
    sixNodeLowerExceptionalDynamicCanonicalTransverse
      hlam completion hcard N factorData external
  let corrected : ℕ → ℝ :=
    sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
      hlam completion hcard N sigma external
  let certificate :=
    factorData.lowerExceptionalMovingAdaptedCocycleCertificate_of_tailCocycle
      hlam hblock completion hcard external hneutral hexternal
        kappa epsilon C c hrho
        (factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
          hlam hblock hnonzero completion hcard)
        hkappa hepsilon hC hc hstep
  have hsigned :=
    factorData.exists_lowerExceptionalCanonicalSignedError_of_dynamicShear_isLittleO
      hlam hblock completion hcard external hrootSigma hshear
  let signedError : ℕ → ℝ := Classical.choose hsigned
  have herror : Summable (fun n ↦ |signedError n|) :=
    (Classical.choose_spec hsigned).1
  have hcompare := (Classical.choose_spec hsigned).2
  have hdefect : ∀ᶠ n in atTop, 0 ≤ X n :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp only [X, fiveNodeCompletionEnergyDefect]
      apply sub_nonneg.mpr
      apply ge_of_tendsto completion.energy_tendsto
      exact eventually_atTop.mpr
        ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hcompare' : (fun n ↦
      corrected n - certificate.transverse n - signedError n) =o[atTop]
        X := by
    simpa only [corrected, certificate, moving, X,
      SixNodePseudoOrbitFactorSequenceData.lowerExceptionalMovingAdaptedCocycleCertificate_of_tailCocycle,
      movingScaledExceptionalAdaptedCocycleCertificate] using hcompare
  have hlower : ∀ᶠ n in atTop,
      -(X n / completion.energy) ≤ corrected n + |signedError n| :=
    eventually_neg_defect_div_le_corrected_add_abs_signedError_of_certificate
      completion.energy_pos hdefect certificate hcompare'
  apply sixNodeLowerExceptionalSummableCocycleWitness_of_radialCertificate
    hlam hblock hnonzero completion hcard N sigma external hneutral hexternal
      (fun n ↦ corrected n + |signedError n|)
      (fun n ↦ |signedError n|) herror
  · simpa only [X, corrected] using hlower
  · refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
    intro n
    simp only [corrected,
      sixNodeLowerExceptionalCanonicalCorrectedFirstVariation,
      zero_mul, zero_add]
    ring_nf <;> simp

end

end ProofProject
