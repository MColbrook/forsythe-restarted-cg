module

public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceCaseSplit

@[expose] public section


/-!
# Geometry of a unique completion face

The one-face branch isolated by the neutral compactness split has a sharper
form than merely saying that the limiting weight has one zero coordinate.
The exact fixed-pair recovery identity forces that zero to be an endpoint of
one recovered-root interval.  Uniqueness then forces the opposite recovered
root to lie strictly inside its interval.

This geometric case split applies to a one-loss returned-normal germ.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- At a fixed pair with exactly one zero weight, precisely one recovered
root is on a spectral face, and the opposite root is strictly interior.

The two alternatives are oriented by recovered root rather
than by the zero index.  Thus a lower-face germ and its reflected upper-face
analogue can be supplied independently. -/
theorem SixNodeCompletionClusterFixedPairData.uniqueZero_face_dichotomy
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hunique : ∃! i : Fin 6, w i = 0) :
    (((d.lowerRoot = mu 1 ∨ d.lowerRoot = mu 2) ∧
        d.upperRoot ∈ Ioo (mu 3) (mu 4)) ∨
      (d.lowerRoot ∈ Ioo (mu 1) (mu 2) ∧
        (d.upperRoot = mu 3 ∨ d.upperRoot = mu 4))) := by
  rcases hunique with ⟨alpha, halpha, halphaUnique⟩
  have hzeroUnique {i j : Fin 6} (hi : w i = 0) (hj : w j = 0) : i = j := by
    exact (halphaUnique i hi).trans (halphaUnique j hj).symm
  have lowerFaceOppositeInterior
      {gamma : Fin 6} (hgamma : gamma = 1 ∨ gamma = 2)
      (hlower : d.lowerRoot = mu gamma) :
      d.upperRoot ∈ Ioo (mu 3) (mu 4) := by
    have hgammaZero : w gamma = 0 :=
      (d.zero_iff gamma).2 (Or.inl hlower.symm)
    have hupper3 : d.upperRoot ≠ mu 3 := by
      intro h
      have h3zero : w 3 = 0 :=
        (d.zero_iff 3).2 (Or.inr h.symm)
      have hgamma3 : gamma = 3 := hzeroUnique hgammaZero h3zero
      rcases hgamma with rfl | rfl <;> omega
    have hupper4 : d.upperRoot ≠ mu 4 := by
      intro h
      have h4zero : w 4 = 0 :=
        (d.zero_iff 4).2 (Or.inr h.symm)
      have hgamma4 : gamma = 4 := hzeroUnique hgammaZero h4zero
      rcases hgamma with rfl | rfl <;> omega
    exact ⟨lt_of_le_of_ne d.upperRoot_mem.1 (Ne.symm hupper3),
      lt_of_le_of_ne d.upperRoot_mem.2 hupper4⟩
  by_cases hlower1 : d.lowerRoot = mu 1
  · exact Or.inl ⟨Or.inl hlower1,
      lowerFaceOppositeInterior (Or.inl rfl) hlower1⟩
  by_cases hlower2 : d.lowerRoot = mu 2
  · exact Or.inl ⟨Or.inr hlower2,
      lowerFaceOppositeInterior (Or.inr rfl) hlower2⟩
  have hlowerInterior : d.lowerRoot ∈ Ioo (mu 1) (mu 2) :=
    ⟨lt_of_le_of_ne d.lowerRoot_mem.1 (Ne.symm hlower1),
      lt_of_le_of_ne d.lowerRoot_mem.2 hlower2⟩
  by_cases hupper3 : d.upperRoot = mu 3
  · exact Or.inr ⟨hlowerInterior, Or.inl hupper3⟩
  by_cases hupper4 : d.upperRoot = mu 4
  · exact Or.inr ⟨hlowerInterior, Or.inr hupper4⟩
  have hupperInterior : d.upperRoot ∈ Ioo (mu 3) (mu 4) :=
    ⟨lt_of_le_of_ne d.upperRoot_mem.1 (Ne.symm hupper3),
      lt_of_le_of_ne d.upperRoot_mem.2 hupper4⟩
  rcases (d.zero_iff alpha).1 halpha with halphaLower | halphaUpper
  · rcases hord with ⟨h01, h12, h23, h34, h45⟩
    fin_cases alpha <;> simp_all <;> linarith
  · rcases hord with ⟨h01, h12, h23, h34, h45⟩
    fin_cases alpha <;> simp_all <;> linarith

namespace SixNodePseudoOrbitFactorSequenceData

/-- Neutral compactness reduction using a lower-face theorem and its
reflected upper-face theorem. Each requires the opposite root to be strictly
interior;
the existing input remains confined to two-face
clusters. -/
theorem
    eventually_forward_of_neutralCompletion_lowerFace_upperFace_twoFace_split
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hlowerFace : ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base Filter.atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      (cluster.lowerRoot =
          orderedCompletionSpectrum hlam completion hcard 1 ∨
        cluster.lowerRoot =
          orderedCompletionSpectrum hlam completion hcard 2) →
      cluster.upperRoot ∈ Ioo
          (orderedCompletionSpectrum hlam completion hcard 3)
          (orderedCompletionSpectrum hlam completion hcard 4) →
        Nonempty (SixNodeClusterSubsequenceForwardData factorData base))
    (hupperFace : ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base Filter.atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      cluster.lowerRoot ∈ Ioo
          (orderedCompletionSpectrum hlam completion hcard 1)
          (orderedCompletionSpectrum hlam completion hcard 2) →
      (cluster.upperRoot =
          orderedCompletionSpectrum hlam completion hcard 3 ∨
        cluster.upperRoot =
          orderedCompletionSpectrum hlam completion hcard 4) →
        Nonempty (SixNodeClusterSubsequenceForwardData factorData base))
    (htwo : ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base Filter.atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      (∃ gamma beta : Fin 6,
        gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0) →
        Nonempty (SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
          hlam completion hcard cluster)) :
    (∀ᶠ n in Filter.atTop, 0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n) ∧
      ∀ᶠ n in Filter.atTop, 0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n := by
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard) :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  apply factorData.eventually_forward_of_neutralCompletion_oneFace_twoFace_split
    hlam hblock hnonzero completion hcard hneutral
  · intro base hw cluster hunique
    rcases cluster.uniqueZero_face_dichotomy hord hunique with h | h
    · exact hlowerFace base hw cluster h.1 h.2
    · exact hupperFace base hw cluster h.1 h.2
  · exact htwo

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
