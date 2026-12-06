module

public import ProofProject.FiveNodeCompletionCanonicalRawClosure

@[expose] public section


/-!
# Five-node closure with the individual cocycle only on the pivot side

The source proof does not use an individual cocycle in both
one-sided alternatives. If the sixth root is to the right of the selected
pivot gap, the cocycle is needed only when all neutral modes lie to its
left. If they all lie to its right, they already lie on one common side of
the pivot interval and the checked moment-normal one-crossing argument
closes the branch. The upper-gap case is the reflection of this split.

This module gives that reduction. In particular, the remaining
transverse calculation is requested only in the configuration in which
every persistent neutral mode is on the pivot side of the sixth root, which
is exactly the hypothesis of the five-node estimates.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical multiplier data only in the two cocycle-dependent
one-sided configurations. -/
def FiveNodeCompletionPivotSideCanonicalRawInequalityData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  (mu 2 < alpha →
      (∀ k, FiveNodeCompletionNeutralIndex data k → lam k < alpha) →
        ∀ k ∈ threeStepCompletionNeutralIndices data,
          FiveNodeCompletionCanonicalRightRawInequality
            hlam data hcard alpha k) ∧
    (alpha < mu 2 →
      (∀ k, FiveNodeCompletionNeutralIndex data k → alpha < lam k) →
        ∀ k ∈ threeStepCompletionNeutralIndices data,
          FiveNodeCompletionCanonicalLeftRawInequality
            hlam data hcard alpha k)

/-- The source-exact case split: individual cocycles are consumed only
on the pivot side; the opposite one-sided alternative is closed directly by
the common-side moment-normal law. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_pivotSideCanonicalRawData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (hcanonical : FiveNodeCompletionPivotSideCanonicalRawInequalityData
      hlam data hcard alpha) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  intro honeSided w hw hwpos z hz
  let mu := orderedCompletionSpectrum hlam data hcard
  change
    (mu 2 < alpha →
        (∀ k, FiveNodeCompletionNeutralIndex data k → lam k < alpha) →
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            FiveNodeCompletionCanonicalRightRawInequality
              hlam data hcard alpha k) ∧
      (alpha < mu 2 →
        (∀ k, FiveNodeCompletionNeutralIndex data k → alpha < lam k) →
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            FiveNodeCompletionCanonicalLeftRawInequality
              hlam data hcard alpha k) at hcanonical
  have hneutralOfMem (k : ι)
      (hk : k ∈ threeStepCompletionNeutralIndices data) :
      FiveNodeCompletionNeutralIndex data k := by
    simpa [FiveNodeCompletionNeutralIndex,
      ThreeStepCompletionNeutralIndex] using
        (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
  have hselected :=
    fiveNodeCompletion_exists_selectedCocycleGap_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw hwpos
  dsimp only at hselected
  obtain ⟨ell, r, hbranch, hpivotIcc, hlaw⟩ := hselected
  rcases hbranch with hLower | hUpper
  · rcases hLower with ⟨rfl, rfl, halpha⟩
    rcases honeSided with hallLeft | hallRight
    · have hright := hcanonical.1 halpha hallLeft
      have hcanonicalFull : FiveNodeCompletionCanonicalRawInequalityData
          hlam data hcard alpha := by
        change
          (mu 2 < alpha →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalRightRawInequality
                  hlam data hcard alpha k) ∧
            (alpha < mu 2 →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalLeftRawInequality
                  hlam data hcard alpha k)
        refine ⟨fun _ ↦ hright, ?_⟩
        intro hcontra
        exact False.elim ((not_lt_of_ge halpha.le) hcontra)
      have hr :=
        fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData_at_positiveOmega
          hlam hblock hnonzero data hcard hfactor hneutral hw hwpos
            hcanonicalFull
      exact hr (Or.inl hallLeft) hw hwpos hz
    · have hside :
          ∀ k ∈ threeStepCompletionNeutralIndices data, mu 2 < lam k := by
        intro k hk
        exact halpha.trans (hallRight k (hneutralOfMem k hk))
      have hmom : FiveNodeCompletionMomentNormalEventuallyOriented
          hlam data hcard :=
        fiveNodeCompletion_momentNormalEventuallyOriented_of_clusterConormalSideLaw
          hlam hblock hnonzero data hcard hneutral (Or.inr hside) hlaw
      have hdrift :=
        fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormalEventuallyOriented
          hlam hblock hnonzero data hcard hmom
      exact
        (fiveNodeCompletionPositiveOmegaPivotRigidity_of_exactPivotDriftEventuallyOrientedAtZero
          hlam hblock hnonzero data hcard hdrift) hw hwpos hz
  · rcases hUpper with ⟨rfl, rfl, halpha⟩
    rcases honeSided with hallLeft | hallRight
    · have hside :
          ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < mu 2 := by
        intro k hk
        exact (hallLeft k (hneutralOfMem k hk)).trans halpha
      have hmom : FiveNodeCompletionMomentNormalEventuallyOriented
          hlam data hcard :=
        fiveNodeCompletion_momentNormalEventuallyOriented_of_clusterConormalSideLaw
          hlam hblock hnonzero data hcard hneutral (Or.inl hside) hlaw
      have hdrift :=
        fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormalEventuallyOriented
          hlam hblock hnonzero data hcard hmom
      exact
        (fiveNodeCompletionPositiveOmegaPivotRigidity_of_exactPivotDriftEventuallyOrientedAtZero
          hlam hblock hnonzero data hcard hdrift) hw hwpos hz
    · have hleft := hcanonical.2 halpha hallRight
      have hcanonicalFull : FiveNodeCompletionCanonicalRawInequalityData
          hlam data hcard alpha := by
        change
          (mu 2 < alpha →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalRightRawInequality
                  hlam data hcard alpha k) ∧
            (alpha < mu 2 →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalLeftRawInequality
                  hlam data hcard alpha k)
        refine ⟨?_, fun _ ↦ hleft⟩
        intro hcontra
        exact False.elim ((not_lt_of_ge halpha.le) hcontra)
      have hr :=
        fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData_at_positiveOmega
          hlam hblock hnonzero data hcard hfactor hneutral hw hwpos
            hcanonicalFull
      exact hr (Or.inr hallRight) hw hwpos hz

end

end ProofProject
