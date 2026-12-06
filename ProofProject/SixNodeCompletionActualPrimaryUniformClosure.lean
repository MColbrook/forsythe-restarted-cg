module

public import ProofProject.SixNodeCompletionCompactActualPrimaryUniformity

@[expose] public section


/-!
# Completion closure from uniform actual-primary cluster data

This module gives the consumers of the compactness bridges in
`SixNodeCompletionCompactActualPrimaryUniformity`. In particular, a
locally uniform cluster construction or one finite signed-endpoint family
now produces the completion-wide actual-primary tail sampler; no
additional compatible choice of coefficient sequences is required.

The declarations use either locally uniform colon data or a finite family
of local colon data.
-/

namespace ProofProject

noncomputable section

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- A pre-subsequence transverse bound is the complete clusterwise input
needed by the choice-free diagonal sampler. -/
theorem
    SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider :
      SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
        hlam completion hcard) :
    SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord :=
  SixNodeCompletionClusterwiseActualPrimaryWitnessProvider.toActualPrimaryTailSampler
    provider.toWitnessProvider hord

/-- Locally uniform colon charts on the compact cluster set give the exact
actual-primary completion sampler after finite-subcover uniformization. -/
theorem
    SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider :
      SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider
        hlam completion hcard) :
    SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord :=
  SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
    hord provider.toUniformlyBoundedProvider

/-- A single finite signed-endpoint colon family, with sampling on every convergent cluster subsequence, gives the exact
completion-wide actual-primary sampler. -/
theorem
    SixNodeCompletionFiniteFamilyActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider : SixNodeCompletionFiniteFamilyActualPrimarySubsequenceProvider
      B E hlam completion hcard) :
    SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord :=
  SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
    hord provider.toUniformlyBoundedProvider

/-- Compact-parametric transverse coefficients are likewise sufficient;
the primary choices may still depend on the convergent subsequence. -/
theorem
    SixNodeCompletionCompactTransverseActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
    {X : Type*} [TopologicalSpace X]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider :
      SixNodeCompletionCompactTransverseActualPrimarySubsequenceProvider
        X hlam completion hcard) :
    SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord :=
  SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
    hord provider.toUniformlyBoundedProvider

/-- Completion consumer for locally uniform actual-primary
cluster charts. -/
theorem
    sixNodeCompletionDynamicPrimaryTailSampler_of_locallyUniformActualPrimarySubsequenceProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider :
      SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider
        hlam completion hcard) :
    SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord :=
  sixNodeCompletionDynamicPrimaryTailSampler_of_actualPrimaryTailSampler
    hlam hblock completion hcard hord
      (SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
        hord provider)

/-- Completion consumer for a finite-family actual-primary
construction. -/
theorem
    sixNodeCompletionDynamicPrimaryTailSampler_of_finiteFamilyActualPrimarySubsequenceProvider
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider : SixNodeCompletionFiniteFamilyActualPrimarySubsequenceProvider
      B E hlam completion hcard) :
    SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord :=
  sixNodeCompletionDynamicPrimaryTailSampler_of_actualPrimaryTailSampler
    hlam hblock completion hcard hord
      (SixNodeCompletionFiniteFamilyActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
        hord provider)

end

end ProofProject
