module

public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceRootBudget
public import ProofProject.SixNodeCompletionOrbitRootBridge

@[expose] public section


/-!
# Completion closure from the dynamic-primary sampler

The exceptional-face sampler retains more information than the ordinary
neutral-tail input: after a completion-tail restriction it supplies a
quantitative current/return normal form together with convergence of both
sampled primary coefficients.  This file forgets the coefficient tracking
and transports the normal form across the harmless reassociation of the
completion index.

It also records the exact neutral-free bridge used by the final card-six
assembly: convergence of the signed even orbit implies the labelled-root
budget conclusion for every admissible factor sequence.
-/

namespace ProofProject

noncomputable section

open Filter
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

private theorem SixNodePseudoOrbitFactorSequenceData.castWeight_cancel
    {mu : Fin 6 → ℝ} {w₁ w₂ : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (h₁₂ : w₁ = w₂) (h₂₁ : w₂ = w₁)
    (data : SixNodePseudoOrbitFactorSequenceData
      mu w₂ rho sigma rhoReturn sigmaReturn) :
    (data.castWeight h₁₂).castWeight h₂₁ = data := by
  subst w₁
  rfl

/-- The dynamic-primary completion-tail sampler strictly contains the
ordinary neutral-tail `huniform` package. -/
theorem SixNodeCompletionDynamicPrimaryTailSampler.exists_shift_uniform
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ M : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (factorData.shift M)) := by
  obtain ⟨M, uniform, _hlower, _hupper⟩ := sampler factorData
  let hForward :
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        ((N + M) + n)) =
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        (N + (M + n))) := by
    funext n
    rw [Nat.add_assoc]
  let hBackward :
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        (N + (M + n))) =
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        ((N + M) + n)) := by
    funext n
    rw [Nat.add_assoc]
  let uniformShift : UniformCurrentReturnRootNormalForm hord
      ((factorData.completionTail hlam completion hcard M).castWeight
        hBackward) :=
    UniformCurrentReturnRootNormalForm.castWeight hord hBackward uniform
  have hCompletion :
      factorData.completionTail hlam completion hcard M =
        (factorData.shift M).castWeight hForward := by
    unfold SixNodePseudoOrbitFactorSequenceData.completionTail
    rfl
  have hData :
      (factorData.completionTail hlam completion hcard M).castWeight
          hBackward =
        factorData.shift M := by
    rw [hCompletion]
    exact SixNodePseudoOrbitFactorSequenceData.castWeight_cancel
      hForward hBackward (factorData.shift M)
  rw [hData] at uniformShift
  exact ⟨M, ⟨uniformShift⟩⟩

/-- Neutral-free convergence of the signed even orbit discharges the
labelled-root budget branch required by the common card-six case split. -/
theorem sixNodeCompletionNeutralFreeRootBudgets_of_evenOrbit
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (heven : ¬(threeStepCompletionNeutralIndices completion).Nonempty →
      ∃ u : iota → ℝ,
        Tendsto (fun n ↦ y (2 * n)) atTop (nhds u)) :
    ¬(threeStepCompletionNeutralIndices completion).Nonempty →
      SixNodeCompletionRootConvergenceFromBudgets
        hlam completion hcard := by
  intro hneutral
  obtain ⟨u, hu⟩ := heven hneutral
  exact sixNodeCompletionRootConvergenceFromBudgets_of_evenOrbit_tendsto
    hlam hblock hnonzero completion hcard hu

/-- The geometrically sharpened lower-face/upper-face package constructed
by the compactness reducer supplies Singer's undirected unique-zero
provider. Its two-face field is definitionally Singer's separate
two-zero provider. -/
theorem SixNodeCompletionNeutralOneFaceTwoFaceForwardInputs.toProviders
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (inputs : SixNodeCompletionNeutralOneFaceTwoFaceForwardInputs
      hlam completion hcard) :
    SixNodeCompletionOneFaceForwardProvider hlam completion hcard ∧
      SixNodeCompletionTwoFaceReturnTransverseProductProvider
        hlam completion hcard := by
  constructor
  · intro N rho sigma rhoReturn sigmaReturn factorData base hw cluster
      hunique
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    have hord : SixNodeStrictOrder
        (orderedCompletionSpectrum hlam completion hcard) :=
      ⟨hmono (by decide), hmono (by decide), hmono (by decide),
        hmono (by decide), hmono (by decide)⟩
    rcases cluster.uniqueZero_face_dichotomy hord hunique with h | h
    · exact inputs.lowerFace N rho sigma rhoReturn sigmaReturn factorData
        base hw cluster h.1 h.2
    · exact inputs.upperFace N rho sigma rhoReturn sigmaReturn factorData
        base hw cluster h.1 h.2
  · exact inputs.twoFace

end

end ProofProject
