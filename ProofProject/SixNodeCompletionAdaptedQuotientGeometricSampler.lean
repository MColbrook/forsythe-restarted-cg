module

public import ProofProject.SixNodeCompletionAdaptedQuotientGeometricIncrements
public import ProofProject.SixNodeCompletionAdaptedQuotientSeparatedRootBudget

@[expose] public section


/-!
# Completion-tail sampler to geometric increments

The bounded normal-form sampler is intentionally allowed to discard a finite
prefix. The pointwise geometric estimates are therefore first obtained for
the completion tail and then transported back to the original labelled-root
sequences. This module gives that finite-prefix bookkeeping once, without
strengthening the sampler interface.
-/

namespace ProofProject

noncomputable section

open Filter
open SixNodePseudoOrbitFactorSequenceData

set_option maxHeartbeats 1200000

/-- A bounded completion-tail normal form gives both actual labelled-root
increments at their respective parameter scales on the original
sequence. -/
theorem SixNodeCompletionBoundedNormalFormTailSampler.exists_eventually_rootIncrements_le_AdaptedQuotientParameterScales
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ Crho Csigma : ℝ, 0 ≤ Crho ∧ 0 ≤ Csigma ∧
      (∀ᶠ n in atTop,
        |rho (n + 1) - rho n| ≤ Crho *
          sixNodeLowerExceptionalAdaptedQuotientParameterScale
            hlam completion hcard N factorData n) ∧
      ∀ᶠ n in atTop,
        |sigma (n + 1) - sigma n| ≤ Csigma *
          sixNodeUpperExceptionalAdaptedQuotientParameterScale
            hlam completion hcard N factorData n := by
  obtain ⟨M, uniform, B, hB, hcoeffRho, hcoeffSigma⟩ := sampler factorData
  let factorM := factorData.completionTail hlam completion hcard M
  obtain ⟨Crho, hCrho, hrhoM⟩ :=
    factorM.exists_eventually_abs_rho_succ_sub_rho_le_lowerAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform
        ⟨B, hB, Eventually.of_forall hcoeffRho⟩
  obtain ⟨Csigma, hCsigma, hsigmaM⟩ :=
    factorM.exists_eventually_abs_sigma_succ_sub_sigma_le_upperAdaptedQuotientParameterScale
      hlam hblock completion hcard hord uniform
        ⟨B, hB, Eventually.of_forall hcoeffSigma⟩
  have hrhoShift : ∀ᶠ n in atTop,
      |rho (M + n + 1) - rho (M + n)| ≤ Crho *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData (M + n) := by
    simpa only [factorM,
      completionTail_lowerExceptionalAdaptedQuotientParameterScale,
      Nat.add_assoc] using hrhoM
  have hsigmaShift : ∀ᶠ n in atTop,
      |sigma (M + n + 1) - sigma (M + n)| ≤ Csigma *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData (M + n) := by
    simpa only [factorM,
      completionTail_upperExceptionalAdaptedQuotientParameterScale,
      Nat.add_assoc] using hsigmaM
  obtain ⟨Krho, hKrho⟩ := eventually_atTop.mp hrhoShift
  obtain ⟨Ksigma, hKsigma⟩ := eventually_atTop.mp hsigmaShift
  refine ⟨Crho, Csigma, hCrho, hCsigma, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨M + Krho, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ n)
    have hk : Krho ≤ k := by omega
    simpa only [Nat.add_assoc] using hKrho k hk
  · refine eventually_atTop.mpr ⟨M + Ksigma, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ n)
    have hk : Ksigma ≤ k := by omega
    simpa only [Nat.add_assoc] using hKsigma k hk

end

end ProofProject
