module

public import ProofProject.ThreeStepCompletionRetractionPositive
public import ProofProject.ThreeStepCompletionExactReturnLimits
public import ProofProject.SixNodeRegularPseudoOrbitRoots

@[expose] public section


/-!
# Labelled roots for a six-node completion pseudo-orbit

This module gives the short bridge available once the fixed-sheet cubic
signs are known eventually for both the ordered completion retraction and
its exact two-block return. After one common shift, both recovered
quadratics have labelled roots in the strict six-node rectangle. The
established regular-compact Lipschitz estimate then makes the
next-current versus exact-return root errors summable.

No boundary Taylor estimate is asserted here. In particular, this bridge
does not identify or bound the signed divided root increments of the exact
return.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- Positive canonical weights with the fixed-sheet cubic signs have a
strictly labelled factorization of their explicit recovered quadratic.
This is the pointwise choice lemma used for both the current and returned
weights below. -/
theorem exists_sixNodeExplicitRecoveredQuadratic_strictRootRectangle
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 < w i)
    (hsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam w)) :
    ∃ rho ∈ Ioo (lam 1) (lam 2),
      ∃ sigma ∈ Ioo (lam 3) (lam 4),
        sixNodeExplicitRecoveredQuadratic lam w =
          (X - C rho) * (X - C sigma) := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hw
  have hphaseSign : SixNodeFixedSheetCubicSigns lam phase.cubic := by
    rw [hphase.cubic_eq]
    exact hsign
  obtain ⟨rho, hrho, sigma, hsigma, hfactor⟩ :=
    hphase.exists_secondKind_rootRectangle hord hw hphaseSign
  exact ⟨rho, hrho, sigma, hsigma,
    (sixNodeExplicitRecoveredQuadratic_eq_secondKind
      hord.injective hphase).trans hfactor⟩

/-- Once current and exact-return fixed-sheet signs hold eventually, a
six-node ordered completion pseudo-orbit admits one shifted pair of labelled
root sequences for each side.  The discrepancy between the next current
roots and the exact-return roots is summable in both root coordinates.

The positivity of the exact return is derived from finite-time positivity of
the ordered retraction and the existing eventual three-phase nonvanishing
theorem; it is not an additional hypothesis. -/
theorem ThreeStepCompletionData.exists_shifted_current_return_rootSequences_with_summableErrors
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    (hcurrentSigns : ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns
        (orderedCompletionSpectrum hlam data hcard)
        (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)))
    (hreturnSigns : ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns
        (orderedCompletionSpectrum hlam data hcard)
        (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightReturn
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)))) :
    ∃ N : ℕ, ∃ rho sigma rhoReturn sigmaReturn : ℕ → ℝ,
      (∀ n, ∀ i : Fin 6,
        0 < orderedCompletionRetraction hlam data hcard (N + n) i) ∧
      (∀ n, ∀ i : Fin 6,
        0 < threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n)) i) ∧
      (∀ n, SixNodeFixedSheetCubicSigns
        (orderedCompletionSpectrum hlam data hcard)
        (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n)))) ∧
      (∀ n, SixNodeFixedSheetCubicSigns
        (orderedCompletionSpectrum hlam data hcard)
        (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightReturn
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard (N + n))))) ∧
      (∀ n, rho n ∈ Ioo
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)) ∧
      (∀ n, sigma n ∈ Ioo
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 4)) ∧
      (∀ n, rhoReturn n ∈ Ioo
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)) ∧
      (∀ n, sigmaReturn n ∈ Ioo
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 4)) ∧
      (∀ n,
        sixNodeExplicitRecoveredQuadratic
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard (N + n)) =
          (X - C (rho n)) * (X - C (sigma n))) ∧
      (∀ n,
        sixNodeExplicitRecoveredQuadratic
            (orderedCompletionSpectrum hlam data hcard)
            (threeStepWeightReturn
              (orderedCompletionSpectrum hlam data hcard)
              (orderedCompletionRetraction hlam data hcard (N + n))) =
          (X - C (rhoReturn n)) * (X - C (sigmaReturn n))) ∧
      Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam data hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hspectralWeightNonzero :
      ∀ k i, spectralWeight (y k) i ≠ 0 := by
    intro k i
    simp only [spectralWeight, pow_ne_zero_iff two_ne_zero]
    exact hnonzero k i
  have hwPos (n : ℕ) (i : Fin 6) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam hspectralWeightNonzero hcard n i
  have hthreePhase :=
    data.eventually_ordered_retraction_three_phase_eval_ne_zero
      hlam hblock hcard
  obtain ⟨delta, energy, hdelta, henergy, htransition⟩ :=
    data.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hreturnPos : ∀ᶠ n in atTop, ∀ i : Fin 6,
      0 < threeStepWeightReturn mu (w n) i := by
    filter_upwards [hthreePhase] with n hn
    have hH₀ : 0 < threeStepWeightEnergy mu (w n) :=
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective (hwPos n)
    have hw₁ : ∀ i : Fin 6,
        0 < threeStepWeightMap mu (w n) i := by
      intro i
      exact threeStepWeightMap_pos (hwPos n i) (hn.1 i) hH₀
    have hH₁ : 0 < threeStepWeightEnergy mu
        (threeStepWeightMap mu (w n)) :=
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw₁
    intro i
    exact threeStepWeightMap_pos (hw₁ i) (hn.2.1 i) hH₁
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hcurrentSigns.and (hreturnSigns.and
      (hreturnPos.and (hthreePhase.and htransition))))
  let wTail : ℕ → Fin 6 → ℝ := fun n ↦ w (N + n)
  have htail (n : ℕ) :
      SixNodeFixedSheetCubicSigns mu
          (sixNodeCanonicalCubic mu (wTail n)) ∧
      SixNodeFixedSheetCubicSigns mu
          (sixNodeCanonicalCubic mu
            (threeStepWeightReturn mu (wTail n))) ∧
      (∀ i : Fin 6, 0 < threeStepWeightReturn mu (wTail n) i) ∧
      ((∀ i : Fin 6,
          threeStepWeightEval mu (wTail n) (mu i) ≠ 0) ∧
        (∀ i : Fin 6,
          threeStepWeightEval mu
            (threeStepWeightMap mu (wTail n)) (mu i) ≠ 0) ∧
        ∀ i : Fin 6,
          threeStepWeightEval mu
            (threeStepWeightReturn mu (wTail n)) (mu i) ≠ 0) ∧
      wTail n ∈ threeStepWeightTransitionCompact mu delta energy ∧
      threeStepWeightReturn mu (wTail n) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    simpa only [mu, w, wTail] using
      hN (N + n) (Nat.le_add_right N n)
  have hcurrentRoots (n : ℕ) :
      ∃ r ∈ Ioo (mu 1) (mu 2), ∃ s ∈ Ioo (mu 3) (mu 4),
        sixNodeExplicitRecoveredQuadratic mu (wTail n) =
          (X - C r) * (X - C s) :=
    exists_sixNodeExplicitRecoveredQuadratic_strictRootRectangle
      hord (hwPos (N + n)) (htail n).1
  have hreturnRoots (n : ℕ) :
      ∃ r ∈ Ioo (mu 1) (mu 2), ∃ s ∈ Ioo (mu 3) (mu 4),
        sixNodeExplicitRecoveredQuadratic mu
            (threeStepWeightReturn mu (wTail n)) =
          (X - C r) * (X - C s) :=
    exists_sixNodeExplicitRecoveredQuadratic_strictRootRectangle
      hord (htail n).2.2.1 (htail n).2.1
  choose rho hrho sigma hsigma hfactor using hcurrentRoots
  choose rhoReturn hrhoReturn sigmaReturn hsigmaReturn hfactorReturn using
    hreturnRoots
  have hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn mu (w n))) := by
    simpa only [w, mu] using
      data.ordered_retraction_pseudodefect_summable hlam hcard
  have hdefectTail : Summable (fun n ↦
      dist (wTail (n + 1))
        (threeStepWeightReturn mu (wTail n))) := by
    have hs := (summable_nat_add_iff N).2 hdefect
    simpa [wTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  have hrootErrors :
      Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) := by
    apply summable_sixNode_rootErrors_of_regular_weight_pseudoorbit
      (w := wTail) hord hdelta henergy
    · exact Filter.Eventually.of_forall fun n ↦
        (htail (n + 1)).2.2.2.2.1.1
    · exact Filter.Eventually.of_forall fun n ↦
        (htail n).2.2.2.2.2.1
    · exact hdefectTail
    · exact fun n ↦ ⟨(hrho n).1.le, (hrho n).2.le⟩
    · exact fun n ↦ ⟨(hsigma n).1.le, (hsigma n).2.le⟩
    · exact fun n ↦ ⟨(hrhoReturn n).1.le, (hrhoReturn n).2.le⟩
    · exact fun n ↦ ⟨(hsigmaReturn n).1.le, (hsigmaReturn n).2.le⟩
    · exact hfactor
    · exact hfactorReturn
  refine ⟨N, rho, sigma, rhoReturn, sigmaReturn, ?_, ?_, ?_, ?_,
    hrho, hsigma, hrhoReturn, hsigmaReturn, hfactor, hfactorReturn,
    hrootErrors.1, hrootErrors.2⟩
  · intro n i
    exact hwPos (N + n) i
  · intro n i
    exact (htail n).2.2.1 i
  · intro n
    exact (htail n).1
  · intro n
    exact (htail n).2.1

end

end ProofProject
