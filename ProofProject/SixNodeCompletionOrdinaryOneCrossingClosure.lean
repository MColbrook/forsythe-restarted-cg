module

public import ProofProject.SixNodeCompletionExternalMovingRootConormalLaw
public import ProofProject.SixNodeCompletionOuterFaceConormalReduction
public import ProofProject.SixNodeCompletionSameFaceTransverse
public import ProofProject.SixNodeCompletionCompactMovingTwoFaceFamily
public import ProofProject.SixNodeCompletionFactorSequenceShift
public import ProofProject.SixNodeCompletionLobeRootTransport
public import ProofProject.SixNodeCompletionRootRecovery
public import ProofProject.SixNodeCompletionLowerExceptionalCocycle
public import ProofProject.SixNodePairedNeutralClusterExclusion

@[expose] public section


/-!
# Ordinary one-crossing closure for a six-node completion

The endpoint-safe moving conormal laws give a labelled-root limit whenever
all persistent neutral nodes lie on the favourable side of that root. This
file composes those componentwise limits with the lobe
transport and completion recovery.

The two outer-lobe theorems stop at precisely the exceptional
horizontal face from the exceptional-face estimates: a left-lobe tail is closed unless the upper root
converges to `mu 4`, and the reflected right-lobe tail is closed unless the
lower root converges to `mu 1`. Thus no boundary assertion is hidden in a
new interface.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every neutral external index of a six-node completion lies in exactly
one of the three negative nodal lobes.  This is the index-level form needed
for the finite neutral-set case split below. -/
theorem ThreeStepCompletionData.ordered_sixNode_neutral_mem_negativeLobes
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex completion external) :
    lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 0)
        (orderedCompletionSpectrum hlam completion hcard 1) ∨
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 2)
        (orderedCompletionSpectrum hlam completion hcard 3) ∨
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 4)
        (orderedCompletionSpectrum hlam completion hcard 5) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hnodal := completion.ordered_sixNode_nodal_eval_neutral
    hlam hcard hneutral
  have hneg : (sixNodeNodalPolynomial mu).eval (lam external) < 0 := by
    change (sixNodeNodalPolynomial
      (orderedCompletionSpectrum hlam completion hcard)).eval
        (lam external) < 0
    rw [hnodal]
    linarith [completion.energy_pos]
  simpa only [mu] using
    (sixNode_mem_negativeLobes_of_nodal_eval_neg hord hneg)

namespace SixNodePseudoOrbitFactorSequenceData

/-- If every persistent neutral node is in the middle negative lobe, the
two endpoint conormal laws apply simultaneously.  The two labelled roots
therefore converge, and the standard completion recovery gives the exact
even/odd orbit convergence conclusion. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_shifted_completion_middleNeutral_movingConormalLaws
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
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
    (hmiddle : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 2)
        (orderedCompletionSpectrum hlam completion hcard 3))
    (hlowerLaw : SixNodeCompletionLowerMovingClusterConormalLaw
      hlam completion hcard N rho)
    (hupperLaw : SixNodeCompletionUpperMovingClusterConormalLaw
      hlam completion hcard N sigma)
    (hlowerCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    (hupperCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨_hrhoVariation, rhoStar, _hrhoMem, hrho⟩ :=
    factorData.lowerRoot_tendsto_of_completion_movingConormalLaw
      hblock hnonzero hneutral
        (fun k hk ↦ (hmiddle k hk).1)
        hlowerLaw hlowerCoreForward uniform hrootRho
  obtain ⟨_hsigmaVariation, sigmaStar, _hsigmaMem, hsigma⟩ :=
    factorData.upperRoot_tendsto_of_completion_movingConormalLaw
      hblock hnonzero hneutral
        (fun k hk ↦ (hmiddle k hk).2)
        hupperLaw hupperCoreForward uniform hrootSigma
  exact
    threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
      hlam hblock hnonzero completion hcard factorData hrho hsigma

/-- A left-lobe neutral mode and absence of right-lobe forcing make the
upper root converge by one crossing. If its limit is not the exceptional
top face, lobe transport forces the lower root to `mu 2` and closes the
orbit. The only alternative retained by the conclusion is the face `sigma -> mu 4`. -/
theorem
    threeStepOrbit_even_odd_tendsto_or_upperExceptionalFace_of_shifted_completion_leftNeutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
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
    (hupperSide : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    {externalLeft : ι}
    (hneutralLeft : ThreeStepCompletionNeutralIndex completion externalLeft)
    (hleft : lam externalLeft ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hupperLaw : SixNodeCompletionUpperMovingClusterConormalLaw
      hlam completion hcard N sigma)
    (hupperCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    (∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v)) ∨
      Tendsto sigma atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
  obtain ⟨_hsigmaVariation, sigmaStar, hsigmaMem, hsigma⟩ :=
    factorData.upperRoot_tendsto_of_completion_movingConormalLaw
      hblock hnonzero hneutral hupperSide hupperLaw hupperCoreForward
        uniform hrootSigma
  by_cases hface : sigmaStar =
      orderedCompletionSpectrum hlam completion hcard 4
  · right
    simpa only [hface] using hsigma
  · left
    have hsigmaLt : sigmaStar <
        orderedCompletionSpectrum hlam completion hcard 4 :=
      lt_of_le_of_ne hsigmaMem.2 hface
    have hrho :=
      completion.shifted_lowerRoot_tendsto_upperEndpoint_of_leftNeutral
        hlam hblock hnonzero hcard factorData hneutralLeft hleft hsigma
          hsigmaLt
    exact
      threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
        hlam hblock hnonzero completion hcard factorData hrho hsigma

/-- Reflected ordinary outer-lobe closure.  A right-lobe neutral mode and
absence of left-lobe forcing close the orbit unless the lower root converges
to the exceptional bottom face `mu 1`. -/
theorem
    threeStepOrbit_even_odd_tendsto_or_lowerExceptionalFace_of_shifted_completion_rightNeutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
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
    (hlowerSide : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    {externalRight : ι}
    (hneutralRight : ThreeStepCompletionNeutralIndex completion externalRight)
    (hright : lam externalRight ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hlowerLaw : SixNodeCompletionLowerMovingClusterConormalLaw
      hlam completion hcard N rho)
    (hlowerCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    (∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v)) ∨
      Tendsto rho atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
  obtain ⟨_hrhoVariation, rhoStar, hrhoMem, hrho⟩ :=
    factorData.lowerRoot_tendsto_of_completion_movingConormalLaw
      hblock hnonzero hneutral hlowerSide hlowerLaw hlowerCoreForward
        uniform hrootRho
  by_cases hface : rhoStar =
      orderedCompletionSpectrum hlam completion hcard 1
  · right
    simpa only [hface] using hrho
  · left
    have hrhoGt : orderedCompletionSpectrum hlam completion hcard 1 <
        rhoStar :=
      lt_of_le_of_ne hrhoMem.1 (Ne.symm hface)
    have hsigma :=
      completion.shifted_upperRoot_tendsto_lowerEndpoint_of_rightNeutral
        hlam hblock hnonzero hcard factorData hneutralRight hright hrho
          hrhoGt
    exact
      threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
        hlam hblock hnonzero completion hcard factorData hrho hsigma

/-- Exhaust the finite persistent-neutral set. The two-outer-lobe case is
already closed by the paired cocycle. The middle-only case is closed by
the two conormal laws. A single outer side is closed by lobe transport,
apart from the exceptional face supplied separately.

This theorem is intentionally stated for one already extracted and shifted
canonical factor sequence. Consequently its only residual hypotheses are
the neutral-free completion conclusion and the two exact exceptional-face
conclusions; there is no additional chart or case-selection interface. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_shifted_completion_neutralCaseSplit
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hlowerLaw : SixNodeCompletionLowerMovingClusterConormalLaw
      hlam completion hcard N rho)
    (hupperLaw : SixNodeCompletionUpperMovingClusterConormalLaw
      hlam completion hcard N sigma)
    (hlowerCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    (hupperCoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (hneutralFree :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        ∃ u v : ι → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    (hupperExceptional :
      Tendsto sigma atTop
          (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
        ∃ u v : ι → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    (hlowerExceptional :
      Tendsto rho atTop
          (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
        ∃ u v : ι → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let T := threeStepCompletionNeutralIndices completion
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have h12 : mu 1 < mu 2 := hmono (by decide)
  have h23 : mu 2 < mu 3 := hmono (by decide)
  have h34 : mu 3 < mu 4 := hmono (by decide)
  by_cases hT : T.Nonempty
  · by_cases hL : ∃ k, k ∈ T ∧ lam k ∈ Ioo (mu 0) (mu 1)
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
        exact
          threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_two_outer_neutral
            hlam hblock hnonzero completion hcard hneutralLeft hneutralRight
              (by simpa only [mu] using hleft)
              (by simpa only [mu] using hright)
      · have hupperSide : ∀ k ∈ threeStepCompletionNeutralIndices completion,
            lam k < orderedCompletionSpectrum hlam completion hcard 3 := by
          intro k hk
          have hneutralK :=
            mem_threeStepCompletionNeutralIndices_iff completion k |>.1 hk
          have hlobes :=
            completion.ordered_sixNode_neutral_mem_negativeLobes
              hlam hcard hneutralK
          rcases hlobes with hkL | hkM | hkR
          · exact hkL.2.trans (h12.trans h23)
          · exact hkM.2
          · exfalso
            apply hR
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkR⟩
        have hordinary :=
          factorData.threeStepOrbit_even_odd_tendsto_or_upperExceptionalFace_of_shifted_completion_leftNeutral
            hlam hblock hnonzero completion hcard hT hupperSide
              hneutralLeft (by simpa only [mu] using hleft)
              hupperLaw hupperCoreForward uniform hrootSigma
        exact hordinary.elim id hupperExceptional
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
          have hlobes :=
            completion.ordered_sixNode_neutral_mem_negativeLobes
              hlam hcard hneutralK
          rcases hlobes with hkL | hkM | hkR
          · exfalso
            apply hL
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkL⟩
          · exact hkM.1
          · exact h23.trans (h34.trans hkR.1)
        have hordinary :=
          factorData.threeStepOrbit_even_odd_tendsto_or_lowerExceptionalFace_of_shifted_completion_rightNeutral
            hlam hblock hnonzero completion hcard hT hlowerSide
              hneutralRight (by simpa only [mu] using hright)
              hlowerLaw hlowerCoreForward uniform hrootRho
        exact hordinary.elim id hlowerExceptional
      · have hmiddle : ∀ k ∈ threeStepCompletionNeutralIndices completion,
            lam k ∈ Ioo
              (orderedCompletionSpectrum hlam completion hcard 2)
              (orderedCompletionSpectrum hlam completion hcard 3) := by
          intro k hk
          have hneutralK :=
            mem_threeStepCompletionNeutralIndices_iff completion k |>.1 hk
          have hlobes :=
            completion.ordered_sixNode_neutral_mem_negativeLobes
              hlam hcard hneutralK
          rcases hlobes with hkL | hkM | hkR
          · exfalso
            apply hL
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkL⟩
          · simpa only [mu] using hkM
          · exfalso
            apply hR
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkR⟩
        exact
          factorData.threeStepOrbit_even_odd_tendsto_of_shifted_completion_middleNeutral_movingConormalLaws
            hlam hblock hnonzero completion hcard hT hmiddle hlowerLaw
              hupperLaw hlowerCoreForward hupperCoreForward uniform
              hrootRho hrootSigma
  · apply hneutralFree
    simpa only [T] using hT

/-- Tail-stable form of the finite neutral-set case split.  This is the
exact adapter needed by the signed-endpoint construction, which supplies a
uniform current/return normal form only after discarding one further finite
prefix of an already extracted completion factor sequence.

The conormal laws are applied before that second shift to obtain eventual
one-sidedness.  The componentwise tail consumers then use the shifted normal
form without coercing a dependent factor chain across reassociated indices.
At either exceptional face, the neutral index already selected by the finite
lobe split supplies the corresponding reduced-cocycle witness. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_shifted_completion_neutralCaseSplit_of_exists_shift_uniform
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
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
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (hneutralFree :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        ∃ u v : ι → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    (hupperExceptionalWitness :
      ∀ external,
        ThreeStepCompletionNeutralIndex completion external →
          lam external ∈ Ioo
              (orderedCompletionSpectrum hlam completion hcard 0)
              (orderedCompletionSpectrum hlam completion hcard 1) →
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
            Tendsto rho atTop
                (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
              Nonempty (SixNodeLowerExceptionalSummableCocycleWitness
                hlam completion hcard N sigma external)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let T := threeStepCompletionNeutralIndices completion
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have h12 : mu 1 < mu 2 := hmono (by decide)
  have h23 : mu 2 < mu 3 := hmono (by decide)
  have h34 : mu 3 < mu 4 := hmono (by decide)
  obtain ⟨hweightedRho, hweightedSigma⟩ :=
    completion.shifted_sixNode_weightedIncomingNormals_summable
      hlam hblock hcard factorData
  obtain ⟨hlowerOuterResponse, hupperOuterResponse⟩ :=
    factorData.actualOuterMovingResponses hblock hnonzero
  by_cases hT : T.Nonempty
  · by_cases hL : ∃ k, k ∈ T ∧ lam k ∈ Ioo (mu 0) (mu 1)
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
        exact
          threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_two_outer_neutral
            hlam hblock hnonzero completion hcard hneutralLeft hneutralRight
              (by simpa only [mu] using hleft)
              (by simpa only [mu] using hright)
      · have hupperSide : ∀ k ∈ threeStepCompletionNeutralIndices completion,
            lam k < orderedCompletionSpectrum hlam completion hcard 3 := by
          intro k hk
          have hneutralK :=
            mem_threeStepCompletionNeutralIndices_iff completion k |>.1 hk
          have hlobes :=
            completion.ordered_sixNode_neutral_mem_negativeLobes
              hlam hcard hneutralK
          rcases hlobes with hkL | hkM | hkR
          · exact hkL.2.trans (h12.trans h23)
          · exact hkM.2
          · exfalso
            apply hR
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkR⟩
        have hupperLaw :=
          factorData.upperMovingClusterConormalLaw_of_outerFaceResponse
            hblock hnonzero hupperSide hupperOuterResponse
        have honeSigma :=
          factorData.eventually_oneSided_upperIncoming_of_completion_movingConormalLaw
            hblock hnonzero hT hupperSide hupperLaw hupperCoreForward
        obtain ⟨_hsigmaVariation, sigmaStar, hsigmaMem, hsigma⟩ :=
          factorData.upperRoot_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
            hord huniform honeSigma hweightedRho hrootSigma
        by_cases hface : sigmaStar = mu 4
        · have hsigmaFace : Tendsto sigma atTop
              (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
            simpa only [mu, hface] using hsigma
          obtain ⟨witness⟩ := hupperExceptionalWitness externalLeft
            hneutralLeft (by simpa only [mu] using hleft) hsigmaFace
          exact
            factorData.threeStepOrbit_even_odd_tendsto_of_upperExceptionalSummableCocycle
              hblock hnonzero hneutralLeft
                hsigmaFace witness
        · have hsigmaLt : sigmaStar < mu 4 :=
            lt_of_le_of_ne hsigmaMem.2 hface
          have hrho :=
            completion.shifted_lowerRoot_tendsto_upperEndpoint_of_leftNeutral
              hlam hblock hnonzero hcard factorData hneutralLeft
                (by simpa only [mu] using hleft) hsigma
                (by simpa only [mu] using hsigmaLt)
          exact
            threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
              hlam hblock hnonzero completion hcard factorData hrho hsigma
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
          have hlobes :=
            completion.ordered_sixNode_neutral_mem_negativeLobes
              hlam hcard hneutralK
          rcases hlobes with hkL | hkM | hkR
          · exfalso
            apply hL
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkL⟩
          · exact hkM.1
          · exact h23.trans (h34.trans hkR.1)
        have hlowerLaw :=
          factorData.lowerMovingClusterConormalLaw_of_outerFaceResponse
            hblock hnonzero hlowerSide hlowerOuterResponse
        have honeRho :=
          factorData.eventually_oneSided_lowerIncoming_of_completion_movingConormalLaw
            hblock hnonzero hT hlowerSide hlowerLaw hlowerCoreForward
        obtain ⟨_hrhoVariation, rhoStar, hrhoMem, hrho⟩ :=
          factorData.lowerRoot_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
            hord huniform honeRho hweightedSigma hrootRho
        by_cases hface : rhoStar = mu 1
        · have hrhoFace : Tendsto rho atTop
              (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
            simpa only [mu, hface] using hrho
          obtain ⟨witness⟩ := hlowerExceptionalWitness externalRight
            hneutralRight (by simpa only [mu] using hright) hrhoFace
          exact
            factorData.threeStepOrbit_even_odd_tendsto_of_lowerExceptionalSummableCocycle
              hblock hnonzero hneutralRight
                hrhoFace witness
        · have hrhoGt : mu 1 < rhoStar :=
            lt_of_le_of_ne hrhoMem.1 (Ne.symm hface)
          have hsigma :=
            completion.shifted_upperRoot_tendsto_lowerEndpoint_of_rightNeutral
              hlam hblock hnonzero hcard factorData hneutralRight
                (by simpa only [mu] using hright) hrho
                (by simpa only [mu] using hrhoGt)
          exact
            threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
              hlam hblock hnonzero completion hcard factorData hrho hsigma
      · have hmiddle : ∀ k ∈ threeStepCompletionNeutralIndices completion,
            lam k ∈ Ioo
              (orderedCompletionSpectrum hlam completion hcard 2)
              (orderedCompletionSpectrum hlam completion hcard 3) := by
          intro k hk
          have hneutralK :=
            mem_threeStepCompletionNeutralIndices_iff completion k |>.1 hk
          have hlobes :=
            completion.ordered_sixNode_neutral_mem_negativeLobes
              hlam hcard hneutralK
          rcases hlobes with hkL | hkM | hkR
          · exfalso
            apply hL
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkL⟩
          · simpa only [mu] using hkM
          · exfalso
            apply hR
            exact ⟨k, by simpa only [T] using hk, by
              simpa only [mu] using hkR⟩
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
            hblock hnonzero hT (fun k hk ↦ (hmiddle k hk).1)
              hlowerLaw hlowerCoreForward
        have honeSigma :=
          factorData.eventually_oneSided_upperIncoming_of_completion_movingConormalLaw
            hblock hnonzero hT (fun k hk ↦ (hmiddle k hk).2)
              hupperLaw hupperCoreForward
        obtain ⟨_hrhoVariation, _hsigmaVariation,
            ⟨rhoStar, _hrhoMem, hrho⟩,
            sigmaStar, _hsigmaMem, hsigma⟩ :=
          factorData.roots_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
            hord huniform honeRho honeSigma hweightedRho hweightedSigma
              hrootRho hrootSigma
        exact
          threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
            hlam hblock hnonzero completion hcard factorData hrho hsigma
  · apply hneutralFree
    simpa only [T] using hT

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
