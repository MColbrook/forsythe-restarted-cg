module

public import ProofProject.ThreeStepCompletionRegularity
public import ProofProject.ThreeStepCompletionRetraction
public import ProofProject.ThreeStepWeightRecovery

@[expose] public section


/-!
# Canonical data for the remaining restart-three completion problem

This module gives all global asymptotic information which is available
before the local four-, five-, and six-node convergence analysis. For an
injectively indexed orbit, the limiting completion is a fixed finset of at
most six indices. Both parity masses outside that finset are summable, and
the normalized even retraction is a pseudo-orbit of the exact two-block
weight return with summable defect.

No convergence of the retracted pseudo-orbit is asserted here. That is the
only nonlinear input which remains after this reduction.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All coefficient, energy, completion-face, and retraction information
canonically extracted from one restart-three spectral orbit. -/
structure ThreeStepCompletionData
    (lam : ι → ℝ) (y : ℕ → ι → ℝ) where
  cEven : Fin 3 → ℝ
  cOdd : Fin 3 → ℝ
  energy : ℝ
  completion : Finset ι
  energy_pos : 0 < energy
  even_coefficients :
    Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n))) atTop
      (nhds cEven)
  odd_coefficients :
    Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n + 1))) atTop
      (nhds cOdd)
  energy_tendsto :
    Tendsto (threeStepOrbitEnergy lam y) atTop (nhds energy)
  even_products : ∀ t : ℝ,
    Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n))
        (y (2 * n + 1)) t)
      atTop (nhds (threeStepLimitEval cEven t *
        threeStepLimitEval cOdd t))
  odd_products : ∀ t : ℝ,
    Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1))
        (y (2 * n + 2)) t)
      atTop (nhds (threeStepLimitEval cEven t *
        threeStepLimitEval cOdd t))
  completion_eq :
    completion = threeStepCompletionIndices lam cEven cOdd energy
  completion_card_ge : 4 ≤ completion.card
  completion_card_le : completion.card ≤ 6
  even_outside_summable :
    Summable (fun n ↦ weightOutsideMass completion
      (spectralWeight (y (2 * n))))
  odd_outside_summable :
    Summable (fun n ↦ weightOutsideMass completion
      (spectralWeight (y (2 * n + 1))))
  even_retraction_pseudoorbit :
    ∃ N : ℕ,
      let wTail : ℕ → ι → ℝ :=
        fun n ↦ spectralWeight (y (2 * (N + n)))
      Summable (fun n ↦
        dist (faceRetraction completion (wTail (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction completion (wTail n))))

/-- Injectivity identifies the number of completion indices with the number
of completion spectral values, so the degree-six polynomial bound applies
without loss from repeated labels. -/
theorem threeStepCompletionIndices_card_le_six
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ) :
    (threeStepCompletionIndices lam cEven cOdd H).card ≤ 6 := by
  classical
  let S := threeStepCompletionIndices lam cEven cOdd H
  have himage : S.image lam =
      threeStepCompletionValues lam cEven cOdd H := by
    ext t
    simp [S, threeStepCompletionIndices, threeStepCompletionValues]
  calc
    S.card = (S.image lam).card :=
      (Finset.card_image_of_injective S hlam).symm
    _ = (threeStepCompletionValues lam cEven cOdd H).card := by
      rw [himage]
    _ ≤ 6 := threeStepCompletionValues_card_le_six lam cEven cOdd H

/-- Every injectively indexed restart-three spectral orbit has the canonical
completion data described above. -/
theorem threeStepOrbit_exists_completionData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Nonempty (ThreeStepCompletionData lam y) := by
  classical
  obtain ⟨cEven, cOdd, H, hHpos, hcEven, hcOdd, hH,
      hqEven, hqOdd⟩ :=
    threeStepOrbit_exists_limit_factors hblock
  let S := threeStepCompletionIndices lam cEven cOdd H
  have hcard : S.card ≤ 6 := by
    simpa [S] using
      threeStepCompletionIndices_card_le_six hlam cEven cOdd H
  have hunitEven : ∀ n, ∑ i, y (2 * n) i ^ 2 = 1 := by
    intro n
    exact isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  obtain ⟨u, phi, hphi, hu⟩ :=
    unitSequence_has_convergent_subsequence hunitEven
  have huSupport : activeIndices u ⊆ S := by
    intro i hi
    have hui : u i ≠ 0 := mem_activeIndices.mp hi
    have hq : Tendsto
        (fun n ↦ threeStepBlockProduct lam (y (2 * phi n))
          (y (2 * phi n + 1)) (lam i)) atTop
        (nhds (threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i))) :=
      (hqEven (lam i)).comp hphi.tendsto_atTop
    have heq := threeStepOrbit_cluster_active_twoBlockProduct_eq_energy
      hblock hHpos hH
        ((hphi.const_mul (by omega : 0 < 2)).tendsto_atTop)
        hu i hui hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  have hnotThree : ¬ HasAtMostThreeActiveSpectralValues lam u :=
    threeStepOrbit_cluster_not_atMostThree hblock
      (hphi.const_mul (by omega : 0 < 2)) hu
  have hactiveGe : 4 ≤ (activeIndices u).card := by
    have hnle : ¬ (activeIndices u).card ≤ 3 := by
      intro hle
      exact hnotThree
        (hasAtMostThreeActiveSpectralValues_of_activeIndices_card_le_three
          lam u hle)
    omega
  have hcardGe : 4 ≤ S.card :=
    hactiveGe.trans (Finset.card_le_card huSupport)
  have houtEven : Summable (fun n ↦
      weightOutsideMass S (spectralWeight (y (2 * n)))) := by
    have hs := threeStepOrbit_external_even_mass_summable
      hblock hqEven hH
    simpa [S, weightOutsideMass_threeStepCompletionIndices] using hs
  have houtOdd : Summable (fun n ↦
      weightOutsideMass S (spectralWeight (y (2 * n + 1)))) := by
    have hs := threeStepOrbit_external_odd_mass_summable
      hblock hqOdd hH
    simpa [S, weightOutsideMass_threeStepCompletionIndices] using hs
  have hpseudo : ∃ N : ℕ,
      let wTail : ℕ → ι → ℝ :=
        fun n ↦ spectralWeight (y (2 * (N + n)))
      Summable (fun n ↦
        dist (faceRetraction S (wTail (n + 1)))
          (threeStepWeightReturn lam (faceRetraction S (wTail n)))) := by
    simpa [S, threeStepCompletionIndices] using
      (threeStepOrbit_completionFaceRetraction_pseudoorbit_summable_auto
        hblock hqEven hH)
  exact ⟨{
    cEven := cEven
    cOdd := cOdd
    energy := H
    completion := S
    energy_pos := hHpos
    even_coefficients := hcEven
    odd_coefficients := hcOdd
    energy_tendsto := hH
    even_products := hqEven
    odd_products := hqOdd
    completion_eq := rfl
    completion_card_ge := hcardGe
    completion_card_le := hcard
    even_outside_summable := houtEven
    odd_outside_summable := houtOdd
    even_retraction_pseudoorbit := hpseudo }⟩

/-- The final global bridge: convergence of the normalized even weights on
the limiting completion face implies convergence of both signed parities of
the original orbit.  Summable exterior mass supplies the transfer from the
face automatically. -/
theorem threeStepOrbit_even_odd_tendsto_of_completionRetraction_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {wStar : ι → ℝ}
    (hret : Tendsto (fun n ↦
      faceRetraction data.completion (spectralWeight (y (2 * n))))
      atTop (nhds wStar)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  have hout0 : Tendsto (fun n ↦
      weightOutsideMass data.completion
        (spectralWeight (y (2 * n)))) atTop (nhds 0) :=
    data.even_outside_summable.tendsto_atTop_zero
  have hhalfEventually : ∀ᶠ n in atTop,
      weightOutsideMass data.completion
        (spectralWeight (y (2 * n))) ≤ 1 / 2 := by
    exact (hout0.eventually (eventually_lt_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hhalfEventually
  let wTail : ℕ → ι → ℝ :=
    fun n ↦ spectralWeight (y (2 * (N + n)))
  have hprobTail : ∀ n, wTail n ∈ stdSimplex ℝ ι := by
    intro n
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [wTail, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * (N + n)))⟩
  have hhalfTail : ∀ n,
      weightOutsideMass data.completion (wTail n) ≤ 1 / 2 := by
    intro n
    exact hN (N + n) (Nat.le_add_right N n)
  have houtTail : Tendsto (fun n ↦
      weightOutsideMass data.completion (wTail n)) atTop (nhds 0) := by
    apply (hout0.comp (tendsto_add_atTop_nat N)).congr'
    filter_upwards [] with n
    dsimp [wTail, Function.comp_def]
    rw [Nat.add_comm n N]
  have hretTail : Tendsto (fun n ↦
      faceRetraction data.completion (wTail n)) atTop (nhds wStar) := by
    apply (hret.comp (tendsto_add_atTop_nat N)).congr'
    filter_upwards [] with n
    dsimp [wTail, Function.comp_def]
    rw [Nat.add_comm n N]
  have hwTail : Tendsto wTail atTop (nhds wStar) :=
    tendsto_of_faceRetraction_tendsto_of_outsideMass_tendsto_zero
      hprobTail hhalfTail houtTail hretTail
  have hw : Tendsto (fun n ↦ spectralWeight (y (2 * n))) atTop
      (nhds wStar) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [wTail, Nat.add_comm] using hwTail
  exact threeStepOrbit_even_odd_tendsto_of_weight_tendsto hblock hw

/-- The completion cardinal is now exactly one of the three geometric cases
`4`, `5`, and `6`. -/
theorem ThreeStepCompletionData.card_eq_four_or_five_or_six
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) :
    data.completion.card = 4 ∨ data.completion.card = 5 ∨
      data.completion.card = 6 := by
  have hge := data.completion_card_ge
  have hle := data.completion_card_le
  omega

/-- A four-node limiting completion is already covered by the general
four-support cluster theorem, even when coordinates outside the completion
remain nonzero at every finite time. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_four
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 4) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  apply threeStepOrbit_even_odd_tendsto_of_four_support hlam hblock
  intro phi hphi u hu
  have hsubset := threeStepOrbit_evenCluster_active_completion
    hblock data.energy_pos data.energy_tendsto data.even_products hphi hu
  have hcompletionValues :
      (threeStepCompletionValues lam data.cEven data.cOdd
        data.energy).card = 4 := by
    have himage : data.completion.image lam =
        threeStepCompletionValues lam data.cEven data.cOdd data.energy := by
      rw [data.completion_eq]
      ext t
      simp [threeStepCompletionIndices, threeStepCompletionValues]
    calc
      (threeStepCompletionValues lam data.cEven data.cOdd data.energy).card =
          (data.completion.image lam).card := by rw [himage]
      _ = data.completion.card :=
        Finset.card_image_of_injective data.completion hlam
      _ = 4 := hcard
  have hactiveEq : (threeStepActiveSpectralValues lam u).card =
      (activeIndices u).card := by
    unfold threeStepActiveSpectralValues activeIndices
    exact Finset.card_image_of_injective _ hlam
  have hle : (activeIndices u).card ≤ 4 := by
    rw [← hactiveEq]
    exact (Finset.card_le_card hsubset).trans_eq hcompletionValues
  have hnot : ¬ HasAtMostThreeActiveSpectralValues lam u :=
    threeStepOrbit_cluster_not_atMostThree hblock
      (hphi.const_mul (by omega : 0 < 2)) hu
  have hnle : ¬ (activeIndices u).card ≤ 3 := by
    intro hthree
    exact hnot
      (hasAtMostThreeActiveSpectralValues_of_activeIndices_card_le_three
        lam u hthree)
  omega

end

end ProofProject
