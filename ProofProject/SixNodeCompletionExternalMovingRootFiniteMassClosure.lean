module

public import ProofProject.SixNodeExternalMovingRootEventualBarrier
public import ProofProject.SixNodeExternalMovingRootCoreReturn
public import ProofProject.SixNodeCompletionExternalMovingRootOneCrossing
public import ProofProject.SixNodeCompletionCurrentReturnRootNormalForm
public import ProofProject.SixNodeCompletionOneSidedRootConvergence
public import ProofProject.SixNodeCompletionSignedChordTransport
public import ProofProject.ThreeStepCompletionExternalModes

@[expose] public section


/-!
# Completion closure from the finite-mass moving-root barrier

This module specializes the moving-root finite-coordinate barrier to the
actual cardinality-six completion tail.  It discharges nonnegativity of the
external squared masses, identifies the selected and unselected sums with
the neutral and stable completion masses, applies stable little-oh neutral
absorption, and identifies the zero-external return with the exact phase-two
core return.

The resulting lower and upper one-crossing theorems leave only the common
analytic derivative tube and the exact core returned-normal forward
implication.  Their final consumers combine one crossing with the checked
current-to-return normal form and the unconditional weighted-normal budgets.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Exact completion-mass bookkeeping -/

theorem sixNodeCompletionExternalMass_nonneg
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (n : ℕ) (i : ι) :
    0 ≤ sixNodeCompletionExternalMass data n i := by
  unfold sixNodeCompletionExternalMass
  split <;> simp [spectralWeight, sq_nonneg]

/-- In the duplicated external chart, the selected neutral mass is exactly
the completion neutral mass. -/
theorem sum_sixNodeCompletionExternalMass_selected_eq_neutralMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (n : ℕ) :
    (∑ i, if i ∈ threeStepCompletionNeutralIndices data then
        sixNodeCompletionExternalMass data n i else 0) =
      threeStepCompletionNeutralMass data (y (2 * n)) := by
  classical
  unfold threeStepCompletionNeutralMass
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun i ↦
        i ∈ threeStepCompletionNeutralIndices data) =
        threeStepCompletionNeutralIndices data := by
    ext i
    simp
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro i hi
  have hneutral :=
    mem_threeStepCompletionNeutralIndices_iff data i |>.1 hi
  simp [hi, sixNodeCompletionExternalMass,
    hneutral.not_mem_completion]

/-- The complementary duplicated external mass is exactly the stable
completion mass. -/
theorem sum_sixNodeCompletionExternalMass_unselected_eq_stableMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) (n : ℕ) :
    (∑ i, if i ∈ threeStepCompletionNeutralIndices data then 0 else
        sixNodeCompletionExternalMass data n i) =
      threeStepCompletionStableMass data (y (2 * n)) := by
  classical
  have hpoint (i : ι) :
      (if i ∈ threeStepCompletionNeutralIndices data then 0 else
          sixNodeCompletionExternalMass data n i) =
        if i ∈ threeStepCompletionStableIndices data then
          spectralWeight (y (2 * n)) i else 0 := by
    by_cases hs : i ∈ threeStepCompletionStableIndices data
    · have hstable :=
        mem_threeStepCompletionStableIndices_iff data i |>.1 hs
      have hn : i ∉ threeStepCompletionNeutralIndices data :=
        Finset.disjoint_left.mp
          (threeStepCompletionStableIndices_disjoint_neutralIndices data)
          hs
      simp [hs, hn, sixNodeCompletionExternalMass,
        hstable.not_mem_completion]
    · by_cases hn : i ∈ threeStepCompletionNeutralIndices data
      · simp [hs, hn]
      · by_cases hc : i ∈ data.completion
        · simp [hs, hn, sixNodeCompletionExternalMass, hc]
        · rcases data.external_stable_or_neutral hblock hnonzero hc with
            hsi | hni
          · exact False.elim (hs
              (mem_threeStepCompletionStableIndices_iff data i |>.2 hsi))
          · exact False.elim (hn
              (mem_threeStepCompletionNeutralIndices_iff data i |>.2 hni))
  rw [show (∑ i, if i ∈ threeStepCompletionNeutralIndices data then 0 else
      sixNodeCompletionExternalMass data n i) =
      ∑ i, if i ∈ threeStepCompletionStableIndices data then
        spectralWeight (y (2 * n)) i else 0 by
    apply Finset.sum_congr rfl
    intro i _
    exact hpoint i]
  unfold threeStepCompletionStableMass
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun i ↦
        i ∈ threeStepCompletionStableIndices data) =
        threeStepCompletionStableIndices data := by
    ext i
    simp
  rw [hfilter]

/-! ## Completion one crossing -/

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam completion hcard)
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

/-- Lower one crossing with all completion-mode bookkeeping and the
zero-external/core-return identification discharged.  The narrow core
premise is exactly forward invariance of the phase-two returned normal. -/
theorem eventually_oneSided_lowerIncoming_of_completion_movingJointTube
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    {K : Set (SixNodeExternalReturnPoint ι)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : ι,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint
          (orderedCompletionSpectrum hlam completion hcard) lam) p)
            (sixNodeExternalJointDirection k))
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0
        (sixNodeCompletionExternalMass completion (N + n) k)) →
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), Z) ∈
        Metric.cthickening delta K) :
    (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.lowerIncomingNormal n ≤ 0) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  let E : ℕ → ι → ℝ := fun n ↦
    sixNodeCompletionExternalMass completion (N + n)
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hE (n : ℕ) (i : ι) : 0 ≤ E n i := by
    exact sixNodeCompletionExternalMass_nonneg completion (N + n) i
  have hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ threeStepCompletionNeutralIndices completion then
          0 else E n k) ≤
        epsilon *
          (∑ k, if k ∈ threeStepCompletionNeutralIndices completion then
            E n k else 0) := by
    intro epsilon hepsilon
    have hraw := completion.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral epsilon hepsilon
    have hshift := (tendsto_add_atTop_nat N).eventually hraw
    filter_upwards [hshift] with n hn
    simpa [E, Nat.add_comm,
      sum_sixNodeCompletionExternalMass_unselected_eq_stableMass
        hblock hnonzero completion (N + n),
      sum_sixNodeCompletionExternalMass_selected_eq_neutralMass
        completion (N + n)] using hn
  have hbaseForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ sixNodeExternalReturnedMovingLowerNormalJoint
          mu lam ((w n, rho n), 0) :=
    hcoreForward.mono fun n hcore hn ↦ by
      rw [factorData.externalReturnedMovingLowerNormalJoint_zero_eq_returned
        hord lam n (rho n)]
      exact hcore hn
  have hforward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ sixNodeExternalReturnedMovingLowerNormalJoint
          mu lam ((w n, rho n), E n) := by
    apply eventually_sixNodeExternalReturnedMovingLowerNormalJoint_forward
      (lam := mu) lam hord.injective
        (threeStepCompletionNeutralIndices completion)
        hk0 hL
    · simpa [mu] using htubeRegular
    · simpa [mu] using htubeSelected
    · simpa [mu] using htubeAll
    · exact hE
    · simpa [w, E] using hboxTube
    · simpa [mu, w] using hbaseForward
    · exact hlittle
  exact factorData.eventually_oneSided_lowerIncoming_of_externalMoving_forward
    hblock hnonzero 1 (Or.inl rfl) (by simpa [mu, w, E] using hforward)

/-- Reflected upper completion one-crossing theorem. -/
theorem eventually_oneSided_upperIncoming_of_completion_movingJointTube
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    {K : Set (SixNodeExternalReturnPoint ι)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : ι,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint
          (orderedCompletionSpectrum hlam completion hcard) lam) p)
            (sixNodeExternalJointDirection k))
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0
        (sixNodeCompletionExternalMass completion (N + n) k)) →
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), Z) ∈
        Metric.cthickening delta K) :
    (∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.upperIncomingNormal n ≤ 0) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  let E : ℕ → ι → ℝ := fun n ↦
    sixNodeCompletionExternalMass completion (N + n)
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hE (n : ℕ) (i : ι) : 0 ≤ E n i := by
    exact sixNodeCompletionExternalMass_nonneg completion (N + n) i
  have hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ threeStepCompletionNeutralIndices completion then
          0 else E n k) ≤
        epsilon *
          (∑ k, if k ∈ threeStepCompletionNeutralIndices completion then
            E n k else 0) := by
    intro epsilon hepsilon
    have hraw := completion.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral epsilon hepsilon
    have hshift := (tendsto_add_atTop_nat N).eventually hraw
    filter_upwards [hshift] with n hn
    simpa [E, Nat.add_comm,
      sum_sixNodeCompletionExternalMass_unselected_eq_stableMass
        hblock hnonzero completion (N + n),
      sum_sixNodeCompletionExternalMass_selected_eq_neutralMass
        completion (N + n)] using hn
  have hbaseForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ sixNodeExternalReturnedMovingUpperNormalJoint
          mu lam ((w n, sigma n), 0) :=
    hcoreForward.mono fun n hcore hn ↦ by
      rw [factorData.externalReturnedMovingUpperNormalJoint_zero_eq_returned
        hord lam n (sigma n)]
      exact hcore hn
  have hforward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ sixNodeExternalReturnedMovingUpperNormalJoint
          mu lam ((w n, sigma n), E n) := by
    apply eventually_sixNodeExternalReturnedMovingUpperNormalJoint_forward
      (lam := mu) lam hord.injective
        (threeStepCompletionNeutralIndices completion)
        hk0 hL
    · simpa [mu] using htubeRegular
    · simpa [mu] using htubeSelected
    · simpa [mu] using htubeAll
    · exact hE
    · simpa [w, E] using hboxTube
    · simpa [mu, w] using hbaseForward
    · exact hlittle
  exact factorData.eventually_oneSided_upperIncoming_of_externalMoving_forward
    hblock hnonzero 1 (Or.inl rfl) (by simpa [mu, w, E] using hforward)

/-! ## Componentwise root-convergence closures -/

/-- The lower moving-root joint tube, exact core forward implication, and
uniform current-to-return normal form imply lower-root convergence.  The
opposite weighted-normal budget is discharged by the completion chord
theory. -/
theorem lowerRoot_tendsto_of_completion_movingJointTube
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    {K : Set (SixNodeExternalReturnPoint ι)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : ι,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint
          (orderedCompletionSpectrum hlam completion hcard) lam) p)
            (sixNodeExternalJointDirection k))
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0
        (sixNodeCompletionExternalMass completion (N + n) k)) →
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), Z) ∈
        Metric.cthickening delta K)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ,
        rhoStar ∈ Icc
          (orderedCompletionSpectrum hlam completion hcard 1)
          (orderedCompletionSpectrum hlam completion hcard 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hone :=
    factorData.eventually_oneSided_lowerIncoming_of_completion_movingJointTube
      hblock hnonzero hneutral hcoreForward hk0 hL htubeRegular
        htubeSelected htubeAll hboxTube
  have hweighted := completion.shifted_sixNode_weightedIncomingNormals_summable
    hlam hblock hcard factorData
  obtain ⟨C, _hC, hcrossRho, _hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  apply factorData.lowerRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
    uniform.normalForm hone hweighted.2 (N := 0) (C := C)
  · intro n _hn
    exact (uniform.coefficientRho_le n).trans
      (neg_nonpos.mpr uniform.lowerRate_pos.le)
  · exact hcrossRho
  · exact hrootRho

/-- Reflected upper-root closure. -/
theorem upperRoot_tendsto_of_completion_movingJointTube
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    {K : Set (SixNodeExternalReturnPoint ι)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : ι,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint
          (orderedCompletionSpectrum hlam completion hcard) lam) p)
            (sixNodeExternalJointDirection k))
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0
        (sixNodeCompletionExternalMass completion (N + n) k)) →
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), Z) ∈
        Metric.cthickening delta K)
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ,
        sigmaStar ∈ Icc
          (orderedCompletionSpectrum hlam completion hcard 3)
          (orderedCompletionSpectrum hlam completion hcard 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hone :=
    factorData.eventually_oneSided_upperIncoming_of_completion_movingJointTube
      hblock hnonzero hneutral hcoreForward hk0 hL htubeRegular
        htubeSelected htubeAll hboxTube
  have hweighted := completion.shifted_sixNode_weightedIncomingNormals_summable
    hlam hblock hcard factorData
  obtain ⟨C, _hC, _hcrossRho, hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  apply factorData.upperRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
    uniform.normalForm hone hweighted.1 (N := 0) (C := C)
  · intro n _hn
    exact uniform.upperRate_pos.le.trans (uniform.coefficientSigma_ge n)
  · exact hcrossSigma
  · exact hrootSigma

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
