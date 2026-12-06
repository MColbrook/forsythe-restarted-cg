module

public import ProofProject.CompactSubsequenceUniformMultiplier
public import ProofProject.SixNodeCompletionActualPrimarySampler
public import ProofProject.SixNodeCompletionClusterwiseFirstJet
public import ProofProject.SixNodeCompletionEventualActualScalarColon

@[expose] public section


/-!
# Compactness upgrade for a compatible clusterwise actual-primary selection

Cluster-local signed charts may use different coefficient functions.  The
global completion sampler needs one coefficient choice at every block.  This
file separates those two issues cleanly.

`SixNodeActualPrimaryScalarColonSelection` is only one global choice of four
coefficient sequences; it contains no equation, bound, or limiting assertion.
A clusterwise provider asks that this same compatible choice satisfy all the
colon, tracking, and boundedness conclusions on every convergent simplex
subsequence.  Sequential compactness then supplies the global tracking
limits, exact eventual colon equations, and one eventual transverse bound,
after which the existing tail constructor gives
`SixNodeCompletionActualPrimaryTailSampler`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open Asymptotics
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- One compatible choice of the four scalar-colon coefficients over a
six-node factor sequence.  Its required properties are kept in
the clusterwise provider below. -/
structure SixNodeActualPrimaryScalarColonSelection
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) where
  lowerPrimary : ℕ → ℝ
  upperPrimary : ℕ → ℝ
  lowerTransverse : ℕ → ℝ
  upperTransverse : ℕ → ℝ

/-- The exact clusterwise input which compactness can promote without any
further analytic or algebraic assumption.  Crucially, the same pointwise
colon selection is restricted to every subsequence; unrelated choices made
after passing to different subsequences do not suffice for patching. -/
def SixNodeCompletionClusterwiseActualPrimarySelectionProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∃ selection : SixNodeActualPrimaryScalarColonSelection factorData,
      ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
        StrictMono phi →
        Tendsto (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + phi n)) atTop (nhds base) →
        Tendsto (fun n ↦
          selection.lowerPrimary (phi n) -
            sixNodeLowerRootPrincipalCoefficient
              (orderedCompletionSpectrum hlam completion hcard)
              (orderedCompletionRetraction
                hlam completion hcard (N + phi n))
              (rho (phi n)) (sigma (phi n))) atTop (nhds 0) ∧
        Tendsto (fun n ↦
          selection.upperPrimary (phi n) -
            sixNodeUpperRootPrincipalCoefficient
              (orderedCompletionSpectrum hlam completion hcard)
              (orderedCompletionRetraction
                hlam completion hcard (N + phi n))
              (rho (phi n)) (sigma (phi n))) atTop (nhds 0) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
          |selection.lowerTransverse (phi n)| ≤ C ∧
            |selection.upperTransverse (phi n)| ≤ C) ∧
        ∀ᶠ n in atTop,
          rhoReturn (phi n) - rho (phi n) =
              sixNodeLowerRootGapWeight
                  (orderedCompletionSpectrum hlam completion hcard)
                  (rho (phi n)) *
                (factorData.lowerIncomingNormal (phi n) *
                    selection.lowerPrimary (phi n) +
                  sixNodeUpperRootGapWeight
                      (orderedCompletionSpectrum hlam completion hcard)
                      (sigma (phi n)) *
                    factorData.upperIncomingNormal (phi n) ^ 2 *
                      selection.lowerTransverse (phi n)) ∧
            sigmaReturn (phi n) - sigma (phi n) =
              sixNodeUpperRootGapWeight
                  (orderedCompletionSpectrum hlam completion hcard)
                  (sigma (phi n)) *
                (factorData.upperIncomingNormal (phi n) *
                    selection.upperPrimary (phi n) +
                  sixNodeLowerRootGapWeight
                      (orderedCompletionSpectrum hlam completion hcard)
                      (rho (phi n)) *
                    factorData.lowerIncomingNormal (phi n) ^ 2 *
                      selection.upperTransverse (phi n))

/-- A tail property can be checked only after passing to each convergent
simplex subsequence.  This is the proposition-valued analogue of the
uniform multiplier compactness lemmas. -/
theorem eventually_of_convergent_simplex_subsequence_eventually
    {z : ℕ → Fin 6 → ℝ} (hz : ∀ n, z n ∈ stdSimplex ℝ (Fin 6))
    {P : ℕ → Prop}
    (hP : ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
      StrictMono phi →
      Tendsto (fun n ↦ z (phi n)) atTop (nhds base) →
      ∀ᶠ n in atTop, P (phi n)) :
    ∀ᶠ n in atTop, P n := by
  by_contra hnot
  have hfrequent : ∃ᶠ n in atTop, ¬ P n := not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiBad⟩ :=
    extraction_of_frequently_atTop hfrequent
  have hmem : ∀ᶠ n in atTop,
      (z ∘ phi) n ∈ stdSimplex ℝ (Fin 6) :=
    Eventually.of_forall fun n ↦ hz (phi n)
  obtain ⟨base, _hbase, hbaseCluster⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).exists_mapClusterPt_of_frequently
      hmem.frequently
  obtain ⟨psi, hpsi, hbase⟩ := hbaseCluster.tendsto_subseq
  let theta : ℕ → ℕ := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  have hbaseTheta : Tendsto (fun n ↦ z (theta n)) atTop
      (nhds base) := by
    simpa only [theta, Function.comp_def, Function.comp_assoc] using hbase
  have hgood := hP theta base htheta hbaseTheta
  obtain ⟨n, hn⟩ := hgood.exists
  exact hphiBad (psi n) (by
    simpa only [theta, Function.comp_apply] using hn)

/-- Compactness promotes a compatible clusterwise scalar-colon selection to
the completion-wide actual-primary tail sampler. -/
theorem
    SixNodeCompletionClusterwiseActualPrimarySelectionProvider.toActualPrimaryTailSampler
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider :
      SixNodeCompletionClusterwiseActualPrimarySelectionProvider
        hlam completion hcard)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)) :
    SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord := by
  intro N rho sigma rhoReturn sigmaReturn factorData
  obtain ⟨selection, hcluster⟩ := provider factorData
  let weight : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  let lowerError : ℕ → ℝ := fun n ↦
    selection.lowerPrimary n -
      sixNodeLowerRootPrincipalCoefficient
        (orderedCompletionSpectrum hlam completion hcard)
        (weight n) (rho n) (sigma n)
  let upperError : ℕ → ℝ := fun n ↦
    selection.upperPrimary n -
      sixNodeUpperRootPrincipalCoefficient
        (orderedCompletionSpectrum hlam completion hcard)
        (weight n) (rho n) (sigma n)
  have hweight (n : ℕ) : weight n ∈ stdSimplex ℝ (Fin 6) := by
    exact completionFactorWeight_mem_stdSimplex factorData n
  have hlowerLittleO : lowerError =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply isLittleO_of_convergent_simplex_subsequence_isLittleO
      (z := weight)
    · exact hweight
    · intro phi base hphi hbase
      apply (isLittleO_one_iff ℝ).2
      have h := (hcluster phi base hphi (by
        simpa only [weight] using hbase)).1
      simpa only [lowerError, weight] using h
  have hupperLittleO : upperError =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply isLittleO_of_convergent_simplex_subsequence_isLittleO
      (z := weight)
    · exact hweight
    · intro phi base hphi hbase
      apply (isLittleO_one_iff ℝ).2
      have h := (hcluster phi base hphi (by
        simpa only [weight] using hbase)).2.1
      simpa only [upperError, weight] using h
  have hlowerTracking : Tendsto lowerError atTop (nhds 0) :=
    (isLittleO_one_iff ℝ).1 hlowerLittleO
  have hupperTracking : Tendsto upperError atTop (nhds 0) :=
    (isLittleO_one_iff ℝ).1 hupperLittleO
  obtain ⟨crossBound, hcrossBound, hcrossMax⟩ :=
    exists_eventually_mul_bound_of_convergent_simplex_subsequence_bounds
      (z := weight)
      (a := fun n ↦ max |selection.lowerTransverse n|
        |selection.upperTransverse n|)
      (b := fun _ : ℕ ↦ (1 : ℝ))
      hweight (fun _ ↦ zero_le_one) (by
        intro phi base hphi hbase
        obtain ⟨C, hC, hCbound⟩ :=
          (hcluster phi base hphi (by
            simpa only [weight] using hbase)).2.2.1
        refine ⟨C, hC, ?_⟩
        filter_upwards [hCbound] with n hn
        simpa only [mul_one] using max_le hn.1 hn.2)
  have hcross : ∀ᶠ n in atTop,
      |selection.lowerTransverse n| ≤ crossBound ∧
        |selection.upperTransverse n| ≤ crossBound := by
    filter_upwards [hcrossMax] with n hn
    have hn' : max |selection.lowerTransverse n|
        |selection.upperTransverse n| ≤ crossBound := by
      simpa only [mul_one] using hn
    exact ⟨(le_max_left _ _).trans hn', (le_max_right _ _).trans hn'⟩
  have hcolon : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
          sixNodeLowerRootGapWeight
              (orderedCompletionSpectrum hlam completion hcard) (rho n) *
            (factorData.lowerIncomingNormal n * selection.lowerPrimary n +
              sixNodeUpperRootGapWeight
                  (orderedCompletionSpectrum hlam completion hcard)
                  (sigma n) *
                factorData.upperIncomingNormal n ^ 2 *
                  selection.lowerTransverse n) ∧
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight
              (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
            (factorData.upperIncomingNormal n * selection.upperPrimary n +
              sixNodeLowerRootGapWeight
                  (orderedCompletionSpectrum hlam completion hcard)
                  (rho n) *
                factorData.lowerIncomingNormal n ^ 2 *
                  selection.upperTransverse n) := by
    apply eventually_of_convergent_simplex_subsequence_eventually
      (z := weight) hweight
    intro phi base hphi hbase
    have h := (hcluster phi base hphi (by
      simpa only [weight] using hbase)).2.2.2
    simpa only [weight] using h
  exact
    SixNodePseudoOrbitFactorSequenceData.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_eventuallyScalarColonEquations
      (data := factorData) hord
      selection.lowerPrimary selection.upperPrimary
      selection.lowerTransverse selection.upperTransverse
      (by simpa only [lowerError, weight] using hlowerTracking)
      (by simpa only [upperError, weight] using hupperTracking)
      crossBound hcrossBound hcross
      hcolon

/-- Conversely, a tail sampler determines one compatible four-sequence
selection: extend its shifted coefficients across the discarded finite
prefix by evaluating them at `n - M`.  This records explicitly that the
selection-provider boundary is equivalent to the sampler, rather than a
hidden extra analytic assumption. -/
theorem
    SixNodeCompletionActualPrimaryTailSampler.toClusterwiseActualPrimarySelectionProvider
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)}
    (sampler : SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord) :
    SixNodeCompletionClusterwiseActualPrimarySelectionProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData
  obtain ⟨M, uniform, hlower, hupper⟩ := sampler factorData
  let selection : SixNodeActualPrimaryScalarColonSelection factorData := {
    lowerPrimary := fun n ↦ uniform.normalForm.coefficientRho (n - M)
    upperPrimary := fun n ↦ uniform.normalForm.coefficientSigma (n - M)
    lowerTransverse := fun n ↦ uniform.normalForm.crossCoeffRho (n - M)
    upperTransverse := fun n ↦ uniform.normalForm.crossCoeffSigma (n - M) }
  have hlowerGlobal : Tendsto (fun n ↦
      selection.lowerPrimary n -
        sixNodeLowerRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (rho n) (sigma n)) atTop (nhds 0) := by
    apply (tendsto_add_atTop_iff_nat M).mp
    simpa only [selection, Nat.add_sub_cancel_left, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using hlower
  have hupperGlobal : Tendsto (fun n ↦
      selection.upperPrimary n -
        sixNodeUpperRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (rho n) (sigma n)) atTop (nhds 0) := by
    apply (tendsto_add_atTop_iff_nat M).mp
    simpa only [selection, Nat.add_sub_cancel_left, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using hupper
  have hcolonGlobal : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
          sixNodeLowerRootGapWeight
              (orderedCompletionSpectrum hlam completion hcard) (rho n) *
            (factorData.lowerIncomingNormal n * selection.lowerPrimary n +
              sixNodeUpperRootGapWeight
                  (orderedCompletionSpectrum hlam completion hcard)
                  (sigma n) * factorData.upperIncomingNormal n ^ 2 *
                    selection.lowerTransverse n) ∧
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight
              (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
            (factorData.upperIncomingNormal n * selection.upperPrimary n +
              sixNodeLowerRootGapWeight
                  (orderedCompletionSpectrum hlam completion hcard)
                  (rho n) * factorData.lowerIncomingNormal n ^ 2 *
                    selection.upperTransverse n) := by
    filter_upwards [eventually_ge_atTop M] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    constructor
    · rw [uniform.normalForm.lower_currentToReturn k]
      simp only [selection, Nat.add_sub_cancel_left,
        shift_lowerIncomingNormal, shift_upperIncomingNormal]
      ring
    · rw [uniform.normalForm.upper_currentToReturn k]
      simp only [selection, Nat.add_sub_cancel_left,
        shift_lowerIncomingNormal, shift_upperIncomingNormal]
      ring
  refine ⟨selection, ?_⟩
  intro phi base hphi _hbase
  have hphiTop : Tendsto phi atTop atTop := hphi.tendsto_atTop
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def] using hlowerGlobal.comp hphiTop
  · simpa only [Function.comp_def] using hupperGlobal.comp hphiTop
  · refine ⟨uniform.crossBound, uniform.crossBound_nonneg, ?_⟩
    exact Filter.Eventually.of_forall fun n ↦
      ⟨uniform.crossCoeffRho_bound (phi n - M),
        uniform.crossCoeffSigma_bound (phi n - M)⟩
  · have h := hphiTop.eventually hcolonGlobal
    simpa only [Function.comp_def] using h

/-- A compatible clusterwise selection is therefore sufficient for the
dynamic-primary sampler used by the restart-three completion argument. -/
theorem
    sixNodeCompletionDynamicPrimaryTailSampler_of_clusterwiseActualPrimarySelectionProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider :
      SixNodeCompletionClusterwiseActualPrimarySelectionProvider
        hlam completion hcard) :
    SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord :=
  sixNodeCompletionDynamicPrimaryTailSampler_of_actualPrimaryTailSampler
    hlam hblock completion hcard hord
      (provider.toActualPrimaryTailSampler hord)

end

end ProofProject
