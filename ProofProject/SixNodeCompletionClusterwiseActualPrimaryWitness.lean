module

public import ProofProject.SixNodeCompletionClusterwiseActualPrimarySelection

@[expose] public section


/-!
# Patching clusterwise actual-primary witnesses without compatible choices

The local signed-colon constructions naturally choose different coefficient
functions after different convergent subsequences.  Such choices need not be
compatible.  Compatibility is unnecessary once their transverse bounds have
one common completion-wide constant: compactness first promotes existence of
a pointwise colon witness at every fixed accuracy, and a diagonal choice then
selects one coefficient sequence whose primary errors tend to zero.

Thus the only uniform datum retained from the clusterwise constructions is a
single transverse bound.  No equality of local germs on overlaps is assumed.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- One pointwise exact colon witness, with prescribed primary accuracy and
transverse bound. -/
structure SixNodeActualPrimaryColonWitness
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (tolerance crossBound : ℝ) where
  lowerPrimary : ℝ
  upperPrimary : ℝ
  lowerTransverse : ℝ
  upperTransverse : ℝ
  lowerError_le :
    |lowerPrimary - sixNodeLowerRootPrincipalCoefficient
        lam (w n) (rho n) (sigma n)| ≤ tolerance
  upperError_le :
    |upperPrimary - sixNodeUpperRootPrincipalCoefficient
        lam (w n) (rho n) (sigma n)| ≤ tolerance
  lowerTransverse_le : |lowerTransverse| ≤ crossBound
  upperTransverse_le : |upperTransverse| ≤ crossBound
  lowerColon :
    rhoReturn n - rho n =
      sixNodeLowerRootGapWeight lam (rho n) *
        (data.lowerIncomingNormal n * lowerPrimary +
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2 * lowerTransverse)
  upperColon :
    sigmaReturn n - sigma n =
      sixNodeUpperRootGapWeight lam (sigma n) *
        (data.upperIncomingNormal n * upperPrimary +
          sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2 * upperTransverse)

/-- Clusterwise actual-primary data with a common transverse bound.  The
four coefficient sequences may depend on the convergent subsequence; only
`crossBound` is chosen before it. -/
def SixNodeCompletionClusterwiseActualPrimaryWitnessProvider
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
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
        StrictMono phi →
        Tendsto (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + phi n)) atTop (nhds base) →
        ∃ lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ,
          Tendsto (fun n ↦
            lowerPrimary n -
              sixNodeLowerRootPrincipalCoefficient
                (orderedCompletionSpectrum hlam completion hcard)
                (orderedCompletionRetraction
                  hlam completion hcard (N + phi n))
                (rho (phi n)) (sigma (phi n))) atTop (nhds 0) ∧
          Tendsto (fun n ↦
            upperPrimary n -
              sixNodeUpperRootPrincipalCoefficient
                (orderedCompletionSpectrum hlam completion hcard)
                (orderedCompletionRetraction
                  hlam completion hcard (N + phi n))
                (rho (phi n)) (sigma (phi n))) atTop (nhds 0) ∧
          (∀ᶠ n in atTop,
            |lowerTransverse n| ≤ crossBound ∧
              |upperTransverse n| ≤ crossBound) ∧
          ∀ᶠ n in atTop,
            rhoReturn (phi n) - rho (phi n) =
                sixNodeLowerRootGapWeight
                    (orderedCompletionSpectrum hlam completion hcard)
                    (rho (phi n)) *
                  (factorData.lowerIncomingNormal (phi n) *
                      lowerPrimary n +
                    sixNodeUpperRootGapWeight
                        (orderedCompletionSpectrum hlam completion hcard)
                        (sigma (phi n)) *
                      factorData.upperIncomingNormal (phi n) ^ 2 *
                        lowerTransverse n) ∧
              sigmaReturn (phi n) - sigma (phi n) =
                sixNodeUpperRootGapWeight
                    (orderedCompletionSpectrum hlam completion hcard)
                    (sigma (phi n)) *
                  (factorData.upperIncomingNormal (phi n) *
                      upperPrimary n +
                    sixNodeLowerRootGapWeight
                        (orderedCompletionSpectrum hlam completion hcard)
                        (rho (phi n)) *
                      factorData.lowerIncomingNormal (phi n) ^ 2 *
                        upperTransverse n)

/-- A common transverse bound is enough to diagonalize unrelated local
actual-primary choices into the completion tail sampler. -/
theorem
    SixNodeCompletionClusterwiseActualPrimaryWitnessProvider.toActualPrimaryTailSampler
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider : SixNodeCompletionClusterwiseActualPrimaryWitnessProvider
      hlam completion hcard)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)) :
    SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord := by
  classical
  intro N rho sigma rhoReturn sigmaReturn factorData
  obtain ⟨crossBound, hcrossBound, hcluster⟩ := provider factorData
  let weight : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  let tolerance : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have htolerance_pos (k : ℕ) : 0 < tolerance k := by
    dsimp only [tolerance]
    positivity
  have hweight (n : ℕ) : weight n ∈ stdSimplex ℝ (Fin 6) :=
    completionFactorWeight_mem_stdSimplex factorData n
  have hgood (k : ℕ) : ∀ᶠ n in atTop,
      Nonempty (SixNodeActualPrimaryColonWitness
        factorData n (tolerance k) crossBound) := by
    apply eventually_of_convergent_simplex_subsequence_eventually
      (z := weight) hweight
    intro phi base hphi hbase
    obtain ⟨lowerPrimary, upperPrimary, lowerTransverse,
        upperTransverse, hlower, hupper, hcross, hcolon⟩ :=
      hcluster phi base hphi (by simpa only [weight] using hbase)
    have hlowerClose : ∀ᶠ n in atTop,
        |lowerPrimary n -
            sixNodeLowerRootPrincipalCoefficient
              (orderedCompletionSpectrum hlam completion hcard)
              (weight (phi n)) (rho (phi n)) (sigma (phi n))| ≤
          tolerance k := by
      have hball := hlower.eventually
        (Metric.ball_mem_nhds (0 : ℝ) (htolerance_pos k))
      filter_upwards [hball] with n hn
      have hn' : |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (weight (phi n)) (rho (phi n)) (sigma (phi n))| <
          tolerance k := by
        simpa only [weight, Metric.mem_ball, Real.dist_eq, sub_zero] using hn
      exact hn'.le
    have hupperClose : ∀ᶠ n in atTop,
        |upperPrimary n -
            sixNodeUpperRootPrincipalCoefficient
              (orderedCompletionSpectrum hlam completion hcard)
              (weight (phi n)) (rho (phi n)) (sigma (phi n))| ≤
          tolerance k := by
      have hball := hupper.eventually
        (Metric.ball_mem_nhds (0 : ℝ) (htolerance_pos k))
      filter_upwards [hball] with n hn
      have hn' : |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (weight (phi n)) (rho (phi n)) (sigma (phi n))| <
          tolerance k := by
        simpa only [weight, Metric.mem_ball, Real.dist_eq, sub_zero] using hn
      exact hn'.le
    filter_upwards [hlowerClose, hupperClose, hcross, hcolon] with n hl hu hc he
    exact ⟨{
      lowerPrimary := lowerPrimary n
      upperPrimary := upperPrimary n
      lowerTransverse := lowerTransverse n
      upperTransverse := upperTransverse n
      lowerError_le := by simpa only [weight] using hl
      upperError_le := by simpa only [weight] using hu
      lowerTransverse_le := hc.1
      upperTransverse_le := hc.2
      lowerColon := he.1
      upperColon := he.2 }⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hgood 0)
  let Good (n k : ℕ) : Prop := Nonempty
    (SixNodeActualPrimaryColonWitness factorData
      (N₀ + n) (tolerance k) crossBound)
  let rank (n : ℕ) : ℕ := Nat.findGreatest (Good n) n
  have hgoodZero (n : ℕ) : Good n 0 := by
    exact hN₀ (N₀ + n) (Nat.le_add_right N₀ n)
  have hrankGood (n : ℕ) : Good n (rank n) := by
    exact Nat.findGreatest_spec (Nat.zero_le n) (hgoodZero n)
  let chosen : (n : ℕ) → SixNodeActualPrimaryColonWitness factorData
      (N₀ + n) (tolerance (rank n)) crossBound :=
    fun n ↦ Classical.choice (hrankGood n)
  have hrank : Tendsto rank atTop atTop := by
    rw [tendsto_atTop]
    intro k
    have hgoodTail : ∀ᶠ n in atTop, Good n k := by
      have h := (tendsto_add_atTop_nat N₀).eventually (hgood k)
      simpa only [Good, Function.comp_def, Nat.add_comm] using h
    filter_upwards [hgoodTail, eventually_ge_atTop k] with n hnk hkn
    exact Nat.le_findGreatest hkn hnk
  have htoleranceRank : Tendsto (fun n ↦ tolerance (rank n)) atTop
      (nhds 0) := by
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hrank
  let lowerPrimary : ℕ → ℝ := fun n ↦ (chosen n).lowerPrimary
  let upperPrimary : ℕ → ℝ := fun n ↦ (chosen n).upperPrimary
  let lowerTransverse : ℕ → ℝ := fun n ↦ (chosen n).lowerTransverse
  let upperTransverse : ℕ → ℝ := fun n ↦ (chosen n).upperTransverse
  have hlowerTracking : Tendsto (fun n ↦
      lowerPrimary n -
        sixNodeLowerRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (weight (N₀ + n)) (rho (N₀ + n)) (sigma (N₀ + n)))
      atTop (nhds 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _)
      (Eventually.of_forall fun n ↦ (chosen n).lowerError_le)
      htoleranceRank
  have hupperTracking : Tendsto (fun n ↦
      upperPrimary n -
        sixNodeUpperRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (weight (N₀ + n)) (rho (N₀ + n)) (sigma (N₀ + n)))
      atTop (nhds 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _)
      (Eventually.of_forall fun n ↦ (chosen n).upperError_le)
      htoleranceRank
  let dataTail := factorData.shift N₀
  obtain ⟨N₁, uniform, hlowerUniform, hupperUniform⟩ :=
    dataTail.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_eventuallyScalarColonEquations
      hord lowerPrimary upperPrimary lowerTransverse upperTransverse
      (by simpa only [dataTail, weight, Nat.add_assoc] using hlowerTracking)
      (by simpa only [dataTail, weight, Nat.add_assoc] using hupperTracking)
      crossBound hcrossBound
      (Eventually.of_forall fun n ↦
        ⟨(chosen n).lowerTransverse_le, (chosen n).upperTransverse_le⟩)
      (Eventually.of_forall fun n ↦ by
        simpa only [dataTail, shift_lowerIncomingNormal,
          shift_upperIncomingNormal] using
            And.intro (chosen n).lowerColon (chosen n).upperColon)
  let normalForm : CurrentReturnRootNormalForm
      (factorData.shift (N₀ + N₁)) := {
    coefficientRho := uniform.normalForm.coefficientRho
    coefficientSigma := uniform.normalForm.coefficientSigma
    crossCoeffRho := uniform.normalForm.crossCoeffRho
    crossCoeffSigma := uniform.normalForm.crossCoeffSigma
    lower_currentToReturn := by
      intro n
      simpa only [dataTail, shift_lowerIncomingNormal,
        shift_upperIncomingNormal, Nat.add_assoc] using
          uniform.normalForm.lower_currentToReturn n
    upper_currentToReturn := by
      intro n
      simpa only [dataTail, shift_lowerIncomingNormal,
        shift_upperIncomingNormal, Nat.add_assoc] using
          uniform.normalForm.upper_currentToReturn n }
  let uniformCombined : UniformCurrentReturnRootNormalForm hord
      (factorData.shift (N₀ + N₁)) := {
    normalForm := normalForm
    lowerRate := uniform.lowerRate
    upperRate := uniform.upperRate
    crossBound := uniform.crossBound
    lowerRate_pos := uniform.lowerRate_pos
    upperRate_pos := uniform.upperRate_pos
    crossBound_nonneg := uniform.crossBound_nonneg
    coefficientRho_le := uniform.coefficientRho_le
    coefficientSigma_ge := uniform.coefficientSigma_ge
    crossCoeffRho_bound := uniform.crossCoeffRho_bound
    crossCoeffSigma_bound := uniform.crossCoeffSigma_bound }
  exact ⟨N₀ + N₁, uniformCombined,
    by
      simpa only [uniformCombined, normalForm, dataTail, weight,
        Nat.add_assoc] using hlowerUniform,
    by
      simpa only [uniformCombined, normalForm, dataTail, weight,
        Nat.add_assoc] using hupperUniform⟩

/-- A common-bound clusterwise witness provider produces one globally
compatible choice of all four coefficient sequences.  The construction is
not an additional compatibility hypothesis: it is the diagonal sampler
constructed above, extended across its discarded finite prefix. -/
theorem
    SixNodeCompletionClusterwiseActualPrimaryWitnessProvider.toClusterwiseActualPrimarySelectionProvider
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)}
    (provider : SixNodeCompletionClusterwiseActualPrimaryWitnessProvider
      hlam completion hcard) :
    SixNodeCompletionClusterwiseActualPrimarySelectionProvider
      hlam completion hcard :=
  SixNodeCompletionActualPrimaryTailSampler.toClusterwiseActualPrimarySelectionProvider
    (sampler := provider.toActualPrimaryTailSampler hord)

/-- Direct dynamic-primary consumer for the weaker, choice-free clusterwise
witness provider. -/
theorem
    sixNodeCompletionDynamicPrimaryTailSampler_of_clusterwiseActualPrimaryWitnessProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (provider : SixNodeCompletionClusterwiseActualPrimaryWitnessProvider
      hlam completion hcard) :
    SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord :=
  sixNodeCompletionDynamicPrimaryTailSampler_of_actualPrimaryTailSampler
    hlam hblock completion hcard hord
      (provider.toActualPrimaryTailSampler hord)

end

end ProofProject
