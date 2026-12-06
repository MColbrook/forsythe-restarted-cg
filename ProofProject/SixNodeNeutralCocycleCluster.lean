module

public import ProofProject.SixNodeNeutralCocycleMonotonicity
public import ProofProject.FiveNodeCompletionOmegaBridge
public import ProofProject.CocycleContradiction

@[expose] public section


/-!
# Cluster restrictions from the six-node neutral cocycle

An eventually increasing neutral cocycle cannot tend to minus infinity along
a cluster subsequence. Since the external squared weight tends to zero,
ordinary Lagrange interpolation therefore forces at least one vanishing
completion coordinate whose cardinal coefficient is negative. This is the
coordinate-free form of the lobe alternatives in the six-node estimates.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding finitely many terms which individually tend either to `atBot` or
to a finite real limit preserves an `atBot` limit. -/
theorem tendsto_atBot_add_finset_of_atBot_or_finite
    {base : ℕ → ℝ} {term : ι → ℕ → ℝ} {S : Finset ι}
    (hbase : Tendsto base atTop atBot)
    (hterm : ∀ i ∈ S,
      Tendsto (term i) atTop atBot ∨
        ∃ a : ℝ, Tendsto (term i) atTop (nhds a)) :
    Tendsto (fun n ↦ base n + ∑ i ∈ S, term i n) atTop atBot := by
  induction S using Finset.induction_on generalizing base with
  | empty => simpa using hbase
  | @insert i S hi ih =>
      have hiTerm := hterm i (Finset.mem_insert_self i S)
      have hbase' : Tendsto (fun n ↦ base n + term i n) atTop atBot := by
        rcases hiTerm with hiBot | ⟨a, hiFinite⟩
        · exact hbase.atBot_add_atBot hiBot
        · exact hbase.atBot_add hiFinite
      have htail := ih hbase'
        (fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj))
      simpa [Finset.sum_insert hi, add_assoc] using htail

/-- Along any six-completion cluster subsequence, a neutral external mode
forces a zero completion coordinate with negative Lagrange cardinal value.

This is stated before converting the sign pattern into the three ordered
lobes, so it applies without any labelled-root choice. -/
theorem exists_zero_completion_of_negative_lagrangeCoeff_of_neutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∃ i ∈ data.completion,
      orderedCompletionExtension hlam data hcard w i = 0 ∧
        sixNodeCompletionLagrangeCoeff
          lam data.completion external i < 0 := by
  let S := data.completion
  let beta : ι → ℝ := sixNodeCompletionLagrangeCoeff lam S external
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let J : ℕ → ℝ := fun n ↦
    sixNodeCompletionNeutralLogCocycle lam S external (W n)
  let wFull : ι → ℝ := orderedCompletionExtension hlam data hcard w
  have hJmono : ∀ᶠ n in atTop, 0 ≤ J (n + 1) - J n := by
    simpa only [J, W, S] using
      sixNodeCompletionNeutralLogCocycle_eventually_nonneg_increment
        hlam hblock hnonzero data hcard hneutral
  obtain ⟨phi, hphi, hwFull⟩ :=
    orderedCompletionRetraction_mapClusterPt_fullWeight
      hlam hblock data hcard hw
  have hExternalOutside : external ∉ S := by
    simpa [S] using hneutral.not_mem_completion
  have hExternalZero : wFull external = 0 := by
    simpa [wFull, S] using
      orderedCompletionExtension_eq_zero_of_not_mem
        hlam data hcard w hExternalOutside
  have hExternalTendsto : Tendsto (fun n ↦ W (phi n) external)
      atTop (nhds 0) := by
    have h := tendsto_pi_nhds.1 hwFull external
    simpa [W, wFull, hExternalZero] using h
  have hExternalLog : Tendsto (fun n ↦ Real.log (W (phi n) external))
      atTop atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hExternalTendsto,
      Eventually.of_forall fun n ↦
        sq_pos_of_ne_zero (hnonzero (2 * phi n) external)⟩
  by_contra hnegative
  have hzeroCoeff (i : ι) (hi : i ∈ S) (hzero : wFull i = 0) :
      0 ≤ beta i := by
    apply le_of_not_gt
    intro hneg
    apply hnegative
    exact ⟨i, by simpa [S] using hi, by
      simpa [wFull, beta, S] using And.intro hzero hneg⟩
  have hcoreTerm (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ beta i * Real.log (W (phi n) i)) atTop atBot ∨
        ∃ a : ℝ, Tendsto
          (fun n ↦ beta i * Real.log (W (phi n) i)) atTop (nhds a) := by
    have hiTendsto : Tendsto (fun n ↦ W (phi n) i) atTop
        (nhds (wFull i)) := by
      simpa [W, wFull] using tendsto_pi_nhds.1 hwFull i
    have hiNonneg : 0 ≤ wFull i := by
      apply ge_of_tendsto hiTendsto
      exact Eventually.of_forall fun n ↦ sq_nonneg _
    by_cases hzero : wFull i = 0
    · have hlog : Tendsto (fun n ↦ Real.log (W (phi n) i))
          atTop atBot := by
        apply Real.tendsto_log_nhdsGT_zero.comp
        exact tendsto_nhdsWithin_iff.mpr ⟨by simpa [hzero] using hiTendsto,
          Eventually.of_forall fun n ↦
            sq_pos_of_ne_zero (hnonzero (2 * phi n) i)⟩
      rcases (hzeroCoeff i hi hzero).eq_or_lt with hbetaZero | hbetaPos
      · right
        refine ⟨0, ?_⟩
        have hbetaZero' : beta i = 0 := hbetaZero.symm
        simpa [hbetaZero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ))
            atTop (nhds 0))
      · left
        exact hlog.const_mul_atBot hbetaPos
    · have hiPos : 0 < wFull i := lt_of_le_of_ne hiNonneg (Ne.symm hzero)
      right
      refine ⟨beta i * Real.log (wFull i), ?_⟩
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log hiPos.ne').tendsto.comp hiTendsto)
  have hbot : Tendsto (fun n ↦ J (phi n)) atTop atBot := by
    have h := tendsto_atBot_add_finset_of_atBot_or_finite
      (S := S) hExternalLog hcoreTerm
    simpa [J, W, sixNodeCompletionNeutralLogCocycle,
      threeStepWeightedLogCocycle, beta, S] using h
  exact false_of_eventually_nonneg_increment_and_subseq_tendsto_atBot
    hJmono hphi hbot

end

end ProofProject
