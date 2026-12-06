module

public import ProofProject.SixNodeCompletionLowerExceptionalCocycle
public import ProofProject.FiveNodeCompletionIndividualCocycleUniform

@[expose] public section


/-!
# Raw-multiplier constructors for the two exceptional cocycles

The local calculation is naturally expressed in the unnormalised
two-block multipliers. The endpoint-selection consumers, on the other
hand, use the normalised ordered completion weights. This file proves the
bridge once. The only loss is the logarithm of the completion-face mass;
its negative part is bounded by the already summable exterior mass.

Thus construction of either exceptional witness reduces to one
local statement: a lower bound for the raw multiplier expression together
with the chosen bounded moving-root correction.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 3000000

/-- Exact normalised-weight multiplier identity for an arbitrary finite
completion cardinality.  The five-node version is already used in the
ordinary boundary argument; the exceptional face needs the same identity
with six ordered nodes. -/
theorem completionNormalizedWeightLogCocycle_increment
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) (hm : 0 < m)
    (external : ι) (beta : Fin m → ℝ) (n : ℕ) :
    (Real.log (spectralWeight (y (2 * (n + 1))) external) +
          ∑ j : Fin m, beta j *
            Real.log (orderedCompletionRetraction hlam data hcard (n + 1) j)) -
        (Real.log (spectralWeight (y (2 * n)) external) +
          ∑ j : Fin m, beta j *
            Real.log (orderedCompletionRetraction hlam data hcard n j)) =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
            (lam external)| +
        2 * ∑ j : Fin m, beta j *
          Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard j))| +
        (∑ j : Fin m, beta j) *
          (Real.log
              (faceMass data.completion (spectralWeight (y (2 * n)))) -
            Real.log
              (faceMass data.completion
                (spectralWeight (y (2 * (n + 1)))))) := by
  let Y := y (2 * n)
  let Z := y (2 * n + 1)
  let U := y (2 * (n + 1))
  let betaAmbient : ι → ℝ :=
    orderedCompletionExtension hlam data hcard beta
  have hyz : IsThreeStepSpectralBlock lam Y Z := by
    simpa [Y, Z] using hblock (2 * n)
  have hzu : IsThreeStepSpectralBlock lam Z U := by
    have hindex : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    simpa only [Z, U, hindex] using hblock (2 * n + 1)
  have hw (i : ι) : 0 < spectralWeight Y i :=
    sq_pos_of_ne_zero (hnonzero (2 * n) i)
  have hM (i : ι) :
      threeStepTwoBlockMultiplier lam Y Z (lam i) ≠ 0 := by
    intro hzero
    have hreturn := threeStep_twoBlock_spectralWeight_eq hyz hzu i
    rw [hzero] at hreturn
    norm_num at hreturn
    have hU : 0 < spectralWeight U i := by
      exact sq_pos_of_ne_zero (by
        simpa [U, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hnonzero (2 * (n + 1)) i)
    linarith
  have hcompletion : data.completion.Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact hm
  obtain ⟨i, hi⟩ := hcompletion
  have hmassY : faceMass data.completion (spectralWeight Y) ≠ 0 := by
    apply ne_of_gt
    unfold faceMass
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (Y j))
      ⟨i, hi, sq_pos_of_ne_zero (hnonzero (2 * n) i)⟩
  have hmassU : faceMass data.completion (spectralWeight U) ≠ 0 := by
    apply ne_of_gt
    unfold faceMass
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (U j))
      ⟨i, hi, sq_pos_of_ne_zero (by
        simpa [U, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hnonzero (2 * (n + 1)) i)⟩
  have hidentity := threeStepWeightedNormalizedLogCocycle_increment
    (S := data.completion) (beta := betaAmbient)
    hyz hzu (hw external) (fun i _ ↦ hw i) (hM external)
      (fun i _ ↦ hM i) hmassY hmassU
  have hsumMultiplier :
      (∑ i ∈ data.completion, betaAmbient i *
          Real.log |threeStepTwoBlockMultiplier lam Y Z (lam i)|) =
        ∑ j : Fin m, beta j *
          Real.log
            |threeStepTwoBlockMultiplier lam Y Z
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard j))| :=
    sum_completion_orderedCompletionExtension_mul
      hlam data hcard beta
        (fun i ↦ Real.log
          |threeStepTwoBlockMultiplier lam Y Z (lam i)|)
  have hsumBeta :
      (∑ i ∈ data.completion, betaAmbient i) =
        ∑ j : Fin m, beta j := by
    simpa using sum_completion_orderedCompletionExtension_mul
      hlam data hcard beta (fun _ ↦ (1 : ℝ))
  rw [threeStepWeightedNormalizedLogCocycle_completion_eq
      hlam data hcard external beta (n + 1),
    threeStepWeightedNormalizedLogCocycle_completion_eq
      hlam data hcard external beta n] at hidentity
  rw [hsumMultiplier, hsumBeta] at hidentity
  simpa [Y, Z, U, betaAmbient,
    Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hidentity

/-- The completion-face logarithm along a shifted tail is bounded below by
a concrete summable error. -/
theorem eventually_completionFaceMassLogIncrement_ge_neg_summableError
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (data : ThreeStepCompletionData lam y) (N : ℕ) (coefficient : ℝ) :
    let outside : ℕ → ℝ := fun n ↦
      weightOutsideMass data.completion
        (spectralWeight (y (2 * (N + n))))
    let error : ℕ → ℝ := fun n ↦
      2 * |coefficient| * (outside n + outside (n + 1))
    Summable error ∧
      ∀ᶠ n in atTop,
        -error n ≤ coefficient *
          (Real.log (faceMass data.completion
              (spectralWeight (y (2 * (N + n))))) -
            Real.log (faceMass data.completion
              (spectralWeight (y (2 * (N + (n + 1))))))) := by
  dsimp only
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass data.completion
      (spectralWeight (y (2 * (N + n))))
  let error : ℕ → ℝ := fun n ↦
    2 * |coefficient| * (outside n + outside (n + 1))
  have hout : Summable outside := by
    simpa only [outside, Nat.add_comm] using
      (summable_nat_add_iff N).2 data.even_outside_summable
  have houtSucc : Summable (fun n ↦ outside (n + 1)) :=
    (summable_nat_add_iff 1).2 hout
  have herror : Summable error := by
    simpa only [error] using
      (hout.add houtSucc).mul_left (2 * |coefficient|)
  have houtZero : Tendsto outside atTop (nhds 0) :=
    hout.tendsto_atTop_zero
  have houtHalf : ∀ᶠ n in atTop, outside n ≤ 1 / 2 :=
    (houtZero.eventually (eventually_lt_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))).mono fun _ hn ↦ hn.le
  have houtHalfSucc : ∀ᶠ n in atTop, outside (n + 1) ≤ 1 / 2 :=
    (tendsto_add_atTop_nat 1).eventually houtHalf
  refine ⟨herror, ?_⟩
  filter_upwards [houtHalf, houtHalfSucc] with n hn hn1
  let Wn : ι → ℝ := spectralWeight (y (2 * (N + n)))
  let Wn1 : ι → ℝ := spectralWeight (y (2 * (N + (n + 1))))
  let mass : ℝ := faceMass data.completion Wn
  let massPlus : ℝ := faceMass data.completion Wn1
  have houtNonneg : 0 ≤ outside n := by
    dsimp only [outside, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have houtNonneg1 : 0 ≤ outside (n + 1) := by
    dsimp only [outside, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsum : ∑ i, Wn i = 1 := by
    simpa [Wn, spectralWeight] using
      isThreeStepSpectralBlock_source_unit (hblock (2 * (N + n)))
  have hsum1 : ∑ i, Wn1 i = 1 := by
    simpa [Wn1, spectralWeight] using
      isThreeStepSpectralBlock_source_unit
        (hblock (2 * (N + (n + 1))))
  have hmass : 1 - mass = outside n := by
    have hsplit := faceMass_add_outsideMass data.completion Wn
    dsimp only [mass]
    dsimp only [outside, weightOutsideMass]
    linarith
  have hmassPlus : 1 - massPlus = outside (n + 1) := by
    have hsplit := faceMass_add_outsideMass data.completion Wn1
    dsimp only [massPlus]
    dsimp only [outside, weightOutsideMass]
    linarith
  have hface := fiveNode_faceMass_log_difference_bound
    (coefficient := coefficient) (mass := mass) (massPlus := massPlus)
    (by rw [hmass, abs_of_nonneg houtNonneg]; exact hn)
    (by rw [hmassPlus, abs_of_nonneg houtNonneg1]; exact hn1)
  have hlower := neg_abs_le
    (coefficient * (Real.log mass - Real.log massPlus))
  rw [hmass, hmassPlus, abs_of_nonneg houtNonneg,
    abs_of_nonneg houtNonneg1] at hface
  dsimp only [mass, massPlus, Wn, Wn1] at hlower hface ⊢
  linarith

/-- Separate the normalised weight increment from the bounded root
correction in the upper exceptional scalar. -/
theorem sixNodeCompletionUpperExceptionalLogCocycle_increment_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (external : ι)
    (beta : Fin 6 → ℝ) (theta : ℕ → ℝ) (correction : ℝ → ℝ)
    (n : ℕ) :
    sixNodeCompletionUpperExceptionalLogCocycle
          hlam data hcard N external beta theta correction (n + 1) -
        sixNodeCompletionUpperExceptionalLogCocycle
          hlam data hcard N external beta theta correction n =
      ((Real.log (spectralWeight (y (2 * (N + (n + 1)))) external) +
            ∑ i : Fin 6, beta i * Real.log
              (orderedCompletionRetraction hlam data hcard (N + (n + 1)) i)) -
        (Real.log (spectralWeight (y (2 * (N + n))) external) +
            ∑ i : Fin 6, beta i * Real.log
              (orderedCompletionRetraction hlam data hcard (N + n) i))) +
        (correction (theta (n + 1)) - correction (theta n)) := by
  unfold sixNodeCompletionUpperExceptionalLogCocycle
  ring

/-- Reflected separation identity. -/
theorem sixNodeCompletionLowerExceptionalLogCocycle_increment_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (external : ι)
    (beta : Fin 6 → ℝ) (theta : ℕ → ℝ) (correction : ℝ → ℝ)
    (n : ℕ) :
    sixNodeCompletionLowerExceptionalLogCocycle
          hlam data hcard N external beta theta correction (n + 1) -
        sixNodeCompletionLowerExceptionalLogCocycle
          hlam data hcard N external beta theta correction n =
      ((Real.log (spectralWeight (y (2 * (N + (n + 1)))) external) +
            ∑ i : Fin 6, beta i * Real.log
              (orderedCompletionRetraction hlam data hcard (N + (n + 1)) i)) -
        (Real.log (spectralWeight (y (2 * (N + n))) external) +
            ∑ i : Fin 6, beta i * Real.log
              (orderedCompletionRetraction hlam data hcard (N + n) i))) +
        (correction (theta (n + 1)) - correction (theta n)) := by
  unfold sixNodeCompletionLowerExceptionalLogCocycle
    sixNodeCompletionUpperExceptionalLogCocycle
  ring

/-- Construct the upper exceptional witness from the single raw-multiplier
inequality left by the local signed-chart calculation. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_rawMultiplier
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (beta : Fin 6 → ℝ) (hbetaOmitted : beta 4 = 0)
    (theta : ℕ → ℝ)
    (hthetaTracks : Tendsto (fun n ↦ theta n - rho n) atTop (nhds 0))
    (correction : ℝ → ℝ)
    (hcorrectionContinuous :
      ∀ t ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2),
        ContinuousAt correction t)
    (hbetaPos : ∀ i : Fin 6,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2) →
      orderedCompletionSpectrum hlam data hcard i ≠
        orderedCompletionSpectrum hlam data hcard 2 →
      0 < beta i)
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hraw : ∀ᶠ n in atTop,
      -rawError n ≤
        2 * Real.log
          |threeStepTwoBlockMultiplier lam
            (y (2 * (N + n))) (y (2 * (N + n) + 1)) (lam external)| +
        2 * ∑ i : Fin 6, beta i * Real.log
          |threeStepTwoBlockMultiplier lam
            (y (2 * (N + n))) (y (2 * (N + n) + 1))
            (lam (orderedSpectralIndexEquiv
              lam hlam data.completion hcard i))| +
        (correction (theta (n + 1)) - correction (theta n))) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external := by
  let coefficient : ℝ := ∑ i : Fin 6, beta i
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass data.completion
      (spectralWeight (y (2 * (N + n))))
  let faceError : ℕ → ℝ := fun n ↦
    2 * |coefficient| * (outside n + outside (n + 1))
  obtain ⟨hfaceError, hface⟩ :=
    eventually_completionFaceMassLogIncrement_ge_neg_summableError
      hblock data N coefficient
  let error : ℕ → ℝ := fun n ↦ rawError n + faceError n
  have herror : Summable error := by
    simpa only [error] using hrawError.add hfaceError
  refine
    { beta := beta
      beta_omitted := hbetaOmitted
      theta := theta
      theta_tracks := hthetaTracks
      correction := correction
      correction_continuous := hcorrectionContinuous
      beta_pos_at_nonselected_lower_zero := hbetaPos
      error := error
      error_summable := herror
      eventually_increment_ge_neg_error := ?_ }
  filter_upwards [hraw, hface] with n hrawN hfaceN
  have hidentity := completionNormalizedWeightLogCocycle_increment
    hlam hblock hnonzero data hcard (by norm_num) external beta (N + n)
  change -error n ≤ _
  rw [sixNodeCompletionUpperExceptionalLogCocycle_increment_eq]
  dsimp only [error, faceError, outside, coefficient]
  rw [show N + (n + 1) = (N + n) + 1 by omega]
  rw [hidentity]
  dsimp only [coefficient, outside, faceError] at hfaceN
  rw [show N + (n + 1) = N + n + 1 by omega] at hfaceN
  linarith

/-- Reflected raw-multiplier constructor for the lower exceptional face. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_rawMultiplier
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (beta : Fin 6 → ℝ) (hbetaOmitted : beta 1 = 0)
    (theta : ℕ → ℝ)
    (hthetaTracks : Tendsto (fun n ↦ theta n - sigma n) atTop (nhds 0))
    (correction : ℝ → ℝ)
    (hcorrectionContinuous :
      ∀ t ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 4),
        ContinuousAt correction t)
    (hbetaPos : ∀ i : Fin 6,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 4) →
      orderedCompletionSpectrum hlam data hcard i ≠
        orderedCompletionSpectrum hlam data hcard 3 →
      0 < beta i)
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hraw : ∀ᶠ n in atTop,
      -rawError n ≤
        2 * Real.log
          |threeStepTwoBlockMultiplier lam
            (y (2 * (N + n))) (y (2 * (N + n) + 1)) (lam external)| +
        2 * ∑ i : Fin 6, beta i * Real.log
          |threeStepTwoBlockMultiplier lam
            (y (2 * (N + n))) (y (2 * (N + n) + 1))
            (lam (orderedSpectralIndexEquiv
              lam hlam data.completion hcard i))| +
        (correction (theta (n + 1)) - correction (theta n))) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam data hcard N sigma external := by
  let coefficient : ℝ := ∑ i : Fin 6, beta i
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass data.completion
      (spectralWeight (y (2 * (N + n))))
  let faceError : ℕ → ℝ := fun n ↦
    2 * |coefficient| * (outside n + outside (n + 1))
  obtain ⟨hfaceError, hface⟩ :=
    eventually_completionFaceMassLogIncrement_ge_neg_summableError
      hblock data N coefficient
  let error : ℕ → ℝ := fun n ↦ rawError n + faceError n
  have herror : Summable error := by
    simpa only [error] using hrawError.add hfaceError
  refine
    { beta := beta
      beta_omitted := hbetaOmitted
      theta := theta
      theta_tracks := hthetaTracks
      correction := correction
      correction_continuous := hcorrectionContinuous
      beta_pos_at_nonselected_upper_zero := hbetaPos
      error := error
      error_summable := herror
      eventually_increment_ge_neg_error := ?_ }
  filter_upwards [hraw, hface] with n hrawN hfaceN
  have hidentity := completionNormalizedWeightLogCocycle_increment
    hlam hblock hnonzero data hcard (by norm_num) external beta (N + n)
  change -error n ≤ _
  rw [sixNodeCompletionLowerExceptionalLogCocycle_increment_eq]
  dsimp only [error, faceError, outside, coefficient]
  rw [show N + (n + 1) = (N + n) + 1 by omega]
  rw [hidentity]
  dsimp only [coefficient, outside, faceError] at hfaceN
  rw [show N + (n + 1) = N + n + 1 by omega] at hfaceN
  linarith

end

end ProofProject
