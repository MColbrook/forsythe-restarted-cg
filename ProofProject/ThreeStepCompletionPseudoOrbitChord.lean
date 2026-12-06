module

public import ProofProject.ThreeStepCompletionReindexDynamics
public import ProofProject.SpectralWeightChordComparison

@[expose] public section


/-!
# Squared return chords for the ordered completion pseudo-orbit

The exact signed restart-three chord budget first controls the squared
increments of the ambient squared weights.  Summable completion-face
retraction error transfers this control to the normalized face weights and
then to their ordered coordinates.  Finally, the summable pseudo-orbit defect
transfers squared-step summability to the exact return-minus-input chord.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

/-- A nonnegative summable real sequence has summable squares. -/
theorem summable_sq_of_summable_nonneg
    {a : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ n, 0 ≤ a n) :
    Summable (fun n ↦ a n ^ 2) := by
  have hsmall : ∀ᶠ n in atTop, a n < 1 :=
    ha.tendsto_atTop_zero.eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  apply ha.of_norm_bounded_eventually_nat
  filter_upwards [hsmall] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a n))]
  nlinarith [ha0 n]

/-- If a sequence is summably close to a sequence with square-summable
steps, then its own steps are square-summable. -/
theorem summable_step_norm_sq_of_summable_approximation
    {E : Type*} [NormedAddCommGroup E]
    {w v : ℕ → E}
    (happrox : Summable (fun n ↦ ‖w n - v n‖))
    (hvstep : Summable (fun n ↦ ‖v (n + 1) - v n‖ ^ 2)) :
    Summable (fun n ↦ ‖w (n + 1) - w n‖ ^ 2) := by
  have happroxSq : Summable (fun n ↦ ‖w n - v n‖ ^ 2) :=
    summable_sq_of_summable_nonneg happrox
      (fun n ↦ norm_nonneg (w n - v n))
  have happroxSuccSq :
      Summable (fun n ↦ ‖w (n + 1) - v (n + 1)‖ ^ 2) := by
    simpa only [Nat.add_comm] using
      (summable_nat_add_iff 1).2 happroxSq
  have hmajor : Summable (fun n ↦ 3 *
      (‖w (n + 1) - v (n + 1)‖ ^ 2 +
        ‖v (n + 1) - v n‖ ^ 2 + ‖w n - v n‖ ^ 2)) :=
    ((happroxSuccSq.add hvstep).add happroxSq).mul_left 3
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hmajor
  have hdecomp :
      w (n + 1) - w n =
        (w (n + 1) - v (n + 1)) +
          (v (n + 1) - v n) + (v n - w n) := by
    abel
  have hnorm : ‖w (n + 1) - w n‖ ≤
      ‖w (n + 1) - v (n + 1)‖ +
        ‖v (n + 1) - v n‖ + ‖w n - v n‖ := by
    rw [hdecomp]
    calc
      ‖(w (n + 1) - v (n + 1)) + (v (n + 1) - v n) +
          (v n - w n)‖ ≤
          ‖(w (n + 1) - v (n + 1)) + (v (n + 1) - v n)‖ +
            ‖v n - w n‖ :=
        norm_add_le _ _
      _ ≤
          ‖w (n + 1) - v (n + 1)‖ + ‖v (n + 1) - v n‖ +
            ‖v n - w n‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = ‖w (n + 1) - v (n + 1)‖ + ‖v (n + 1) - v n‖ +
            ‖w n - v n‖ := by
        rw [show ‖v n - w n‖ = ‖w n - v n‖ by
          exact norm_sub_rev _ _]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    ‖w (n + 1) - w n‖ ^ 2 ≤
        (‖w (n + 1) - v (n + 1)‖ +
          ‖v (n + 1) - v n‖ + ‖w n - v n‖) ^ 2 := hsq
    _ ≤ 3 * (‖w (n + 1) - v (n + 1)‖ ^ 2 +
        ‖v (n + 1) - v n‖ ^ 2 + ‖w n - v n‖ ^ 2) := by
      nlinarith
        [sq_nonneg (‖w (n + 1) - v (n + 1)‖ - ‖v (n + 1) - v n‖),
         sq_nonneg (‖w (n + 1) - v (n + 1)‖ - ‖w n - v n‖),
         sq_nonneg (‖v (n + 1) - v n‖ - ‖w n - v n‖)]

/-- A summable pseudo-orbit defect and square-summable steps imply
square-summability of the exact return-minus-input chords. -/
theorem summable_return_chord_sq_of_summable_pseudodefect
    {E : Type*} [NormedAddCommGroup E]
    (T : E → E) (w : ℕ → E)
    (hdefect : Summable (fun n ↦ dist (w (n + 1)) (T (w n))))
    (hstep : Summable (fun n ↦ ‖w (n + 1) - w n‖ ^ 2)) :
    Summable (fun n ↦ ‖T (w n) - w n‖ ^ 2) := by
  have hdefectSq : Summable
      (fun n ↦ dist (w (n + 1)) (T (w n)) ^ 2) :=
    summable_sq_of_summable_nonneg hdefect (fun _ ↦ dist_nonneg)
  have hmajor : Summable (fun n ↦ 2 *
      (dist (w (n + 1)) (T (w n)) ^ 2 +
        ‖w (n + 1) - w n‖ ^ 2)) :=
    (hdefectSq.add hstep).mul_left 2
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hmajor
  have hdecomp : T (w n) - w n =
      (T (w n) - w (n + 1)) + (w (n + 1) - w n) := by
    abel
  have hnorm : ‖T (w n) - w n‖ ≤
      dist (w (n + 1)) (T (w n)) + ‖w (n + 1) - w n‖ := by
    rw [hdecomp]
    calc
      ‖(T (w n) - w (n + 1)) + (w (n + 1) - w n)‖ ≤
          ‖T (w n) - w (n + 1)‖ + ‖w (n + 1) - w n‖ :=
        norm_add_le _ _
      _ = dist (w (n + 1)) (T (w n)) +
          ‖w (n + 1) - w n‖ := by
        rw [dist_eq_norm, norm_sub_rev]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    ‖T (w n) - w n‖ ^ 2 ≤
        (dist (w (n + 1)) (T (w n)) +
          ‖w (n + 1) - w n‖) ^ 2 := hsq
    _ ≤ 2 * (dist (w (n + 1)) (T (w n)) ^ 2 +
        ‖w (n + 1) - w n‖ ^ 2) := by
      nlinarith [sq_nonneg
        (dist (w (n + 1)) (T (w n)) - ‖w (n + 1) - w n‖)]

/-- The even squared-weight orbit has square-summable steps. -/
theorem threeStepOrbit_even_spectralWeight_step_norm_sq_summable
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Summable (fun n ↦
      ‖spectralWeight (y (2 * (n + 1))) -
        spectralWeight (y (2 * n))‖ ^ 2) := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := by
    intro m n hmn
    dsimp at hmn
    omega
  have hchord : Summable
      (fun n ↦ threeStepSameParityChordSq y (2 * n)) := by
    simpa only [Function.comp_def] using
      (threeStepOrbit_sameParity_chordSq_summable hblock).comp_injective hinj
  have hmajor := hchord.mul_left 4
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hmajor
  have hnext : ∑ i : ι, y (2 * (n + 1)) i ^ 2 = 1 :=
    isThreeStepSpectralBlock_source_unit (hblock (2 * (n + 1)))
  have hcurrent : ∑ i : ι, y (2 * n) i ^ 2 = 1 :=
    isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have h := norm_spectralWeight_sub_sq_le_four_sum_sq hnext hcurrent
  simpa [threeStepSameParityChordSq, Nat.mul_add, Nat.add_assoc] using h

/-- The ambient normalized completion-face retractions have
square-summable steps. -/
theorem ThreeStepCompletionData.face_retraction_even_step_norm_sq_summable
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Summable (fun n ↦
      ‖faceRetraction data.completion (spectralWeight (y (2 * (n + 1)))) -
        faceRetraction data.completion (spectralWeight (y (2 * n)))‖ ^ 2) := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → ι → ℝ := fun n ↦ faceRetraction data.completion (W n)
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ ι := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hout : Summable
      (fun n ↦ weightOutsideMass data.completion (W n)) := by
    simpa only [W] using data.even_outside_summable
  have hout0 : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := hout.tendsto_atTop_zero
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ 1 / 2 :=
    (hout0.eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
        (fun _ h ↦ h.le)
  have happrox : Summable (fun n ↦ ‖R n - W n‖) := by
    have hmajor : Summable
        (fun n ↦ 2 * weightOutsideMass data.completion (W n)) :=
      hout.mul_left 2
    apply hmajor.of_norm_bounded_eventually_nat
    filter_upwards [hhalf] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (R n - W n))]
    have hd := faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by
        simpa [weightOutsideMass] using hn)
    simpa [R, dist_eq_norm, weightOutsideMass] using hd
  have hWstep : Summable (fun n ↦ ‖W (n + 1) - W n‖ ^ 2) := by
    simpa only [W] using
      threeStepOrbit_even_spectralWeight_step_norm_sq_summable hblock
  have hRstep :=
    summable_step_norm_sq_of_summable_approximation happrox hWstep
  simpa only [R, W] using hRstep

/-- Restricting the completion-face retractions to increasing ordered
coordinates preserves square-summability of their steps. -/
theorem ThreeStepCompletionData.ordered_retraction_step_norm_sq_summable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    Summable (fun n ↦
      ‖orderedCompletionRetraction hlam data hcard (n + 1) -
        orderedCompletionRetraction hlam data hcard n‖ ^ 2) := by
  have hcompletion : data.completion.Nonempty := by
    exact Finset.card_pos.mp (lt_of_lt_of_le (by norm_num)
      data.completion_card_ge)
  letI : Nonempty ι := ⟨hcompletion.choose⟩
  let R : ℕ → ι → ℝ := fun n ↦
    faceRetraction data.completion (spectralWeight (y (2 * n)))
  let w : ℕ → Fin m → ℝ := orderedCompletionRetraction hlam data hcard
  have hRstep : Summable (fun n ↦ ‖R (n + 1) - R n‖ ^ 2) := by
    simpa only [R] using
      data.face_retraction_even_step_norm_sq_summable hblock
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    hRstep
  have hdist := dist_orderedCompletionRestriction_le
    hlam data hcard (R (n + 1)) (R n)
  have hnorm : ‖w (n + 1) - w n‖ ≤ ‖R (n + 1) - R n‖ := by
    change
      ‖(fun j : Fin m ↦ R (n + 1)
          (orderedSpectralIndexEquiv lam hlam data.completion hcard j)) -
        (fun j : Fin m ↦ R n
          (orderedSpectralIndexEquiv lam hlam data.completion hcard j))‖ ≤
        ‖R (n + 1) - R n‖
    simpa only [dist_eq_norm] using hdist
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The exact two-block return-minus-input chords of the ordered completion
pseudo-orbit have summable squared norm.  Although the pseudo-orbit defect is
obtained only after a shift, the conclusion includes the whole sequence
because a finite prefix does not affect summability. -/
theorem ThreeStepCompletionData.ordered_retraction_return_chord_sq_summable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    Summable (fun n ↦
      ‖threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n) -
        orderedCompletionRetraction hlam data hcard n‖ ^ 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin m → ℝ := orderedCompletionRetraction hlam data hcard
  have hstep : Summable (fun n ↦ ‖w (n + 1) - w n‖ ^ 2) := by
    simpa only [w] using
      data.ordered_retraction_step_norm_sq_summable hlam hblock hcard
  obtain ⟨N, hdefect⟩ := data.ordered_retraction_pseudoorbit hlam hcard
  let wTail : ℕ → Fin m → ℝ := fun n ↦ w (N + n)
  have hstepTail : Summable
      (fun n ↦ ‖wTail (n + 1) - wTail n‖ ^ 2) := by
    have hs := (summable_nat_add_iff N).2 hstep
    simpa [wTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  have hdefectTail : Summable
      (fun n ↦ dist (wTail (n + 1))
        (threeStepWeightReturn mu (wTail n))) := by
    simpa [wTail, w, mu, Nat.add_assoc] using hdefect
  have hreturnTail := summable_return_chord_sq_of_summable_pseudodefect
    (threeStepWeightReturn mu) wTail hdefectTail hstepTail
  apply (summable_nat_add_iff N).1
  simpa [wTail, w, mu, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using hreturnTail

end

end ProofProject
