module

public import ProofProject.FiveNodeCompletionIndividualCocycleRemainder
public import ProofProject.FiveNodeCompletionExternalMassModel

@[expose] public section


/-!
# Uniform one-dimensional pieces of the individual five-node cocycle

The full estimate has two analytically different parts. The
multiplier expression is a finite-dimensional signed-chart problem, while
the moving-root correction is one-dimensional. This module closes the
latter on the exact closed pivot interval. In particular, none of the
moving-gap correction is discarded or absorbed into an unspecified first
variation.
-/

namespace ProofProject

noncomputable section

open Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Exact completion-tail multiplier identity -/

/-- A sum supported on the completion face is exactly the corresponding
sum in ordered coordinates.  This is the bookkeeping needed to specialize
the normalized multiplier identity without replacing the completion
retraction by an exact five-node orbit. -/
theorem sum_completion_orderedCompletionExtension_mul
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) (g : ι → ℝ) :
    ∑ i ∈ data.completion,
        orderedCompletionExtension hlam data hcard w i * g i =
      ∑ j : Fin m, w j *
        g (orderedSpectralIndexEquiv
          lam hlam data.completion hcard j) := by
  calc
    ∑ i ∈ data.completion,
        orderedCompletionExtension hlam data hcard w i * g i =
      ∑ i : ι,
        orderedCompletionExtension hlam data hcard w i * g i := by
        apply Finset.sum_subset (Finset.subset_univ data.completion)
        intro i hiUniv hiCompletion
        simp [orderedCompletionExtension, hiCompletion]
    _ = _ := (sum_orderedCompletionExtension_mul
      hlam data hcard w g).symm

/-- The normalized weighted cocycle on the ambient completion face is
the ordered completion cocycle used by the cluster argument. -/
theorem threeStepWeightedNormalizedLogCocycle_completion_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (external : ι) (beta : Fin m → ℝ) (n : ℕ) :
    threeStepWeightedNormalizedLogCocycle
        (spectralWeight (y (2 * n))) external data.completion
        (orderedCompletionExtension hlam data hcard beta) =
      Real.log (spectralWeight (y (2 * n)) external) +
        ∑ j : Fin m, beta j *
          Real.log (orderedCompletionRetraction hlam data hcard n j) := by
  unfold threeStepWeightedNormalizedLogCocycle
  rw [sum_completion_orderedCompletionExtension_mul]
  rfl

/-- Exact five-node estimates on the actual completion tail, in its ordered normalized
coordinates. The final face-mass term is retained exactly. Thus this
identity does not assert that the completion retraction is an exact orbit. -/
theorem fiveNodeCompletion_normalizedWeightCocycle_increment
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ) (n : ℕ) :
    (Real.log (spectralWeight (y (2 * (n + 1))) external) +
          ∑ j : Fin 5, beta j *
            Real.log (orderedCompletionRetraction hlam data hcard (n + 1) j)) -
        (Real.log (spectralWeight (y (2 * n)) external) +
          ∑ j : Fin 5, beta j *
            Real.log (orderedCompletionRetraction hlam data hcard n j)) =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
            (lam external)| +
        2 * ∑ j : Fin 5, beta j *
          Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard j))| +
        (∑ j : Fin 5, beta j) *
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
  have hw (i : ι) : 0 < spectralWeight Y i := by
    exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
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
  have hmassY : faceMass data.completion (spectralWeight Y) ≠ 0 := by
    exact (data.faceMass_even_spectralWeight_pos_of_nonzero
      hlam hnonzero hcard n).ne'
  have hmassU : faceMass data.completion (spectralWeight U) ≠ 0 := by
    exact (data.faceMass_even_spectralWeight_pos_of_nonzero
      hlam hnonzero hcard (n + 1)).ne'
  have hidentity := threeStepWeightedNormalizedLogCocycle_increment
    (S := data.completion) (beta := betaAmbient)
    hyz hzu (hw external) (fun i _ ↦ hw i) (hM external)
      (fun i _ ↦ hM i) hmassY hmassU
  have hsumMultiplier :
      (∑ i ∈ data.completion, betaAmbient i *
          Real.log |threeStepTwoBlockMultiplier lam Y Z (lam i)|) =
        ∑ j : Fin 5, beta j *
          Real.log
            |threeStepTwoBlockMultiplier lam Y Z
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard j))| := by
    exact sum_completion_orderedCompletionExtension_mul
      hlam data hcard beta
        (fun i ↦ Real.log
          |threeStepTwoBlockMultiplier lam Y Z (lam i)|)
  have hsumBeta :
      (∑ i ∈ data.completion, betaAmbient i) =
        ∑ j : Fin 5, beta j := by
    simpa using sum_completion_orderedCompletionExtension_mul
      hlam data hcard beta (fun _ ↦ (1 : ℝ))
  rw [threeStepWeightedNormalizedLogCocycle_completion_eq
      hlam data hcard external beta (n + 1),
    threeStepWeightedNormalizedLogCocycle_completion_eq
      hlam data hcard external beta n] at hidentity
  rw [hsumMultiplier, hsumBeta] at hidentity
  simpa [Y, Z, U, betaAmbient,
    Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hidentity

/-! ## Exact separation of weight and moving-root corrections -/

/-- The weight-only part of the individual completion cocycle. -/
def fiveNodeCompletionNormalizedWeightLogCocycle
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ) (n : ℕ) : ℝ :=
  Real.log (spectralWeight (y (2 * n)) external) +
    ∑ i : Fin 5, beta i *
      Real.log (orderedCompletionRetraction hlam data hcard n i)

/-- The individual cocycle increment is exactly the sum of its normalized
weight increment and its moving-root correction increment. -/
theorem fiveNodeCompletionIndividualLogCocycle_increment_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (theta : ℕ → ℝ) (correction : ℝ → ℝ) (n : ℕ) :
    fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta correction (n + 1) -
        fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta correction n =
      (fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta (n + 1) -
        fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta n) +
      (correction (theta (n + 1)) - correction (theta n)) := by
  unfold fiveNodeCompletionIndividualLogCocycle
    fiveNodeCompletionNormalizedWeightLogCocycle
  ring

/-- Abstract two-piece remainder addition.  Its hypotheses expose the
moving-root linear term on both sides, so that its cancellation cannot be
silently assumed. -/
theorem fiveNode_individual_add_weight_correction_remainders
    {weightIncrement correctionIncrement main correctionLinear
      Kweight Kcorrection X : ℝ}
    (hweight :
      |weightIncrement - (main - correctionLinear)| ≤ Kweight * X ^ 2)
    (hcorrection :
      |correctionIncrement - correctionLinear| ≤ Kcorrection * X ^ 2) :
    |(weightIncrement + correctionIncrement) - main| ≤
      (Kweight + Kcorrection) * X ^ 2 := by
  have hsplit :
      (weightIncrement + correctionIncrement) - main =
        (weightIncrement - (main - correctionLinear)) +
          (correctionIncrement - correctionLinear) := by ring
  rw [hsplit]
  calc
    _ ≤ |weightIncrement - (main - correctionLinear)| +
        |correctionIncrement - correctionLinear| := abs_add_le _ _
    _ ≤ Kweight * X ^ 2 + Kcorrection * X ^ 2 :=
      add_le_add hweight hcorrection
    _ = (Kweight + Kcorrection) * X ^ 2 := by ring

/-- The face-normalization term in five-node estimates is controlled solely by the two
outside masses. This removes that scalar from the remaining signed-chart
Taylor problem. -/
theorem fiveNode_faceMass_log_difference_bound
    {mass massPlus coefficient : ℝ}
    (hmass : |1 - mass| ≤ 1 / 2)
    (hmassPlus : |1 - massPlus| ≤ 1 / 2) :
    |coefficient * (Real.log mass - Real.log massPlus)| ≤
      2 * |coefficient| * (|1 - mass| + |1 - massPlus|) := by
  have hlog := abs_log_one_sub_le_two_abs hmass
  have hlogPlus := abs_log_one_sub_le_two_abs hmassPlus
  have hmassRewrite : 1 - (1 - mass) = mass := by ring
  have hmassPlusRewrite : 1 - (1 - massPlus) = massPlus := by ring
  rw [hmassRewrite] at hlog
  rw [hmassPlusRewrite] at hlogPlus
  rw [abs_mul]
  calc
    |coefficient| * |Real.log mass - Real.log massPlus| ≤
        |coefficient| * (|Real.log mass| + |Real.log massPlus|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ |coefficient| *
        (2 * |1 - mass| + 2 * |1 - massPlus|) := by
      gcongr
    _ = 2 * |coefficient| * (|1 - mass| + |1 - massPlus|) := by
      ring

/-! ## Distinct-root logarithmic correction -/

/-- Uniform quadratic Taylor remainder for the distinct-root correction
when the omitted completion root lies strictly to the right of the closed
pivot interval.  The small-step radius is half the exact separating gap
`alpha - r`. -/
theorem fiveNode_distinctGapLog_remainder_right
    {ell r alpha theta thetaPlus beta : ℝ}
    (htheta : theta ∈ Icc ell r)
    (hthetaPlus : thetaPlus ∈ Icc ell r)
    (hralpha : r < alpha)
    (hstep : |thetaPlus - theta| ≤ (alpha - r) / 2) :
    |beta *
          (Real.log |alpha - thetaPlus| - Real.log |alpha - theta|) -
        (-beta * (thetaPlus - theta) / (alpha - theta))| ≤
      2 * |beta| * ((thetaPlus - theta) / (alpha - r)) ^ 2 := by
  let d := thetaPlus - theta
  let g := alpha - theta
  let delta := alpha - r
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hgLower : delta ≤ g := by
    dsimp [delta, g]
    linarith [htheta.2]
  have hg : 0 < g := hdelta.trans_le hgLower
  have hgPlus : 0 < alpha - thetaPlus := by
    linarith [hthetaPlus.2]
  have hdg : |d / g| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hg]
    apply (div_le_iff₀ hg).2
    have hd : |d| ≤ delta / 2 := by simpa [d, delta] using hstep
    nlinarith
  have hone : 0 < 1 - d / g := by
    have hupper : d / g ≤ 1 / 2 :=
      (le_abs_self (d / g)).trans hdg
    linarith
  have hfactor : alpha - thetaPlus = g * (1 - d / g) := by
    symm
    calc
      g * (1 - d / g) = g - d := by
        field_simp [hg.ne']
      _ = alpha - thetaPlus := by
        dsimp [d, g]
        ring
  have hlog :
      Real.log |alpha - thetaPlus| - Real.log |alpha - theta| =
        Real.log (1 - d / g) := by
    rw [abs_of_pos hgPlus, show |alpha - theta| = g by
      rw [abs_of_pos (by simpa [g] using hg)]]
    rw [hfactor, Real.log_mul hg.ne' hone.ne']
    ring
  have hscalar := abs_log_one_sub_add_le_two_sq hdg
  have hqUniform : |d / g| ≤ |d / delta| := by
    rw [abs_div, abs_div, abs_of_pos hg, abs_of_pos hdelta]
    exact div_le_div_of_nonneg_left (abs_nonneg d) hdelta hgLower
  have hsq : (d / g) ^ 2 ≤ (d / delta) ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg (d / g))
      (abs_nonneg (d / delta))).2 hqUniform
    simpa [sq_abs] using this
  rw [hlog]
  calc
    |beta * Real.log (1 - d / g) - (-beta * d / g)| =
        |beta| * |Real.log (1 - d / g) + d / g| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |beta| * (2 * (d / g) ^ 2) :=
      mul_le_mul_of_nonneg_left hscalar (abs_nonneg beta)
    _ ≤ |beta| * (2 * (d / delta) ^ 2) := by
      gcongr
    _ = 2 * |beta| * (d / delta) ^ 2 := by ring
    _ = _ := by rfl

/-- Uniform quadratic Taylor remainder for the distinct-root correction
when the omitted completion root lies strictly to the left of the closed
pivot interval. -/
theorem fiveNode_distinctGapLog_remainder_left
    {ell r alpha theta thetaPlus beta : ℝ}
    (htheta : theta ∈ Icc ell r)
    (hthetaPlus : thetaPlus ∈ Icc ell r)
    (halphaell : alpha < ell)
    (hstep : |thetaPlus - theta| ≤ (ell - alpha) / 2) :
    |beta *
          (Real.log |alpha - thetaPlus| - Real.log |alpha - theta|) -
        (beta * (thetaPlus - theta) / (theta - alpha))| ≤
      2 * |beta| * ((thetaPlus - theta) / (ell - alpha)) ^ 2 := by
  let d := thetaPlus - theta
  let g := theta - alpha
  let delta := ell - alpha
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hgLower : delta ≤ g := by
    dsimp [delta, g]
    linarith [htheta.1]
  have hg : 0 < g := hdelta.trans_le hgLower
  have hgPlus : 0 < thetaPlus - alpha := by
    linarith [hthetaPlus.1]
  have hdg : |d / g| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hg]
    apply (div_le_iff₀ hg).2
    have hd : |d| ≤ delta / 2 := by simpa [d, delta] using hstep
    nlinarith
  have hone : 0 < 1 + d / g := by
    have habsLower := neg_abs_le (d / g)
    have hlower : -(1 / 2 : ℝ) ≤ d / g := by linarith
    linarith
  have hfactor : thetaPlus - alpha = g * (1 + d / g) := by
    symm
    calc
      g * (1 + d / g) = g + d := by
        field_simp [hg.ne']
      _ = thetaPlus - alpha := by
        dsimp [d, g]
        ring
  have hlog :
      Real.log |alpha - thetaPlus| - Real.log |alpha - theta| =
        Real.log (1 + d / g) := by
    rw [abs_sub_comm alpha thetaPlus, abs_sub_comm alpha theta]
    rw [abs_of_pos hgPlus, show |theta - alpha| = g by
      rw [abs_of_pos (by simpa [g] using hg)]]
    rw [hfactor, Real.log_mul hg.ne' hone.ne']
    ring
  have hscalar := abs_log_one_add_sub_le_two_sq hdg
  have hqUniform : |d / g| ≤ |d / delta| := by
    rw [abs_div, abs_div, abs_of_pos hg, abs_of_pos hdelta]
    exact div_le_div_of_nonneg_left (abs_nonneg d) hdelta hgLower
  have hsq : (d / g) ^ 2 ≤ (d / delta) ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg (d / g))
      (abs_nonneg (d / delta))).2 hqUniform
    simpa [sq_abs] using this
  rw [hlog]
  calc
    |beta * Real.log (1 + d / g) - beta * d / g| =
        |beta| * |Real.log (1 + d / g) - d / g| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |beta| * (2 * (d / g) ^ 2) :=
      mul_le_mul_of_nonneg_left hscalar (abs_nonneg beta)
    _ ≤ |beta| * (2 * (d / delta) ^ 2) := by
      gcongr
    _ = 2 * |beta| * (d / delta) ^ 2 := by ring
    _ = _ := by rfl

/-- Completion-tail distinct cocycle estimate on the right-root branch.
The only unproved chart input is `hweight`: the normalized multiplier and
face-mass expression after subtracting the displayed moving-root linear
term.  `hstepSq` is the explicit root-shear size and is not suppressed. -/
theorem fiveNodeCompletion_distinctCocycle_remainder_right
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (theta : ℕ → ℝ)
    {ell r alpha betaAlpha main X Kweight L : ℝ} (n : ℕ)
    (htheta : theta n ∈ Icc ell r)
    (hthetaPlus : theta (n + 1) ∈ Icc ell r)
    (hralpha : r < alpha)
    (hstep : |theta (n + 1) - theta n| ≤ (alpha - r) / 2)
    (hstepSq :
      ((theta (n + 1) - theta n) / (alpha - r)) ^ 2 ≤ L * X ^ 2)
    (hweight :
      let weightIncrement :=
        fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta (n + 1) -
          fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta n
      let correctionLinear :=
        -betaAlpha * (theta (n + 1) - theta n) /
          (alpha - theta n)
      |weightIncrement - (main - correctionLinear)| ≤
        Kweight * X ^ 2) :
    |fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ betaAlpha * Real.log |alpha - t|) (n + 1) -
        fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ betaAlpha * Real.log |alpha - t|) n - main| ≤
      (Kweight + 2 * |betaAlpha| * L) * X ^ 2 := by
  let weightIncrement :=
    fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta (n + 1) -
      fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta n
  let correctionIncrement :=
    betaAlpha * Real.log |alpha - theta (n + 1)| -
      betaAlpha * Real.log |alpha - theta n|
  let correctionLinear :=
    -betaAlpha * (theta (n + 1) - theta n) / (alpha - theta n)
  have hcorrection0 := fiveNode_distinctGapLog_remainder_right
    htheta hthetaPlus hralpha hstep (beta := betaAlpha)
  have hcorrection :
      |correctionIncrement - correctionLinear| ≤
        2 * |betaAlpha| *
          ((theta (n + 1) - theta n) / (alpha - r)) ^ 2 := by
    dsimp only [correctionIncrement, correctionLinear]
    convert hcorrection0 using 1 <;> ring
  have hcorrectionScaled :
      |correctionIncrement - correctionLinear| ≤
        (2 * |betaAlpha| * L) * X ^ 2 := by
    refine hcorrection.trans ?_
    calc
      2 * |betaAlpha| *
            ((theta (n + 1) - theta n) / (alpha - r)) ^ 2 ≤
          2 * |betaAlpha| * (L * X ^ 2) :=
        mul_le_mul_of_nonneg_left hstepSq
          (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = (2 * |betaAlpha| * L) * X ^ 2 := by ring
  rw [fiveNodeCompletionIndividualLogCocycle_increment_eq]
  exact fiveNode_individual_add_weight_correction_remainders
    (weightIncrement := weightIncrement)
    (correctionIncrement := correctionIncrement)
    (correctionLinear := correctionLinear)
    (Kweight := Kweight) (Kcorrection := 2 * |betaAlpha| * L)
    (X := X) (by simpa [weightIncrement, correctionLinear] using hweight)
    hcorrectionScaled

/-- Completion-tail distinct cocycle estimate on the left-root branch,
with the opposite derivative orientation of the absolute gap logarithm. -/
theorem fiveNodeCompletion_distinctCocycle_remainder_left
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (theta : ℕ → ℝ)
    {ell r alpha betaAlpha main X Kweight L : ℝ} (n : ℕ)
    (htheta : theta n ∈ Icc ell r)
    (hthetaPlus : theta (n + 1) ∈ Icc ell r)
    (halphaell : alpha < ell)
    (hstep : |theta (n + 1) - theta n| ≤ (ell - alpha) / 2)
    (hstepSq :
      ((theta (n + 1) - theta n) / (ell - alpha)) ^ 2 ≤ L * X ^ 2)
    (hweight :
      let weightIncrement :=
        fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta (n + 1) -
          fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta n
      let correctionLinear :=
        betaAlpha * (theta (n + 1) - theta n) /
          (theta n - alpha)
      |weightIncrement - (main - correctionLinear)| ≤
        Kweight * X ^ 2) :
    |fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ betaAlpha * Real.log |alpha - t|) (n + 1) -
        fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ betaAlpha * Real.log |alpha - t|) n - main| ≤
      (Kweight + 2 * |betaAlpha| * L) * X ^ 2 := by
  let weightIncrement :=
    fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta (n + 1) -
      fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta n
  let correctionIncrement :=
    betaAlpha * Real.log |alpha - theta (n + 1)| -
      betaAlpha * Real.log |alpha - theta n|
  let correctionLinear :=
    betaAlpha * (theta (n + 1) - theta n) / (theta n - alpha)
  have hcorrection0 := fiveNode_distinctGapLog_remainder_left
    htheta hthetaPlus halphaell hstep (beta := betaAlpha)
  have hcorrection :
      |correctionIncrement - correctionLinear| ≤
        2 * |betaAlpha| *
          ((theta (n + 1) - theta n) / (ell - alpha)) ^ 2 := by
    dsimp only [correctionIncrement, correctionLinear]
    convert hcorrection0 using 1 <;> ring
  have hcorrectionScaled :
      |correctionIncrement - correctionLinear| ≤
        (2 * |betaAlpha| * L) * X ^ 2 := by
    refine hcorrection.trans ?_
    calc
      2 * |betaAlpha| *
            ((theta (n + 1) - theta n) / (ell - alpha)) ^ 2 ≤
          2 * |betaAlpha| * (L * X ^ 2) :=
        mul_le_mul_of_nonneg_left hstepSq
          (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = (2 * |betaAlpha| * L) * X ^ 2 := by ring
  rw [fiveNodeCompletionIndividualLogCocycle_increment_eq]
  exact fiveNode_individual_add_weight_correction_remainders
    (weightIncrement := weightIncrement)
    (correctionIncrement := correctionIncrement)
    (correctionLinear := correctionLinear)
    (Kweight := Kweight) (Kcorrection := 2 * |betaAlpha| * L)
    (X := X) (by simpa [weightIncrement, correctionLinear] using hweight)
    hcorrectionScaled

/-! ## Confluent Hermite correction -/

/-- Exact second-order remainder identity for the confluent rational
correction. This is moving-root cancellation before imposing a compact gap bound. -/
theorem fiveNode_confluentGap_remainder_eq
    {kappa c theta thetaPlus : ℝ}
    (hgap : c - theta ≠ 0) (hgapPlus : c - thetaPlus ≠ 0) :
    kappa / (c - thetaPlus) - kappa / (c - theta) -
        kappa * (thetaPlus - theta) / (c - theta) ^ 2 =
      kappa * (thetaPlus - theta) ^ 2 /
        ((c - thetaPlus) * (c - theta) ^ 2) := by
  field_simp [hgap, hgapPlus]
  ring

/-- Coefficient-free uniform bound for the confluent correction.  The
parameter `delta` is the exact lower bound on both moving gaps and is the
only compactness input needed by this one-dimensional term. -/
theorem fiveNode_confluentGap_remainder_bound
    {kappa c theta thetaPlus delta : ℝ}
    (hdelta : 0 < delta)
    (hgap : delta ≤ |c - theta|)
    (hgapPlus : delta ≤ |c - thetaPlus|) :
    |kappa / (c - thetaPlus) - kappa / (c - theta) -
        kappa * (thetaPlus - theta) / (c - theta) ^ 2| ≤
      |kappa| * (thetaPlus - theta) ^ 2 / delta ^ 3 := by
  have hgapNe : c - theta ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hgap
    linarith
  have hgapPlusNe : c - thetaPlus ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hgapPlus
    linarith
  rw [fiveNode_confluentGap_remainder_eq hgapNe hgapPlusNe]
  have hdenom :
      delta ^ 3 ≤ |(c - thetaPlus) * (c - theta) ^ 2| := by
    rw [abs_mul, abs_pow]
    have hsq : delta ^ 2 ≤ |c - theta| ^ 2 := by nlinarith
    have hnonneg : 0 ≤ |c - thetaPlus| := abs_nonneg _
    calc
      delta ^ 3 = delta * delta ^ 2 := by ring
      _ ≤ |c - thetaPlus| * |c - theta| ^ 2 :=
        mul_le_mul hgapPlus hsq (sq_nonneg _) (abs_nonneg _)
  have hdeltaCube : 0 < delta ^ 3 := pow_pos hdelta 3
  have hnum : 0 ≤ |kappa| * (thetaPlus - theta) ^ 2 :=
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  rw [abs_div, abs_mul, abs_pow, sq_abs]
  exact div_le_div_of_nonneg_left hnum hdeltaCube hdenom

/-- Closed-interval specialization when the confluent node is to the right
of the pivot interval. -/
theorem fiveNode_confluentGap_remainder_right
    {ell r c theta thetaPlus kappa : ℝ}
    (htheta : theta ∈ Icc ell r)
    (hthetaPlus : thetaPlus ∈ Icc ell r)
    (hrc : r < c) :
    |kappa / (c - thetaPlus) - kappa / (c - theta) -
        kappa * (thetaPlus - theta) / (c - theta) ^ 2| ≤
      |kappa| * (thetaPlus - theta) ^ 2 / (c - r) ^ 3 := by
  apply fiveNode_confluentGap_remainder_bound (delta := c - r)
  · linarith
  · rw [abs_of_pos (by linarith [htheta.2])]
    linarith [htheta.2]
  · rw [abs_of_pos (by linarith [hthetaPlus.2])]
    linarith [hthetaPlus.2]

/-- Closed-interval specialization when the confluent node is to the left
of the pivot interval. -/
theorem fiveNode_confluentGap_remainder_left
    {ell r c theta thetaPlus kappa : ℝ}
    (htheta : theta ∈ Icc ell r)
    (hthetaPlus : thetaPlus ∈ Icc ell r)
    (hcell : c < ell) :
    |kappa / (c - thetaPlus) - kappa / (c - theta) -
        kappa * (thetaPlus - theta) / (c - theta) ^ 2| ≤
      |kappa| * (thetaPlus - theta) ^ 2 / (ell - c) ^ 3 := by
  apply fiveNode_confluentGap_remainder_bound (delta := ell - c)
  · linarith
  · rw [abs_sub_comm c theta, abs_of_pos (by linarith [htheta.1])]
    linarith [htheta.1]
  · rw [abs_sub_comm c thetaPlus,
      abs_of_pos (by linarith [hthetaPlus.1])]
    linarith [hthetaPlus.1]

/-- Completion-tail confluent cocycle estimate when the tied completion
node lies to the right of the pivot interval.  The exact reciprocal-gap
linear term is exposed in `hweight`; its quadratic moving-root remainder is
proved above. -/
theorem fiveNodeCompletion_confluentCocycle_remainder_right
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (theta : ℕ → ℝ)
    {ell r c kappa main X Kweight L : ℝ} (n : ℕ)
    (htheta : theta n ∈ Icc ell r)
    (hthetaPlus : theta (n + 1) ∈ Icc ell r)
    (hrc : r < c)
    (hstepSq : (theta (n + 1) - theta n) ^ 2 ≤ L * X ^ 2)
    (hweight :
      let weightIncrement :=
        fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta (n + 1) -
          fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta n
      let correctionLinear :=
        kappa * (theta (n + 1) - theta n) / (c - theta n) ^ 2
      |weightIncrement - (main - correctionLinear)| ≤
        Kweight * X ^ 2) :
    |fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ kappa / (c - t)) (n + 1) -
        fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ kappa / (c - t)) n - main| ≤
      (Kweight + |kappa| * L / (c - r) ^ 3) * X ^ 2 := by
  let weightIncrement :=
    fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta (n + 1) -
      fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta n
  let correctionIncrement :=
    kappa / (c - theta (n + 1)) - kappa / (c - theta n)
  let correctionLinear :=
    kappa * (theta (n + 1) - theta n) / (c - theta n) ^ 2
  have hcorrection := fiveNode_confluentGap_remainder_right
    htheta hthetaPlus hrc (kappa := kappa)
  have hgapCube : 0 < (c - r) ^ 3 := pow_pos (by linarith) 3
  have hcoefficient : 0 ≤ |kappa| / (c - r) ^ 3 :=
    div_nonneg (abs_nonneg _) hgapCube.le
  have hcorrectionScaled :
      |correctionIncrement - correctionLinear| ≤
        (|kappa| * L / (c - r) ^ 3) * X ^ 2 := by
    have hcorrection' :
        |correctionIncrement - correctionLinear| ≤
          |kappa| * (theta (n + 1) - theta n) ^ 2 / (c - r) ^ 3 := by
      simpa only [correctionIncrement, correctionLinear] using hcorrection
    exact hcorrection'.trans (by
      calc
      |kappa| * (theta (n + 1) - theta n) ^ 2 / (c - r) ^ 3 =
          (|kappa| / (c - r) ^ 3) *
            (theta (n + 1) - theta n) ^ 2 := by ring
      _ ≤ (|kappa| / (c - r) ^ 3) * (L * X ^ 2) :=
        mul_le_mul_of_nonneg_left hstepSq hcoefficient
      _ = (|kappa| * L / (c - r) ^ 3) * X ^ 2 := by ring)
  rw [fiveNodeCompletionIndividualLogCocycle_increment_eq]
  exact fiveNode_individual_add_weight_correction_remainders
    (weightIncrement := weightIncrement)
    (correctionIncrement := correctionIncrement)
    (correctionLinear := correctionLinear)
    (Kweight := Kweight)
    (Kcorrection := |kappa| * L / (c - r) ^ 3) (X := X)
    (by simpa [weightIncrement, correctionLinear] using hweight)
    hcorrectionScaled

/-- Completion-tail confluent cocycle estimate when the tied completion
node lies to the left of the pivot interval. -/
theorem fiveNodeCompletion_confluentCocycle_remainder_left
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (theta : ℕ → ℝ)
    {ell r c kappa main X Kweight L : ℝ} (n : ℕ)
    (htheta : theta n ∈ Icc ell r)
    (hthetaPlus : theta (n + 1) ∈ Icc ell r)
    (hcell : c < ell)
    (hstepSq : (theta (n + 1) - theta n) ^ 2 ≤ L * X ^ 2)
    (hweight :
      let weightIncrement :=
        fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta (n + 1) -
          fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta n
      let correctionLinear :=
        kappa * (theta (n + 1) - theta n) / (c - theta n) ^ 2
      |weightIncrement - (main - correctionLinear)| ≤
        Kweight * X ^ 2) :
    |fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ kappa / (c - t)) (n + 1) -
        fiveNodeCompletionIndividualLogCocycle
          hlam data hcard external beta theta
            (fun t ↦ kappa / (c - t)) n - main| ≤
      (Kweight + |kappa| * L / (ell - c) ^ 3) * X ^ 2 := by
  let weightIncrement :=
    fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta (n + 1) -
      fiveNodeCompletionNormalizedWeightLogCocycle
          hlam data hcard external beta n
  let correctionIncrement :=
    kappa / (c - theta (n + 1)) - kappa / (c - theta n)
  let correctionLinear :=
    kappa * (theta (n + 1) - theta n) / (c - theta n) ^ 2
  have hcorrection := fiveNode_confluentGap_remainder_left
    htheta hthetaPlus hcell (kappa := kappa)
  have hgapCube : 0 < (ell - c) ^ 3 := pow_pos (by linarith) 3
  have hcoefficient : 0 ≤ |kappa| / (ell - c) ^ 3 :=
    div_nonneg (abs_nonneg _) hgapCube.le
  have hcorrectionScaled :
      |correctionIncrement - correctionLinear| ≤
        (|kappa| * L / (ell - c) ^ 3) * X ^ 2 := by
    have hcorrection' :
        |correctionIncrement - correctionLinear| ≤
          |kappa| * (theta (n + 1) - theta n) ^ 2 / (ell - c) ^ 3 := by
      simpa only [correctionIncrement, correctionLinear] using hcorrection
    exact hcorrection'.trans (by
      calc
      |kappa| * (theta (n + 1) - theta n) ^ 2 / (ell - c) ^ 3 =
          (|kappa| / (ell - c) ^ 3) *
            (theta (n + 1) - theta n) ^ 2 := by ring
      _ ≤ (|kappa| / (ell - c) ^ 3) * (L * X ^ 2) :=
        mul_le_mul_of_nonneg_left hstepSq hcoefficient
      _ = (|kappa| * L / (ell - c) ^ 3) * X ^ 2 := by ring)
  rw [fiveNodeCompletionIndividualLogCocycle_increment_eq]
  exact fiveNode_individual_add_weight_correction_remainders
    (weightIncrement := weightIncrement)
    (correctionIncrement := correctionIncrement)
    (correctionLinear := correctionLinear)
    (Kweight := Kweight)
    (Kcorrection := |kappa| * L / (ell - c) ^ 3) (X := X)
    (by simpa [weightIncrement, correctionLinear] using hweight)
    hcorrectionScaled

end

end ProofProject
