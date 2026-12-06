module

public import ProofProject.SixNodeCompletionWeightedNormalSummability
public import ProofProject.ThreeStepCompletionRegularity
public import ProofProject.ThreeStepCompletionReindexDynamics
public import ProofProject.CompactLipschitz
public import ProofProject.ThreeStepExternalClassification

@[expose] public section


/-!
# Signed-return chord transport to a completion face

The endpoint-safe six-node algebra controls a signed two-block chord, not
the squared-weight chord.  This file expresses that chord directly in weight
variables and compares it with the actual ambient same-parity signed chord.
The comparison is uniform on a common transition compact and loses only a
summable multiple of the exterior completion mass.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed two-block multiplier written entirely in squared-weight
variables. -/
def threeStepWeightSignedTwoBlockMultiplier
    (lam w : ι → ℝ) (i : ι) : ℝ :=
  threeStepWeightEval lam w (lam i) *
      threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) /
    Real.sqrt (threeStepWeightEnergy lam w *
      threeStepWeightEnergy lam (threeStepWeightMap lam w))

/-- The squared signed return-minus-input chord.  If `w = y²`, this is
the sum of `(m_i y_i - y_i)²`; hence no choice of square-root signs enters
the definition. -/
def threeStepWeightSignedReturnChordSq
    (lam w : ι → ℝ) : ℝ :=
  ∑ i, w i * (threeStepWeightSignedTwoBlockMultiplier lam w i - 1) ^ 2

/-- On an exact signed orbit, the weight-side multiplier is the actual
signed two-block multiplier. -/
theorem threeStepWeightSignedTwoBlockMultiplier_spectralWeight
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) (i : ι) :
    threeStepWeightSignedTwoBlockMultiplier lam (spectralWeight (y k)) i =
      threeStepSignedTwoBlockMultiplier lam y i k := by
  unfold threeStepWeightSignedTwoBlockMultiplier
    threeStepSignedTwoBlockMultiplier threeStepBlockProduct
    threeStepOrbitEnergy
  rw [threeStepWeightEval_spectralWeight,
    threeStepWeightEnergy_spectralWeight,
    ← spectralWeight_eq_threeStepWeightMap (hblock k),
    threeStepWeightEval_spectralWeight,
    threeStepWeightEnergy_spectralWeight]

/-- The weight-side signed chord is exactly the actual squared signed chord
at an orbit step. -/
theorem threeStepWeightSignedReturnChordSq_spectralWeight
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) :
    threeStepWeightSignedReturnChordSq lam (spectralWeight (y k)) =
      threeStepSameParityChordSq y k := by
  unfold threeStepWeightSignedReturnChordSq
    threeStepSameParityChordSq
  apply Finset.sum_congr rfl
  intro i _
  rw [threeStepWeightSignedTwoBlockMultiplier_spectralWeight hblock]
  unfold spectralWeight
  have hreturn := threeStep_two_block_recurrence
    (hblock k) (hblock (k + 1)) i
  change y k i ^ 2 *
      (threeStepSignedTwoBlockMultiplier lam y i k - 1) ^ 2 =
    (y (k + 2) i - y k i) ^ 2
  rw [show y (k + 2) i =
      threeStepSignedTwoBlockMultiplier lam y i k * y k i by
    calc
      y (k + 2) i =
          threeStepBlockProduct lam (y k) (y (k + 1)) (lam i) * y k i /
            Real.sqrt (threeStepOrbitEnergy lam y k *
              threeStepOrbitEnergy lam y (k + 1)) := by
        simpa [Nat.add_assoc, threeStepOrbitEnergy] using hreturn
      _ = threeStepSignedTwoBlockMultiplier lam y i k * y k i := by
        unfold threeStepSignedTwoBlockMultiplier
        ring]
  ring

/-- Smoothness of the signed multiplier vector on the regular two-block
locus. -/
theorem contDiffAt_threeStepWeightSignedTwoBlockMultiplier
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (_henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (henergyProductPos : 0 < threeStepWeightEnergy lam w *
      threeStepWeightEnergy lam (threeStepWeightMap lam w)) :
    ContDiffAt ℝ ⊤
      (threeStepWeightSignedTwoBlockMultiplier lam) w := by
  rw [contDiffAt_pi]
  intro i
  have hmap := contDiffAt_threeStepWeightMap lam hdet henergy
  have heval0 := contDiffAt_threeStepWeightEval lam hdet (lam i)
  have heval1 :=
    (contDiffAt_threeStepWeightEval lam hdetNext (lam i)).comp w hmap
  have henergy0 := contDiffAt_threeStepWeightEnergy lam hdet
  have henergy1 :=
    (contDiffAt_threeStepWeightEnergy lam hdetNext).comp w hmap
  have hden := (henergy0.mul henergy1).sqrt henergyProductPos.ne'
  unfold threeStepWeightSignedTwoBlockMultiplier
  exact (heval0.mul heval1).div hden
    (Real.sqrt_pos.2 henergyProductPos).ne'

/-- One Lipschitz constant controls the full signed-multiplier vector on a
transition compact. -/
theorem exists_real_lipschitz_bound_threeStepWeightSignedTwoBlockMultiplier_transitionCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightTransitionCompact lam delta energy,
        ∀ v ∈ threeStepWeightTransitionCompact lam delta energy,
          dist (threeStepWeightSignedTwoBlockMultiplier lam w)
              (threeStepWeightSignedTwoBlockMultiplier lam v) ≤
            L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightTransitionCompact lam hdelta henergy)
  intro w hw
  have hE0 : 0 < threeStepWeightEnergy lam w := henergy.trans_le hw.1.2
  have hE1 : 0 < threeStepWeightEnergy lam
      (threeStepWeightMap lam w) := henergy.trans_le hw.2.2
  exact (contDiffAt_threeStepWeightSignedTwoBlockMultiplier lam
    (threeStepWeightRegularCompact_det_ne hdelta hw.1)
    hE0.ne'
    (threeStepWeightRegularCompact_det_ne hdelta hw.2)
    hE1.ne' (mul_pos hE0 hE1)).of_le (by simp)

/-- Under the half-mass hypothesis, normalized face retraction increases no
coordinate by more than a factor two. -/
theorem faceRetraction_le_two_mul
    {S : Finset ι} {w : ι → ℝ}
    (hw : w ∈ stdSimplex ℝ ι)
    (hhalf : weightOutsideMass S w ≤ 1 / 2) (i : ι) :
    faceRetraction S w i ≤ 2 * w i := by
  let U := weightOutsideMass S w
  let m := faceMass S w
  have hU0 : 0 ≤ U := by
    unfold U weightOutsideMass
    exact Finset.sum_nonneg fun j _ ↦ hw.1 j
  have hmU : m + U = 1 := by
    simpa [m, U, weightOutsideMass, hw.2] using faceMass_add_outsideMass S w
  have hhalfU : U ≤ 1 / 2 := by simpa [U] using hhalf
  have hmhalf : 1 / 2 ≤ m := by
    linarith
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hmhalf
  by_cases hi : i ∈ S
  · rw [faceRetraction, if_pos hi]
    apply (div_le_iff₀ hmpos).2
    have hscale : 1 ≤ 2 * m := by linarith
    nlinarith [hw.1 i]
  · simp [faceRetraction, hi, hw.1 i]

/-- A normalized face retraction transports the signed two-block chord with
only a linear exterior-mass loss.  The estimate is endpoint-safe: no lower
bound on an individual retained weight is used. -/
theorem threeStepWeightSignedReturnChordSq_faceRetraction_le
    {lam w : ι → ℝ} {S : Finset ι} {L : ℝ}
    (hw : w ∈ stdSimplex ℝ ι)
    (hhalf : weightOutsideMass S w ≤ 1 / 2)
    (hL : 0 ≤ L)
    (hLip :
      dist
          (threeStepWeightSignedTwoBlockMultiplier lam
            (faceRetraction S w))
          (threeStepWeightSignedTwoBlockMultiplier lam w) ≤
        L * dist (faceRetraction S w) w) :
    threeStepWeightSignedReturnChordSq lam (faceRetraction S w) ≤
      4 * threeStepWeightSignedReturnChordSq lam w +
        8 * L ^ 2 * weightOutsideMass S w := by
  let r := faceRetraction S w
  let U := weightOutsideMass S w
  let mr := threeStepWeightSignedTwoBlockMultiplier lam r
  let mw := threeStepWeightSignedTwoBlockMultiplier lam w
  have hU0 : 0 ≤ U := by
    unfold U weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ hw.1 i
  have hUone : U ≤ 1 := by
    have hhalfU : U ≤ 1 / 2 := by simpa [U] using hhalf
    linarith
  have hrSimplex : r ∈ stdSimplex ℝ ι := by
    dsimp [r]
    exact faceRetraction_mem_stdSimplex hw (by
      simpa [weightOutsideMass] using hhalf)
  have hrle (i : ι) : r i ≤ 2 * w i := by
    simpa [r] using faceRetraction_le_two_mul hw hhalf i
  have hdist : dist r w ≤ 2 * U := by
    dsimp [r, U]
    exact faceRetraction_dist_le_twice_outsideMass hw.1 hw.2 (by
      simpa [weightOutsideMass] using hhalf)
  have hmrw : dist mr mw ≤ L * dist r w := by
    simpa [mr, mw, r] using hLip
  have hcoord (i : ι) : (mr i - mw i) ^ 2 ≤ (2 * L * U) ^ 2 := by
    have hpi : ‖mr i - mw i‖ ≤ ‖mr - mw‖ := by
      have h := norm_le_pi_norm (mr - mw) i
      simpa only [Pi.sub_apply] using h
    have hnorm : ‖mr - mw‖ ≤ L * dist r w := by
      simpa [dist_eq_norm] using hmrw
    have hLU : L * dist r w ≤ 2 * L * U := by
      nlinarith
    have habs : |mr i - mw i| ≤ 2 * L * U := by
      simpa [Real.norm_eq_abs] using hpi.trans (hnorm.trans hLU)
    simpa [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (mr i - mw i)) habs 2
  have hfirst :
      ∑ i, r i * (mw i - 1) ^ 2 ≤
        2 * ∑ i, w i * (mw i - 1) ^ 2 := by
    calc
      ∑ i, r i * (mw i - 1) ^ 2 ≤
          ∑ i, (2 * w i) * (mw i - 1) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hrle i) (sq_nonneg _)
      _ = 2 * ∑ i, w i * (mw i - 1) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hsecond :
      ∑ i, r i * (mr i - mw i) ^ 2 ≤ (2 * L * U) ^ 2 := by
    calc
      ∑ i, r i * (mr i - mw i) ^ 2 ≤
          ∑ i, r i * (2 * L * U) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hcoord i) (hrSimplex.1 i)
      _ = (2 * L * U) ^ 2 := by
        rw [← Finset.sum_mul, hrSimplex.2, one_mul]
  unfold threeStepWeightSignedReturnChordSq
  change ∑ i, r i * (mr i - 1) ^ 2 ≤
    4 * ∑ i, w i * (mw i - 1) ^ 2 + 8 * L ^ 2 * U
  calc
    ∑ i, r i * (mr i - 1) ^ 2 ≤
        ∑ i, 2 * (r i * (mw i - 1) ^ 2 +
          r i * (mr i - mw i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hri := hrSimplex.1 i
      have hsquare : (mr i - 1) ^ 2 ≤
          2 * ((mw i - 1) ^ 2 + (mr i - mw i) ^ 2) := by
        nlinarith [sq_nonneg ((mw i - 1) - (mr i - mw i))]
      nlinarith [mul_nonneg hri
        (sub_nonneg.mpr hsquare)]
    _ = 2 * (∑ i, r i * (mw i - 1) ^ 2) +
        2 * (∑ i, r i * (mr i - mw i) ^ 2) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (2 * ∑ i, w i * (mw i - 1) ^ 2) +
        2 * (2 * L * U) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num))
        (mul_le_mul_of_nonneg_left hsecond (by norm_num))
    _ ≤ 4 * ∑ i, w i * (mw i - 1) ^ 2 + 8 * L ^ 2 * U := by
      nlinarith [mul_nonneg hU0 (sub_nonneg.mpr hUone)]

/-- On a common transition compact the preceding endpoint-safe estimate has
a single constant depending only on that compact. -/
theorem exists_threeStepWeightSignedReturnChordSq_faceRetraction_le_of_mem_transitionCompact
    (lam : ι → ℝ) {S : Finset ι} {w : ι → ℝ}
    {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hw : w ∈ threeStepWeightTransitionCompact lam delta energy)
    (hr : faceRetraction S w ∈
      threeStepWeightTransitionCompact lam delta energy)
    (hhalf : weightOutsideMass S w ≤ 1 / 2) :
    ∃ L : ℝ, 0 ≤ L ∧
      threeStepWeightSignedReturnChordSq lam (faceRetraction S w) ≤
        4 * threeStepWeightSignedReturnChordSq lam w +
          8 * L ^ 2 * weightOutsideMass S w := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightSignedTwoBlockMultiplier_transitionCompact
      lam hdelta henergy
  refine ⟨L, hL, ?_⟩
  exact threeStepWeightSignedReturnChordSq_faceRetraction_le
    hw.1.1.1 hhalf hL (hLip _ hr _ hw)

/-- Reindexing a completion face does not change its signed two-block
multiplier. -/
theorem threeStepWeightSignedTwoBlockMultiplier_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) (j : Fin m) :
    threeStepWeightSignedTwoBlockMultiplier
        (orderedCompletionSpectrum hlam data hcard) w j =
      threeStepWeightSignedTwoBlockMultiplier lam
        (orderedCompletionExtension hlam data hcard w)
        (orderedSpectralIndexEquiv lam hlam data.completion hcard j) := by
  unfold threeStepWeightSignedTwoBlockMultiplier
  rw [threeStepWeightEval_orderedCompletionExtension,
    threeStepWeightEnergy_orderedCompletionExtension,
    threeStepWeightEval_orderedCompletionExtension,
    threeStepWeightEnergy_orderedCompletionExtension,
    orderedCompletionExtension_threeStepWeightMap]
  rfl

/-- Consequently the ordered and ambient zero-extension signed chords are
identical. -/
theorem threeStepWeightSignedReturnChordSq_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) :
    threeStepWeightSignedReturnChordSq
        (orderedCompletionSpectrum hlam data hcard) w =
      threeStepWeightSignedReturnChordSq lam
        (orderedCompletionExtension hlam data hcard w) := by
  unfold threeStepWeightSignedReturnChordSq
  calc
    ∑ j, w j *
          (threeStepWeightSignedTwoBlockMultiplier
              (orderedCompletionSpectrum hlam data hcard) w j - 1) ^ 2 =
        ∑ j, w j *
          (threeStepWeightSignedTwoBlockMultiplier lam
              (orderedCompletionExtension hlam data hcard w)
              (orderedSpectralIndexEquiv lam hlam data.completion hcard j) -
            1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [threeStepWeightSignedTwoBlockMultiplier_orderedCompletionExtension]
    _ = ∑ i, orderedCompletionExtension hlam data hcard w i *
          (threeStepWeightSignedTwoBlockMultiplier lam
              (orderedCompletionExtension hlam data hcard w) i - 1) ^ 2 :=
      by
        simpa using
          (sum_orderedCompletionExtension_mul hlam data hcard w
            (fun i ↦ (threeStepWeightSignedTwoBlockMultiplier lam
              (orderedCompletionExtension hlam data hcard w) i - 1) ^ 2))

namespace SixNodeCanonicalThreeStepData

/-- Rational affine-remainder coordinate for the first factor step of one
canonical three-update block. -/
def phaseZeroChordQuotient
    {lam w : Fin 6 → ℝ} (data : SixNodeCanonicalThreeStepData lam w)
    (i : Fin 6) : ℝ :=
  (sixNodeFactorRemainder data.phase0.secondKind
      (sixNodeNodalPolynomial lam * data.normal0)).eval (lam i) /
    data.phase0.secondKind.eval (lam i)

/-- The scalar common to all six multiplier defects in the first factor
step. -/
def phaseZeroChordCenter
    {lam w : Fin 6 → ℝ} (data : SixNodeCanonicalThreeStepData lam w) : ℝ :=
  data.phase1.energy - Real.sqrt (data.phase0.energy * data.phase1.energy)

theorem phaseZero_energy_pos
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w) :
    0 < data.phase0.energy := by
  rw [data.phase0_canonical.energy_eq]
  apply sixNode_threeStepWeightEnergy_pos_of_positive hord.injective
  intro i
  simpa using data.weight_positive (0 : Fin 4) i

theorem phaseOne_energy_pos
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w) :
    0 < data.phase1.energy := by
  rw [data.phase1_canonical.energy_eq]
  apply sixNode_threeStepWeightEnergy_pos_of_positive hord.injective
  intro i
  simpa using data.weight_positive (1 : Fin 4) i

/-- A single continuous functional bounding all cubic evaluations and the
energy on a regular weight compact. -/
def threeStepWeightPhaseBoundFunctional
    (lam w : Fin 6 → ℝ) : ℝ :=
  (∑ i, |threeStepWeightEval lam w (lam i)|) +
    |threeStepWeightEnergy lam w|

theorem exists_threeStepWeightPhase_bound_regularCompact
    (lam : Fin 6 → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) :
    ∃ B : ℝ, 0 < B ∧
      ∀ w ∈ threeStepWeightRegularCompact lam delta energy,
        (∀ i : Fin 6, |threeStepWeightEval lam w (lam i)| ≤ B) ∧
          threeStepWeightEnergy lam w ≤ B := by
  let K := threeStepWeightRegularCompact lam delta energy
  let F := threeStepWeightPhaseBoundFunctional lam
  have hK : IsCompact K :=
    isCompact_threeStepWeightRegularCompact lam hdelta
  have hcontinuous : ContinuousOn F K := by
    intro w hw
    have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
      threeStepWeightRegularCompact_det_ne hdelta hw
    change ContinuousWithinAt F K w
    apply ContinuousAt.continuousWithinAt
    unfold F threeStepWeightPhaseBoundFunctional ContinuousAt
    apply Tendsto.add
    · apply tendsto_finsetSum
      intro i _
      exact (contDiffAt_threeStepWeightEval lam hdet (lam i)).continuousAt.abs
    · exact (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.abs
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcontinuous
  let B := max 1 M
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro w hw
  have hFB : F w ≤ B :=
    (hM (mem_image_of_mem F hw)).trans (le_max_right _ _)
  constructor
  · intro i
    calc
      |threeStepWeightEval lam w (lam i)| ≤
          ∑ j, |threeStepWeightEval lam w (lam j)| :=
        Finset.single_le_sum
          (f := fun j : Fin 6 ↦ |threeStepWeightEval lam w (lam j)|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      _ ≤ F w := by
        dsimp [F, threeStepWeightPhaseBoundFunctional]
        exact le_add_of_nonneg_right (abs_nonneg _)
      _ ≤ B := hFB
  · calc
      threeStepWeightEnergy lam w ≤ |threeStepWeightEnergy lam w| :=
        le_abs_self _
      _ ≤ F w := by
        dsimp [F, threeStepWeightPhaseBoundFunctional]
        exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ B := hFB

/-- A strict separated recovered quadratic does not vanish at any spectral
node. -/
theorem phaseZero_secondKind_eval_node_ne_zero
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma)
    (i : Fin 6) : data.phase0.secondKind.eval (lam i) ≠ 0 := by
  have hfactor := monicQuadratic_eq_of_returnedRootPair
    data.phase0.secondKind_monic hroot.1
  rcases hroot.2.1 with ⟨hrhoLower, hrhoUpper⟩
  rcases hroot.2.2 with ⟨hsigmaLower, hsigmaUpper⟩
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  rw [hfactor, eval_mul]
  simp only [eval_sub, eval_X, eval_C]
  fin_cases i
  · change (lam 0 - rho) * (lam 0 - sigma) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 1 - rho) * (lam 1 - sigma) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 2 - rho) * (lam 2 - sigma) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 3 - rho) * (lam 3 - sigma) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 4 - rho) * (lam 4 - sigma) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 5 - rho) * (lam 5 - sigma) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith

/-- The weight-side multiplier is the product of the first two canonical
phase cubics divided by the geometric-mean energy. -/
theorem phaseZero_signedMultiplier_eq
    {lam w : Fin 6 → ℝ}
    (data : SixNodeCanonicalThreeStepData lam w) (i : Fin 6) :
    threeStepWeightSignedTwoBlockMultiplier lam w i =
      data.phase0.cubic.eval (lam i) * data.phase1.cubic.eval (lam i) /
        Real.sqrt (data.phase0.energy * data.phase1.energy) := by
  have hc0 : threeStepWeightEval lam w (lam i) =
      data.phase0.cubic.eval (lam i) := by
    calc
      threeStepWeightEval lam w (lam i) =
          (sixNodeCanonicalCubic lam w).eval (lam i) := by
        rw [sixNodeCanonicalCubic_eval]
      _ = data.phase0.cubic.eval (lam i) := by
        have h := congrArg (fun p : Polynomial ℝ ↦ p.eval (lam i))
          data.phase0_canonical.cubic_eq
        simpa using h.symm
  have hE0 : threeStepWeightEnergy lam w = data.phase0.energy :=
    data.phase0_canonical.energy_eq.symm
  have hc1 : threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) =
      data.phase1.cubic.eval (lam i) := by
    rw [← sixNodeCanonicalCubic_eval,
      data.phase1_canonical.cubic_eq]
    rfl
  have hE1 : threeStepWeightEnergy lam (threeStepWeightMap lam w) =
      data.phase1.energy := by
    rw [data.phase1_canonical.energy_eq]
    rfl
  unfold threeStepWeightSignedTwoBlockMultiplier
  rw [hc0, hc1, hE0, hE1]

/-- One signed multiplier coordinate is exactly the rational-remainder
coordinate after multiplication by the phase-energy product. -/
theorem phaseZero_signedMultiplier_component_sq
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma)
    (i : Fin 6) :
    data.phase0.energy * data.phase1.energy *
        (w i *
          (threeStepWeightSignedTwoBlockMultiplier lam w i - 1) ^ 2) =
      data.phase0.weight i *
        (data.phaseZeroChordCenter - data.phaseZeroChordQuotient i) ^ 2 := by
  have hE0 := data.phaseZero_energy_pos hord
  have hE1 := data.phaseOne_energy_pos hord
  have hK := data.phaseZero_secondKind_eval_node_ne_zero hord hroot i
  have hcomponent := data.chain.1.signedChord_component_sq
    hE0 hE1 i hK
      (y := (1 : ℝ))
      (yPlus := data.phase0.cubic.eval (lam i) *
        data.phase1.cubic.eval (lam i) /
          Real.sqrt (data.phase0.energy * data.phase1.energy)) (by ring)
  have hweight : data.phase0.weight i = w i :=
    congrFun data.phase0_canonical.weight_eq i
  have hprod : data.phase0.energy * data.phase1.energy ≠ 0 :=
    (mul_pos hE0 hE1).ne'
  have hcomponent' :
      (data.phase0.cubic.eval (lam i) *
          data.phase1.cubic.eval (lam i) /
            Real.sqrt (data.phase0.energy * data.phase1.energy) - 1) ^ 2 =
        1 / (data.phase0.energy * data.phase1.energy) *
          (data.phaseZeroChordCenter - data.phaseZeroChordQuotient i) ^ 2 := by
    simpa [phaseZeroChordCenter, phaseZeroChordQuotient] using hcomponent
  rw [data.phaseZero_signedMultiplier_eq i, hcomponent', hweight]
  field_simp [hprod]

theorem phaseZeroChordRemainder_eval_lowerRoot
    {lam w : Fin 6 → ℝ}
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma) :
    (sixNodeFactorRemainder data.phase0.secondKind
        (sixNodeNodalPolynomial lam * data.normal0)).eval rho =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerNodalGapQuotient lam rho * data.normal0.eval rho := by
  have heval := sixNodeFactorRemainder_eval_of_root
    (F := sixNodeNodalPolynomial lam * data.normal0) hroot.1.1
  rw [heval, eval_mul,
    sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient]

theorem phaseZeroChordRemainder_eval_upperRoot
    {lam w : Fin 6 → ℝ}
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma) :
    (sixNodeFactorRemainder data.phase0.secondKind
        (sixNodeNodalPolynomial lam * data.normal0)).eval sigma =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperNodalGapQuotient lam sigma * data.normal0.eval sigma := by
  have heval := sixNodeFactorRemainder_eval_of_root
    (F := sixNodeNodalPolynomial lam * data.normal0) hroot.1.2.1
  rw [heval, eval_mul,
    sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient]

/-- Exact lower paired-node quotient row for one canonical block. -/
theorem phaseZero_lowerEndpoint_quotientDifference_eq_matrixRow
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma) :
    data.phaseZeroChordQuotient 1 - data.phaseZeroChordQuotient 2 =
      (lam 2 - lam 1) / (sigma - rho) *
        (sixNodeLowerNodalGapQuotient lam rho * data.normal0.eval rho +
          sixNodeEndpointLowerCoupling lam rho sigma *
            data.normal0.eval sigma) := by
  let R := sixNodeFactorRemainder data.phase0.secondKind
    (sixNodeNodalPolynomial lam * data.normal0)
  have hfactor : data.phase0.secondKind =
      (X - C rho) * (X - C sigma) :=
    monicQuadratic_eq_of_returnedRootPair
      data.phase0.secondKind_monic hroot.1
  have hR : R.natDegree ≤ 1 :=
    sixNodeFactorRemainder_natDegree_le_one
      (F := sixNodeNodalPolynomial lam * data.normal0)
      data.phase0.secondKind_monic
  have hrho := hroot.2.1
  have hsigma := hroot.2.2
  have hrs : rho ≠ sigma := hroot.1.2.2
  have h1r : lam 1 ≠ rho := ne_of_lt hrho.1
  have h2r : lam 2 ≠ rho := ne_of_gt hrho.2
  have h1s : lam 1 ≠ sigma :=
    ne_of_lt ((hord.2.1.trans hord.2.2.1).trans hsigma.1)
  have h2s : lam 2 ≠ sigma :=
    ne_of_lt (hord.2.2.1.trans hsigma.1)
  have hdiff := affinePolynomial_div_quadratic_eval_sub_of_eq_split
    (R := R) hR hfactor hrs h1r h1s h2r h2s
  change data.phaseZeroChordQuotient 1 -
      data.phaseZeroChordQuotient 2 = _
  calc
    data.phaseZeroChordQuotient 1 - data.phaseZeroChordQuotient 2 =
        (lam 2 - lam 1) / (rho - sigma) *
          (R.eval rho / ((lam 1 - rho) * (lam 2 - rho)) -
            R.eval sigma / ((lam 1 - sigma) * (lam 2 - sigma))) := by
      simpa [phaseZeroChordQuotient, R] using hdiff
    _ = _ := by
      rw [show R.eval rho =
            sixNodeLowerRootGapWeight lam rho *
              sixNodeLowerNodalGapQuotient lam rho *
                data.normal0.eval rho by
          simpa [R] using data.phaseZeroChordRemainder_eval_lowerRoot hroot,
        show R.eval sigma =
            sixNodeUpperRootGapWeight lam sigma *
              sixNodeUpperNodalGapQuotient lam sigma *
                data.normal0.eval sigma by
          simpa [R] using data.phaseZeroChordRemainder_eval_upperRoot hroot]
      unfold sixNodeEndpointLowerCoupling
        sixNodeLowerRootGapWeight sixNodeUpperRootGapWeight
      field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm,
        sub_ne_zero.mpr h1r, sub_ne_zero.mpr h2r,
        sub_ne_zero.mpr h1s, sub_ne_zero.mpr h2s]
      ring

/-- Exact upper paired-node quotient row for one canonical block. -/
theorem phaseZero_upperEndpoint_quotientDifference_eq_matrixRow
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma) :
    data.phaseZeroChordQuotient 3 - data.phaseZeroChordQuotient 4 =
      -((lam 4 - lam 3) / (sigma - rho)) *
        (sixNodeEndpointUpperCoupling lam rho sigma *
            data.normal0.eval rho +
          sixNodeUpperNodalGapQuotient lam sigma *
            data.normal0.eval sigma) := by
  let R := sixNodeFactorRemainder data.phase0.secondKind
    (sixNodeNodalPolynomial lam * data.normal0)
  have hfactor : data.phase0.secondKind =
      (X - C rho) * (X - C sigma) :=
    monicQuadratic_eq_of_returnedRootPair
      data.phase0.secondKind_monic hroot.1
  have hR : R.natDegree ≤ 1 :=
    sixNodeFactorRemainder_natDegree_le_one
      (F := sixNodeNodalPolynomial lam * data.normal0)
      data.phase0.secondKind_monic
  have hrho := hroot.2.1
  have hsigma := hroot.2.2
  have hrs : rho ≠ sigma := hroot.1.2.2
  have h3r : lam 3 ≠ rho := ne_of_gt (hrho.2.trans hord.2.2.1)
  have h4r : lam 4 ≠ rho :=
    ne_of_gt (hrho.2.trans (hord.2.2.1.trans hord.2.2.2.1))
  have h3s : lam 3 ≠ sigma := ne_of_lt hsigma.1
  have h4s : lam 4 ≠ sigma := ne_of_gt hsigma.2
  have hdiff := affinePolynomial_div_quadratic_eval_sub_of_eq_split
    (R := R) hR hfactor hrs h3r h3s h4r h4s
  change data.phaseZeroChordQuotient 3 -
      data.phaseZeroChordQuotient 4 = _
  calc
    data.phaseZeroChordQuotient 3 - data.phaseZeroChordQuotient 4 =
        (lam 4 - lam 3) / (rho - sigma) *
          (R.eval rho / ((lam 3 - rho) * (lam 4 - rho)) -
            R.eval sigma / ((lam 3 - sigma) * (lam 4 - sigma))) := by
      simpa [phaseZeroChordQuotient, R] using hdiff
    _ = _ := by
      rw [show R.eval rho =
            sixNodeLowerRootGapWeight lam rho *
              sixNodeLowerNodalGapQuotient lam rho *
                data.normal0.eval rho by
          simpa [R] using data.phaseZeroChordRemainder_eval_lowerRoot hroot,
        show R.eval sigma =
            sixNodeUpperRootGapWeight lam sigma *
              sixNodeUpperNodalGapQuotient lam sigma *
                data.normal0.eval sigma by
          simpa [R] using data.phaseZeroChordRemainder_eval_upperRoot hroot]
      unfold sixNodeEndpointUpperCoupling
        sixNodeLowerRootGapWeight sixNodeUpperRootGapWeight
      field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm,
        sub_ne_zero.mpr h3r, sub_ne_zero.mpr h4r,
        sub_ne_zero.mpr h3s, sub_ne_zero.mpr h4s]
      ring

theorem phaseZero_cubic_eval_node_ne_zero
    {lam w : Fin 6 → ℝ}
    (data : SixNodeCanonicalThreeStepData lam w)
    (i : Fin 6) (hnodal : sixNodeNodalWeight lam i ≠ 0)
    (hK : data.phase0.secondKind.eval (lam i) ≠ 0) :
    data.phase0.cubic.eval (lam i) ≠ 0 := by
  intro hcubic
  have hrec := data.phase0.recovery i
  rw [hcubic, mul_zero] at hrec
  have hright : data.phase0.energy * sixNodeNodalWeight lam i *
      data.phase0.secondKind.eval (lam i) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero data.phase0.energy_ne hnodal)
      hK
  exact hright hrec.symm

theorem phaseZero_lowerEndpoint_pairVariance
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma unitOneMin unitTwoMin : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma)
    (hunitOneMin : 0 < unitOneMin) (hunitTwoMin : 0 < unitTwoMin)
    (hunitOne : unitOneMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit data.phase0 rho sigma)
    (hunitTwo : unitTwoMin ≤
      sixNodeLowerRightEndpointRecoveryUnit data.phase0 rho sigma) :
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
          sixNodeLowerRootGapWeight lam rho *
          (data.phaseZeroChordQuotient 1 -
            data.phaseZeroChordQuotient 2) ^ 2 ≤
      data.phase0.energy * data.phase1.energy *
        (w 1 * (threeStepWeightSignedTwoBlockMultiplier lam w 1 - 1) ^ 2 +
          w 2 *
            (threeStepWeightSignedTwoBlockMultiplier lam w 2 - 1) ^ 2) := by
  have hfactor : data.phase0.secondKind =
      (X - C rho) * (X - C sigma) :=
    monicQuadratic_eq_of_returnedRootPair
      data.phase0.secondKind_monic hroot.1
  have hK1 := data.phaseZero_secondKind_eval_node_ne_zero hord hroot 1
  have hK2 := data.phaseZero_secondKind_eval_node_ne_zero hord hroot 2
  have hcubic1 := data.phaseZero_cubic_eval_node_ne_zero 1
    (sixNodeNodalWeight_one_pos hord).ne' hK1
  have hcubic2 := data.phaseZero_cubic_eval_node_ne_zero 2
    (sixNodeNodalWeight_two_neg hord).ne hK2
  have hvariance := data.phase0.lowerEndpoint_weightedVariance_lowerBound
    hfactor hcubic1 hcubic2 hroot.2.1
    hunitOneMin hunitTwoMin hunitOne hunitTwo
    (c := data.phaseZeroChordCenter)
    (A := data.phaseZeroChordQuotient 1)
    (B := data.phaseZeroChordQuotient 2)
  have hcomp1 := data.phaseZero_signedMultiplier_component_sq
    hord hroot 1
  have hcomp2 := data.phaseZero_signedMultiplier_component_sq
    hord hroot 2
  calc
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
          sixNodeLowerRootGapWeight lam rho *
          (data.phaseZeroChordQuotient 1 -
            data.phaseZeroChordQuotient 2) ^ 2 ≤
        data.phase0.weight 1 *
            (data.phaseZeroChordCenter - data.phaseZeroChordQuotient 1) ^ 2 +
          data.phase0.weight 2 *
            (data.phaseZeroChordCenter - data.phaseZeroChordQuotient 2) ^ 2 :=
      hvariance
    _ = data.phase0.energy * data.phase1.energy *
          (w 1 *
              (threeStepWeightSignedTwoBlockMultiplier lam w 1 - 1) ^ 2) +
        data.phase0.energy * data.phase1.energy *
          (w 2 *
              (threeStepWeightSignedTwoBlockMultiplier lam w 2 - 1) ^ 2) := by
      rw [← hcomp1, ← hcomp2]
    _ = _ := by ring

theorem phaseZero_upperEndpoint_pairVariance
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma unitThreeMin unitFourMin : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma)
    (hunitThreeMin : 0 < unitThreeMin) (hunitFourMin : 0 < unitFourMin)
    (hunitThree : unitThreeMin ≤
      sixNodeUpperLeftEndpointRecoveryUnit data.phase0 rho sigma)
    (hunitFour : unitFourMin ≤
      sixNodeUpperRightEndpointRecoveryUnit data.phase0 rho sigma) :
    (unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)) *
          sixNodeUpperRootGapWeight lam sigma *
          (data.phaseZeroChordQuotient 3 -
            data.phaseZeroChordQuotient 4) ^ 2 ≤
      data.phase0.energy * data.phase1.energy *
        (w 3 * (threeStepWeightSignedTwoBlockMultiplier lam w 3 - 1) ^ 2 +
          w 4 *
            (threeStepWeightSignedTwoBlockMultiplier lam w 4 - 1) ^ 2) := by
  have hfactor : data.phase0.secondKind =
      (X - C rho) * (X - C sigma) :=
    monicQuadratic_eq_of_returnedRootPair
      data.phase0.secondKind_monic hroot.1
  have hK3 := data.phaseZero_secondKind_eval_node_ne_zero hord hroot 3
  have hK4 := data.phaseZero_secondKind_eval_node_ne_zero hord hroot 4
  have hcubic3 := data.phaseZero_cubic_eval_node_ne_zero 3
    (sixNodeNodalWeight_three_pos hord).ne' hK3
  have hcubic4 := data.phaseZero_cubic_eval_node_ne_zero 4
    (sixNodeNodalWeight_four_neg hord).ne hK4
  have hvariance := data.phase0.upperEndpoint_weightedVariance_lowerBound
    hfactor hcubic3 hcubic4 hroot.2.2
    hunitThreeMin hunitFourMin hunitThree hunitFour
    (c := data.phaseZeroChordCenter)
    (A := data.phaseZeroChordQuotient 3)
    (B := data.phaseZeroChordQuotient 4)
  have hcomp3 := data.phaseZero_signedMultiplier_component_sq
    hord hroot 3
  have hcomp4 := data.phaseZero_signedMultiplier_component_sq
    hord hroot 4
  calc
    (unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)) *
          sixNodeUpperRootGapWeight lam sigma *
          (data.phaseZeroChordQuotient 3 -
            data.phaseZeroChordQuotient 4) ^ 2 ≤
        data.phase0.weight 3 *
            (data.phaseZeroChordCenter - data.phaseZeroChordQuotient 3) ^ 2 +
          data.phase0.weight 4 *
            (data.phaseZeroChordCenter - data.phaseZeroChordQuotient 4) ^ 2 :=
      hvariance
    _ = data.phase0.energy * data.phase1.energy *
          (w 3 *
              (threeStepWeightSignedTwoBlockMultiplier lam w 3 - 1) ^ 2) +
        data.phase0.energy * data.phase1.energy *
          (w 4 *
              (threeStepWeightSignedTwoBlockMultiplier lam w 4 - 1) ^ 2) := by
      rw [← hcomp3, ← hcomp4]
    _ = _ := by ring

/-- The two explicit endpoint row factors transfer the gap-weighted matrix
image estimate to the two rational quotient differences. -/
theorem phaseZero_endpoint_quotientDifferences_gapWeighted_sq_lower_of_rowFactor
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma rowMin : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma)
    (hrowMin : 0 ≤ rowMin)
    (hlower : rowMin ≤ (lam 2 - lam 1) / (sigma - rho))
    (hupper : rowMin ≤ (lam 4 - lam 3) / (sigma - rho)) :
    rowMin ^ 2 *
        sixNodeEndpointGapWeightedDifferenceImageSq lam rho sigma
          (data.normal0.eval rho) (data.normal0.eval sigma) ≤
      sixNodeLowerRootGapWeight lam rho *
          (data.phaseZeroChordQuotient 1 -
            data.phaseZeroChordQuotient 2) ^ 2 +
        sixNodeUpperRootGapWeight lam sigma *
          (data.phaseZeroChordQuotient 3 -
            data.phaseZeroChordQuotient 4) ^ 2 := by
  rw [sixNodeEndpointGapWeightedDifferenceImageSq_eq,
    data.phaseZero_lowerEndpoint_quotientDifference_eq_matrixRow hord hroot,
    data.phaseZero_upperEndpoint_quotientDifference_eq_matrixRow hord hroot]
  let dRho := sixNodeLowerRootGapWeight lam rho
  let dSigma := sixNodeUpperRootGapWeight lam sigma
  let rowLower :=
    sixNodeLowerNodalGapQuotient lam rho * data.normal0.eval rho +
      sixNodeEndpointLowerCoupling lam rho sigma * data.normal0.eval sigma
  let rowUpper :=
    sixNodeEndpointUpperCoupling lam rho sigma * data.normal0.eval rho +
      sixNodeUpperNodalGapQuotient lam sigma * data.normal0.eval sigma
  have hdRho : 0 ≤ dRho :=
    sixNodeLowerRootGapWeight_nonneg
      ⟨hroot.2.1.1.le, hroot.2.1.2.le⟩
  have hdSigma : 0 ≤ dSigma :=
    sixNodeUpperRootGapWeight_nonneg
      ⟨hroot.2.2.1.le, hroot.2.2.2.le⟩
  have hlowerSq : rowMin ^ 2 ≤
      ((lam 2 - lam 1) / (sigma - rho)) ^ 2 :=
    pow_le_pow_left₀ hrowMin hlower 2
  have hupperSq : rowMin ^ 2 ≤
      ((lam 4 - lam 3) / (sigma - rho)) ^ 2 :=
    pow_le_pow_left₀ hrowMin hupper 2
  have hLbase :=
    mul_le_mul_of_nonneg_right hlowerSq (sq_nonneg rowLower)
  have hUbase :=
    mul_le_mul_of_nonneg_right hupperSq (sq_nonneg rowUpper)
  have hL := mul_le_mul_of_nonneg_left hLbase hdRho
  have hU := mul_le_mul_of_nonneg_left hUbase hdSigma
  change rowMin ^ 2 *
      (dRho * rowLower ^ 2 + dSigma * rowUpper ^ 2) ≤
    dRho * (((lam 2 - lam 1) / (sigma - rho)) * rowLower) ^ 2 +
      dSigma * (-((lam 4 - lam 3) / (sigma - rho)) * rowUpper) ^ 2
  calc
    rowMin ^ 2 * (dRho * rowLower ^ 2 + dSigma * rowUpper ^ 2) =
        dRho * (rowMin ^ 2 * rowLower ^ 2) +
          dSigma * (rowMin ^ 2 * rowUpper ^ 2) := by ring
    _ ≤ dRho *
          (((lam 2 - lam 1) / (sigma - rho)) ^ 2 * rowLower ^ 2) +
        dSigma *
          (((lam 4 - lam 3) / (sigma - rho)) ^ 2 * rowUpper ^ 2) :=
      add_le_add hL hU
    _ = _ := by ring

/-- Fully local endpoint-safe coercivity for one canonical three-update
block. THIS statement needs no exact
cross-time orbit identity. -/
theorem phaseZero_weightedRootNormalSq_le_energy_mul_signedChord
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w)
    {rho sigma : ℝ}
    (hroot : IsSixNodeInteriorRootPair lam data.phase0.secondKind rho sigma)
    {unitOneMin unitTwoMin unitThreeMin unitFourMin : ℝ}
    (hunitOneMin : 0 < unitOneMin)
    (hunitTwoMin : 0 < unitTwoMin)
    (hunitThreeMin : 0 < unitThreeMin)
    (hunitFourMin : 0 < unitFourMin)
    (hunitOne : unitOneMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit data.phase0 rho sigma)
    (hunitTwo : unitTwoMin ≤
      sixNodeLowerRightEndpointRecoveryUnit data.phase0 rho sigma)
    (hunitThree : unitThreeMin ≤
      sixNodeUpperLeftEndpointRecoveryUnit data.phase0 rho sigma)
    (hunitFour : unitFourMin ≤
      sixNodeUpperRightEndpointRecoveryUnit data.phase0 rho sigma)
    {rowMin matrixC harmonicMin : ℝ}
    (hrowMin : 0 ≤ rowMin)
    (hrowLower : rowMin ≤ (lam 2 - lam 1) / (sigma - rho))
    (hrowUpper : rowMin ≤ (lam 4 - lam 3) / (sigma - rho))
    (hharmonic : 0 ≤ harmonicMin)
    (hharmonicLower : harmonicMin ≤
      unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin))
    (hharmonicUpper : harmonicMin ≤
      unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin))
    (hmatrix : matrixC * sixNodeWeightedRootNormalSq lam rho sigma
        (data.normal0.eval rho) (data.normal0.eval sigma) ≤
      sixNodeEndpointGapWeightedDifferenceImageSq lam rho sigma
        (data.normal0.eval rho) (data.normal0.eval sigma)) :
    (harmonicMin * rowMin ^ 2 * matrixC) *
        sixNodeWeightedRootNormalSq lam rho sigma
          (data.normal0.eval rho) (data.normal0.eval sigma) ≤
      data.phase0.energy * data.phase1.energy *
        threeStepWeightSignedReturnChordSq lam w := by
  let dRho := sixNodeLowerRootGapWeight lam rho
  let dSigma := sixNodeUpperRootGapWeight lam sigma
  let qLower := data.phaseZeroChordQuotient 1 -
    data.phaseZeroChordQuotient 2
  let qUpper := data.phaseZeroChordQuotient 3 -
    data.phaseZeroChordQuotient 4
  let lowerHarmonic :=
    unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)
  let upperHarmonic :=
    unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)
  let energyProduct := data.phase0.energy * data.phase1.energy
  let term : Fin 6 → ℝ := fun i ↦
    w i * (threeStepWeightSignedTwoBlockMultiplier lam w i - 1) ^ 2
  have hdRho : 0 ≤ dRho := sixNodeLowerRootGapWeight_nonneg
    ⟨hroot.2.1.1.le, hroot.2.1.2.le⟩
  have hdSigma : 0 ≤ dSigma := sixNodeUpperRootGapWeight_nonneg
    ⟨hroot.2.2.1.le, hroot.2.2.2.le⟩
  have hrows :=
    data.phaseZero_endpoint_quotientDifferences_gapWeighted_sq_lower_of_rowFactor
      hord hroot hrowMin hrowLower hrowUpper
  have hnormalToQuotients :
      rowMin ^ 2 * matrixC *
          sixNodeWeightedRootNormalSq lam rho sigma
            (data.normal0.eval rho) (data.normal0.eval sigma) ≤
        dRho * qLower ^ 2 + dSigma * qUpper ^ 2 := by
    calc
      rowMin ^ 2 * matrixC *
            sixNodeWeightedRootNormalSq lam rho sigma
              (data.normal0.eval rho) (data.normal0.eval sigma) =
          rowMin ^ 2 *
            (matrixC * sixNodeWeightedRootNormalSq lam rho sigma
              (data.normal0.eval rho) (data.normal0.eval sigma)) := by ring
      _ ≤ rowMin ^ 2 *
          sixNodeEndpointGapWeightedDifferenceImageSq lam rho sigma
            (data.normal0.eval rho) (data.normal0.eval sigma) :=
        mul_le_mul_of_nonneg_left hmatrix (sq_nonneg rowMin)
      _ ≤ dRho * qLower ^ 2 + dSigma * qUpper ^ 2 := by
        simpa [dRho, dSigma, qLower, qUpper] using hrows
  have hlowerPair := data.phaseZero_lowerEndpoint_pairVariance
    hord hroot hunitOneMin hunitTwoMin hunitOne hunitTwo
  have hupperPair := data.phaseZero_upperEndpoint_pairVariance
    hord hroot hunitThreeMin hunitFourMin hunitThree hunitFour
  have hlowerScaled : harmonicMin * (dRho * qLower ^ 2) ≤
      lowerHarmonic * (dRho * qLower ^ 2) :=
    mul_le_mul_of_nonneg_right hharmonicLower
      (mul_nonneg hdRho (sq_nonneg qLower))
  have hupperScaled : harmonicMin * (dSigma * qUpper ^ 2) ≤
      upperHarmonic * (dSigma * qUpper ^ 2) :=
    mul_le_mul_of_nonneg_right hharmonicUpper
      (mul_nonneg hdSigma (sq_nonneg qUpper))
  have hpairs : harmonicMin *
        (dRho * qLower ^ 2 + dSigma * qUpper ^ 2) ≤
      energyProduct * (term 1 + term 2 + (term 3 + term 4)) := by
    calc
      harmonicMin * (dRho * qLower ^ 2 + dSigma * qUpper ^ 2) =
          harmonicMin * (dRho * qLower ^ 2) +
            harmonicMin * (dSigma * qUpper ^ 2) := by ring
      _ ≤ lowerHarmonic * (dRho * qLower ^ 2) +
          upperHarmonic * (dSigma * qUpper ^ 2) :=
        add_le_add hlowerScaled hupperScaled
      _ ≤ energyProduct * (term 1 + term 2) +
          energyProduct * (term 3 + term 4) := by
        exact add_le_add
          (by
            dsimp [lowerHarmonic, energyProduct, term, dRho, qLower]
            calc
              unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin) *
                    (sixNodeLowerRootGapWeight lam rho *
                      (data.phaseZeroChordQuotient 1 -
                        data.phaseZeroChordQuotient 2) ^ 2) =
                  (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
                    sixNodeLowerRootGapWeight lam rho *
                      (data.phaseZeroChordQuotient 1 -
                        data.phaseZeroChordQuotient 2) ^ 2 := by ring
              _ ≤ _ := hlowerPair)
          (by
            dsimp [upperHarmonic, energyProduct, term, dSigma, qUpper]
            calc
              unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin) *
                    (sixNodeUpperRootGapWeight lam sigma *
                      (data.phaseZeroChordQuotient 3 -
                        data.phaseZeroChordQuotient 4) ^ 2) =
                  (unitThreeMin * unitFourMin /
                      (unitThreeMin + unitFourMin)) *
                    sixNodeUpperRootGapWeight lam sigma *
                      (data.phaseZeroChordQuotient 3 -
                        data.phaseZeroChordQuotient 4) ^ 2 := by ring
              _ ≤ _ := hupperPair)
      _ = energyProduct * (term 1 + term 2 + (term 3 + term 4)) := by
        ring
  have hterm (i : Fin 6) : 0 ≤ term i := by
    exact mul_nonneg
      (by
        have hi := data.weight_positive (0 : Fin 4) i
        simpa [term] using hi.le)
      (sq_nonneg _)
  have hpartial : term 1 + term 2 + (term 3 + term 4) ≤
      threeStepWeightSignedReturnChordSq lam w := by
    simp [threeStepWeightSignedReturnChordSq, term, Fin.sum_univ_succ]
    nlinarith [hterm 0, hterm 5]
  have henergyProduct : 0 ≤ energyProduct :=
    (mul_pos (data.phaseZero_energy_pos hord)
      (data.phaseOne_energy_pos hord)).le
  calc
    (harmonicMin * rowMin ^ 2 * matrixC) *
          sixNodeWeightedRootNormalSq lam rho sigma
            (data.normal0.eval rho) (data.normal0.eval sigma) =
        harmonicMin *
          (rowMin ^ 2 * matrixC *
            sixNodeWeightedRootNormalSq lam rho sigma
              (data.normal0.eval rho) (data.normal0.eval sigma)) := by ring
    _ ≤ harmonicMin * (dRho * qLower ^ 2 + dSigma * qUpper ^ 2) :=
      mul_le_mul_of_nonneg_left hnormalToQuotients hharmonic
    _ ≤ energyProduct * (term 1 + term 2 + (term 3 + term 4)) := hpairs
    _ ≤ energyProduct * threeStepWeightSignedReturnChordSq lam w :=
      mul_le_mul_of_nonneg_left hpartial henergyProduct
    _ = _ := rfl

end SixNodeCanonicalThreeStepData

namespace SixNodePseudoOrbitFactorSequenceData

/-- Uniform endpoint-safe signed-chord coercivity for any pseudo-orbit whose
independent canonical blocks lie in one transition compact.  No identity
between the returned block at time `n` and the input block at time `n+1` is
used. -/
theorem exists_uniform_weightedRootNormal_signedChordCoercive_of_transitionCompact
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hmem : ∀ᶠ n in atTop, w n ∈
      threeStepWeightTransitionCompact lam delta energy) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
        threeStepWeightSignedReturnChordSq lam (w n) := by
  obtain ⟨B, hB, hbound⟩ :=
    SixNodeCanonicalThreeStepData.exists_threeStepWeightPhase_bound_regularCompact
      lam hdelta
  obtain ⟨matrixC, hmatrixC, hmatrix⟩ :=
    exists_sixNodeEndpointGapWeightedDifference_uniform_coercivity hord
  let rowMin := sixNodeEndpointRowFactorLowerBound lam
  have hrowMin : 0 < rowMin :=
    sixNodeEndpointRowFactorLowerBound_pos hord
  let unitOneMin :=
    energy * sixNodeNodalWeight lam 1 * (lam 3 - lam 1) /
      (B * (lam 2 - lam 1))
  let unitTwoMin :=
    energy * (-sixNodeNodalWeight lam 2) * (lam 3 - lam 2) /
      (B * (lam 2 - lam 1))
  let unitThreeMin :=
    energy * sixNodeNodalWeight lam 3 * (lam 3 - lam 2) /
      (B * (lam 4 - lam 3))
  let unitFourMin :=
    energy * (-sixNodeNodalWeight lam 4) * (lam 4 - lam 2) /
      (B * (lam 4 - lam 3))
  have hu1 : 0 < unitOneMin := by
    dsimp [unitOneMin]
    exact div_pos
      (mul_pos
        (mul_pos henergy (sixNodeNodalWeight_one_pos hord))
        (sub_pos.mpr (hord.2.1.trans hord.2.2.1)))
      (mul_pos hB (sub_pos.mpr hord.2.1))
  have hu2 : 0 < unitTwoMin := by
    dsimp [unitTwoMin]
    exact div_pos
      (mul_pos
        (mul_pos henergy (neg_pos.mpr (sixNodeNodalWeight_two_neg hord)))
        (sub_pos.mpr hord.2.2.1))
      (mul_pos hB (sub_pos.mpr hord.2.1))
  have hu3 : 0 < unitThreeMin := by
    dsimp [unitThreeMin]
    exact div_pos
      (mul_pos
        (mul_pos henergy (sixNodeNodalWeight_three_pos hord))
        (sub_pos.mpr hord.2.2.1))
      (mul_pos hB (sub_pos.mpr hord.2.2.2.1))
  have hu4 : 0 < unitFourMin := by
    dsimp [unitFourMin]
    exact div_pos
      (mul_pos
        (mul_pos henergy (neg_pos.mpr (sixNodeNodalWeight_four_neg hord)))
        (sub_pos.mpr (hord.2.2.1.trans hord.2.2.2.1)))
      (mul_pos hB (sub_pos.mpr hord.2.2.2.1))
  let lowerHarmonic :=
    unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)
  let upperHarmonic :=
    unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)
  let harmonicMin := min lowerHarmonic upperHarmonic
  have hlowerHarmonic : 0 < lowerHarmonic := by
    dsimp [lowerHarmonic]
    exact div_pos (mul_pos hu1 hu2) (add_pos hu1 hu2)
  have hupperHarmonic : 0 < upperHarmonic := by
    dsimp [upperHarmonic]
    exact div_pos (mul_pos hu3 hu4) (add_pos hu3 hu4)
  have hharmonicMin : 0 < harmonicMin := by
    dsimp [harmonicMin]
    exact lt_min hlowerHarmonic hupperHarmonic
  let numerator := harmonicMin * rowMin ^ 2 * matrixC
  have hnumerator : 0 < numerator := by
    dsimp [numerator]
    exact mul_pos (mul_pos hharmonicMin (sq_pos_of_pos hrowMin)) hmatrixC
  refine ⟨numerator / B ^ 2,
    div_pos hnumerator (sq_pos_of_pos hB), ?_⟩
  filter_upwards [hmem] with n hn
  let block := data.block n
  have hrho : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hrow := sixNodeEndpointRowFactorLowerBound_le hord hrho hsigma
  have hphaseEnergy : energy ≤ block.phase0.energy := by
    rw [block.phase0_canonical.energy_eq]
    simpa [block] using hn.1.2
  have hphaseEval (i : Fin 6) :
      |block.phase0.cubic.eval (lam i)| ≤ B := by
    have hi := (hbound (w n) hn.1).1 i
    rw [block.phase0_canonical.cubic_eq,
      sixNodeCanonicalCubic_eval]
    simpa [block] using hi
  have hfactor : block.phase0.secondKind =
      (X - C (rho n)) * (X - C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      block.phase0.secondKind_monic (data.root0 n).1
  have hK (i : Fin 6) : block.phase0.secondKind.eval (lam i) ≠ 0 :=
    block.phaseZero_secondKind_eval_node_ne_zero hord (data.root0 n) i
  have hcubic1 := block.phaseZero_cubic_eval_node_ne_zero 1
    (sixNodeNodalWeight_one_pos hord).ne' (hK 1)
  have hcubic2 := block.phaseZero_cubic_eval_node_ne_zero 2
    (sixNodeNodalWeight_two_neg hord).ne (hK 2)
  have hcubic3 := block.phaseZero_cubic_eval_node_ne_zero 3
    (sixNodeNodalWeight_three_pos hord).ne' (hK 3)
  have hcubic4 := block.phaseZero_cubic_eval_node_ne_zero 4
    (sixNodeNodalWeight_four_neg hord).ne (hK 4)
  have hweight (i : Fin 6) : 0 < block.phase0.weight i := by
    rw [congrFun block.phase0_canonical.weight_eq i]
    simpa [block] using block.weight_positive (0 : Fin 4) i
  have hunit1pos : 0 <
      sixNodeLowerLeftEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeLowerLeftEndpointRecoveryUnit_pos block.phase0 hfactor hcubic1
      (hweight 1) (data.root0 n).2.1
  have hunit2pos : 0 <
      sixNodeLowerRightEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeLowerRightEndpointRecoveryUnit_pos block.phase0 hfactor hcubic2
      (hweight 2) (data.root0 n).2.1
  have hunit3pos : 0 <
      sixNodeUpperLeftEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeUpperLeftEndpointRecoveryUnit_pos block.phase0 hfactor hcubic3
      (hweight 3) (data.root0 n).2.2
  have hunit4pos : 0 <
      sixNodeUpperRightEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeUpperRightEndpointRecoveryUnit_pos block.phase0 hfactor hcubic4
      (hweight 4) (data.root0 n).2.2
  have hunit1 : unitOneMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeLowerLeftEndpointRecoveryUnit_lowerBound hord block.phase0
      (data.root0 n).2.1 (data.root0 n).2.2 henergy hphaseEnergy hB
      (hphaseEval 1) hunit1pos
  have hunit2 : unitTwoMin ≤
      sixNodeLowerRightEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeLowerRightEndpointRecoveryUnit_lowerBound hord block.phase0
      (data.root0 n).2.1 (data.root0 n).2.2 henergy hphaseEnergy hB
      (hphaseEval 2) hunit2pos
  have hunit3 : unitThreeMin ≤
      sixNodeUpperLeftEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeUpperLeftEndpointRecoveryUnit_lowerBound hord block.phase0
      (data.root0 n).2.1 (data.root0 n).2.2 henergy hphaseEnergy hB
      (hphaseEval 3) hunit3pos
  have hunit4 : unitFourMin ≤
      sixNodeUpperRightEndpointRecoveryUnit block.phase0 (rho n) (sigma n) :=
    sixNodeUpperRightEndpointRecoveryUnit_lowerBound hord block.phase0
      (data.root0 n).2.1 (data.root0 n).2.2 henergy hphaseEnergy hB
      (hphaseEval 4) hunit4pos
  have hpoint := block.phaseZero_weightedRootNormalSq_le_energy_mul_signedChord
    hord (data.root0 n) hu1 hu2 hu3 hu4
    hunit1 hunit2 hunit3 hunit4 hrowMin.le hrow.1 hrow.2
    hharmonicMin.le (min_le_left lowerHarmonic upperHarmonic)
    (min_le_right lowerHarmonic upperHarmonic)
    (hmatrix hrho hsigma (block.normal0.eval (rho n))
      (block.normal0.eval (sigma n)))
  have hphase0Upper : block.phase0.energy ≤ B := by
    rw [block.phase0_canonical.energy_eq]
    exact (hbound (w n) hn.1).2
  have hphase1Upper : block.phase1.energy ≤ B := by
    rw [block.phase1_canonical.energy_eq]
    simpa only [sixNodeCanonicalWeightOrbit_succ,
      sixNodeCanonicalWeightOrbit_zero] using
        (hbound (threeStepWeightMap lam (w n)) hn.2).2
  have hphase1Nonneg : 0 ≤ block.phase1.energy :=
    (block.phaseOne_energy_pos hord).le
  have henergyProduct : block.phase0.energy * block.phase1.energy ≤ B ^ 2 := by
    calc
      block.phase0.energy * block.phase1.energy ≤ B * B :=
        mul_le_mul hphase0Upper hphase1Upper hphase1Nonneg hB.le
      _ = B ^ 2 := by ring
  have hchord : 0 ≤ threeStepWeightSignedReturnChordSq lam (w n) := by
    unfold threeStepWeightSignedReturnChordSq
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg
        (by
          have hi := block.weight_positive (0 : Fin 4) i
          simpa [block] using hi.le)
        (sq_nonneg _)
  have hbounded : numerator *
        sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
      B ^ 2 * threeStepWeightSignedReturnChordSq lam (w n) := by
    calc
      numerator * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
            (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          block.phase0.energy * block.phase1.energy *
            threeStepWeightSignedReturnChordSq lam (w n) := by
        simpa [numerator, harmonicMin, rowMin, block,
          lowerIncomingNormal, upperIncomingNormal] using hpoint
      _ ≤ B ^ 2 * threeStepWeightSignedReturnChordSq lam (w n) :=
        mul_le_mul_of_nonneg_right henergyProduct hchord
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hB)]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hbounded

end SixNodePseudoOrbitFactorSequenceData

/-- Along an exact ambient orbit, retracting to any face whose exterior even
mass tends to zero changes the endpoint-safe signed chord by at most a fixed
multiple of that exterior mass. -/
theorem threeStepOrbit_even_face_eventually_signedChord_transport
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {S : Finset ι}
    (hout : Tendsto
      (fun n ↦ weightOutsideMass S (spectralWeight (y (2 * n))))
      atTop (nhds 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      threeStepWeightSignedReturnChordSq lam
          (faceRetraction S (spectralWeight (y (2 * n)))) ≤
        4 * threeStepSameParityChordSq y (2 * n) +
          C * weightOutsideMass S (spectralWeight (y (2 * n))) := by
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hregular⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hstrong : ∀ᶠ n in atTop,
      spectralWeight (y (2 * n)) ∈
        threeStepWeightTransitionCompact lam (2 * delta) (2 * energy) := by
    have hdeltaEq : 2 * delta = delta₀ := by
      dsimp [delta]
      ring
    have henergyEq : 2 * energy = energy₀ := by
      dsimp [energy]
      ring
    rw [hdeltaEq, henergyEq]
    exact hregular
  have hprob (n : ℕ) : spectralWeight (y (2 * n)) ∈ stdSimplex ℝ ι :=
    ⟨fun i ↦ sq_nonneg _, by
      simpa [spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  obtain ⟨N₀, _Lreturn, _hLreturn, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong hout
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightSignedTwoBlockMultiplier_transitionCompact
      lam hdelta henergy
  refine ⟨8 * L ^ 2, mul_nonneg (by norm_num) (sq_nonneg L), ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hindex : N₀ + (n - N₀) = n := Nat.add_sub_of_le hn
  have ht := htail (n - N₀)
  rw [hindex] at ht
  let W := spectralWeight (y (2 * n))
  let R := faceRetraction S W
  have hface := threeStepWeightSignedReturnChordSq_faceRetraction_le
    (lam := lam) (w := W) (S := S) ht.2.1.1.1.1 ht.1 hL
      (hLip _ ht.2.2.1 _ ht.2.1)
  have hambient := threeStepWeightSignedReturnChordSq_spectralWeight
    hblock (2 * n)
  simpa [W, R, hambient] using hface

/-- Ordered completion coordinates inherit the preceding ambient
signed-chord transport estimate exactly. -/
theorem ThreeStepCompletionData.exists_eventually_ordered_retraction_signedChord_le_actualChord_add_outsideMass
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      threeStepWeightSignedReturnChordSq
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n)) ≤
        4 * threeStepSameParityChordSq y (2 * (N + n)) +
          C * weightOutsideMass data.completion
            (spectralWeight (y (2 * (N + n)))) := by
  obtain ⟨C, hC, htransport⟩ :=
    threeStepOrbit_even_face_eventually_signedChord_transport hblock
      data.even_outside_summable.tendsto_atTop_zero
  refine ⟨C, hC, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp htransport
  filter_upwards [eventually_ge_atTop M] with n hn
  have hMN : M ≤ N + n := by omega
  have ht := hM (N + n) hMN
  rw [threeStepWeightSignedReturnChordSq_orderedCompletionExtension,
    orderedCompletionExtension_orderedCompletionRetraction]
  exact ht

/-- The sharp completion adapter: incoming root normals of independent
canonical blocks are eventually controlled by the actual ambient signed
chord plus a fixed multiple of exterior completion mass. -/
theorem ThreeStepCompletionData.exists_shifted_sixNode_actualChord_add_outsideMass_rootNormalCoercive
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq
          (orderedCompletionSpectrum hlam completion hcard)
          (rho n) (sigma n)
          (factorData.lowerIncomingNormal n)
          (factorData.upperIncomingNormal n) ≤
        threeStepSameParityChordSq y (2 * (N + n)) +
          C * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide), hmono (by decide)⟩
  obtain ⟨delta, energy, hdelta, henergy, hmem0⟩ :=
    completion.ordered_retraction_eventually_transitionCompact
      hlam hblock hcard
  have hmem : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hmem0
    filter_upwards [eventually_ge_atTop M] with n hn
    have hMN : M ≤ N + n := by omega
    simpa [w, mu] using hM (N + n) hMN
  obtain ⟨c₀, hc₀, hlocal⟩ :=
    factorData.exists_uniform_weightedRootNormal_signedChordCoercive_of_transitionCompact
      hord hdelta henergy (by simpa [w, mu] using hmem)
  obtain ⟨C₀, hC₀, htransport⟩ :=
    completion.exists_eventually_ordered_retraction_signedChord_le_actualChord_add_outsideMass
      hlam hblock hcard N
  refine ⟨c₀ / 4, C₀ / 4, div_pos hc₀ (by norm_num),
    div_nonneg hC₀ (by norm_num), ?_⟩
  filter_upwards [hlocal, htransport] with n hn htrans
  have hcombined := hn.trans htrans
  have hscaled := mul_le_mul_of_nonneg_left hcombined
    (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  simpa [div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm] using
    hscaled

/-- Therefore the two endpoint-safe weighted incoming-normal series required
by the perturbed two-root convergence theorem are unconditional for every
shifted six-node completion pseudo-orbit factor package. -/
theorem ThreeStepCompletionData.shifted_sixNode_weightedIncomingNormals_summable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    Summable (fun n ↦
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2) ∧
      Summable (fun n ↦
        sixNodeUpperRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
          factorData.upperIncomingNormal n ^ 2) := by
  obtain ⟨c, C, hc, _hC, hcoercive⟩ :=
    completion.exists_shifted_sixNode_actualChord_add_outsideMass_rootNormalCoercive
      hlam hblock hcard factorData
  exact completion.shifted_sixNode_weightedIncomingNormals_summable_of_actualChord_add_outsideMass
    hlam hblock hcard factorData hc hcoercive

end

end ProofProject
