module

public import ProofProject.FiveNodeCompletionIndividualCocycleLinearized

@[expose] public section


/-!
# Automatic moving-gap corrections for the individual five-node cocycle

All cluster pivots in a selected gap force the moving pivot into
every slightly enlarged gap on the tail. Its square-summable shear then
pays the complete nonlinear error of either the distinct logarithmic
correction or the confluent reciprocal correction. Thus the constructors
below leave only the collision-safe *linearized* multiplier inequality.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fiveNodeCompletionMovingPivot_eventually_lt_of_cluster_le
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {r r' : ℝ}
    (hcluster : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ≤ r)
    (hrr' : r < r') :
    ∀ᶠ n in atTop,
      fiveNodeCompletionMovingPivot hlam data hcard n < r' := by
  let W : ℕ → Fin 5 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let theta : ℕ → ℝ :=
    fiveNodeCompletionMovingPivot hlam data hcard
  let pivot : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCompletionRecoveryPivot hlam data hcard
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, r' ≤ theta n := by
    simpa only [not_lt] using not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiLower⟩ := extraction_of_frequently_atTop hfreq
  have hsimplex (n : ℕ) : W (phi n) ∈ stdSimplex ℝ (Fin 5) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) (phi n)
  obtain ⟨w, _hwSimplex, psi, hpsi, hwSub⟩ :=
    (isCompact_stdSimplex ℝ (Fin 5)).tendsto_subseq hsimplex
  have hchi : StrictMono (phi ∘ psi) := hphi.comp hpsi
  have hwCluster : MapClusterPt w atTop W := by
    exact MapClusterPt.of_comp hchi.tendsto_atTop hwSub.mapClusterPt
  have hpivotSub : Tendsto (fun n ↦ pivot (W (phi (psi n)))) atTop
      (nhds (pivot w)) := by
    simpa only [Function.comp_apply] using
      tendsto_fiveNodeCompletionRecoveryPivot hlam data hcard hwSub
  have htrack : Tendsto (fun n ↦ theta n - pivot (W n)) atTop
      (nhds 0) := by
    simpa only [theta, pivot, W] using
      data.fiveNodeCompletionMovingPivot_tracks
        hlam hblock hnonzero hcard
  have htrackSub : Tendsto
      (fun n ↦ theta (phi (psi n)) - pivot (W (phi (psi n))))
      atTop (nhds 0) := htrack.comp hchi.tendsto_atTop
  have hthetaSub : Tendsto (fun n ↦ theta (phi (psi n))) atTop
      (nhds (pivot w)) := by
    have hadd := htrackSub.add hpivotSub
    simpa only [sub_add_cancel, zero_add] using hadd
  have hr'le : r' ≤ pivot w := by
    apply ge_of_tendsto hthetaSub
    exact Filter.Eventually.of_forall fun n ↦ hphiLower (psi n)
  exact (not_le_of_gt hrr') ((hcluster hwCluster).trans' hr'le)

theorem fiveNodeCompletionMovingPivot_eventually_gt_of_cluster_ge
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {ell ell' : ℝ}
    (hcluster : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        ell ≤ fiveNodeCompletionRecoveryPivot hlam data hcard w)
    (hell' : ell' < ell) :
    ∀ᶠ n in atTop,
      ell' < fiveNodeCompletionMovingPivot hlam data hcard n := by
  let W : ℕ → Fin 5 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let theta : ℕ → ℝ :=
    fiveNodeCompletionMovingPivot hlam data hcard
  let pivot : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCompletionRecoveryPivot hlam data hcard
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, theta n ≤ ell' := by
    simpa only [not_lt] using not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiUpper⟩ := extraction_of_frequently_atTop hfreq
  have hsimplex (n : ℕ) : W (phi n) ∈ stdSimplex ℝ (Fin 5) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) (phi n)
  obtain ⟨w, _hwSimplex, psi, hpsi, hwSub⟩ :=
    (isCompact_stdSimplex ℝ (Fin 5)).tendsto_subseq hsimplex
  have hchi : StrictMono (phi ∘ psi) := hphi.comp hpsi
  have hwCluster : MapClusterPt w atTop W := by
    exact MapClusterPt.of_comp hchi.tendsto_atTop hwSub.mapClusterPt
  have hpivotSub : Tendsto (fun n ↦ pivot (W (phi (psi n)))) atTop
      (nhds (pivot w)) := by
    simpa only [Function.comp_apply] using
      tendsto_fiveNodeCompletionRecoveryPivot hlam data hcard hwSub
  have htrack : Tendsto (fun n ↦ theta n - pivot (W n)) atTop
      (nhds 0) := by
    simpa only [theta, pivot, W] using
      data.fiveNodeCompletionMovingPivot_tracks
        hlam hblock hnonzero hcard
  have htrackSub : Tendsto
      (fun n ↦ theta (phi (psi n)) - pivot (W (phi (psi n))))
      atTop (nhds 0) := htrack.comp hchi.tendsto_atTop
  have hthetaSub : Tendsto (fun n ↦ theta (phi (psi n))) atTop
      (nhds (pivot w)) := by
    have hadd := htrackSub.add hpivotSub
    simpa only [sub_add_cancel, zero_add] using hadd
  have hpivotLe : pivot w ≤ ell' := by
    apply le_of_tendsto hthetaSub
    exact Filter.Eventually.of_forall fun n ↦ hphiUpper (psi n)
  exact (not_le_of_gt hell') ((hcluster hwCluster).trans hpivotLe)

theorem fiveNodeCompletionMovingPivot_abs_step_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Tendsto (fun n ↦
      |fiveNodeCompletionMovingPivot hlam data hcard (n + 1) -
        fiveNodeCompletionMovingPivot hlam data hcard n|)
      atTop (nhds 0) := by
  have hsquare : Tendsto (fun n ↦
      (fiveNodeCompletionMovingPivot hlam data hcard (n + 1) -
        fiveNodeCompletionMovingPivot hlam data hcard n) ^ 2)
      atTop (nhds 0) :=
    (data.fiveNodeCompletionMovingPivot_step_sq_summable
      hlam hblock hcard).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsquare
  convert hsqrt using 1 <;>
    simp [Function.comp_def, Real.sqrt_sq_eq_abs]

/-- The face-normalization logarithm is a summable error. Consequently a
nonnegative first-order estimate is needed only for the signed
multiplier sum, not for the normalized retained-weight increment. -/
def fiveNodeCompletionIndividualSummableCocycleWitness_of_rawMultiplier_linearized
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired : ℝ)
    (beta : Fin 5 → ℝ) (correction : ℝ → ℝ)
    (hcorrectionContinuous :
      ∀ t ∈ Icc ell r, ContinuousAt correction t)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    (linear : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hraw : ∀ᶠ n in atTop,
      0 ≤
        2 * Real.log
          |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
            (lam external)| +
        2 * ∑ i : Fin 5, beta i *
          Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard i))| + linear n)
    (hcorrection :
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      ∀ᶠ n in atTop,
        |(correction (theta (n + 1)) - correction (theta n)) - linear n| ≤
          K * (theta (n + 1) - theta n) ^ 2) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass data.completion (spectralWeight (y (2 * n)))
  let coefficient : ℝ := ∑ i : Fin 5, beta i
  let faceError : ℕ → ℝ := fun n ↦
    2 * |coefficient| * (outside n + outside (n + 1))
  have hout : Summable outside := by
    simpa only [outside] using data.even_outside_summable
  have houtSucc : Summable (fun n ↦ outside (n + 1)) :=
    (summable_nat_add_iff 1).2 hout
  have hfaceError : Summable faceError := by
    simpa only [faceError] using
      (hout.add houtSucc).mul_left (2 * |coefficient|)
  have houtZero : Tendsto outside atTop (nhds 0) := hout.tendsto_atTop_zero
  have houtHalf : ∀ᶠ n in atTop, outside n ≤ 1 / 2 :=
    (houtZero.eventually (eventually_lt_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))).mono fun _ hn ↦ hn.le
  have houtHalfSucc : ∀ᶠ n in atTop, outside (n + 1) ≤ 1 / 2 :=
    (tendsto_add_atTop_nat 1).eventually houtHalf
  have hlinearized : ∀ᶠ n in atTop,
      -faceError n ≤
        (fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta (n + 1) -
          fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta n) + linear n := by
    filter_upwards [hraw, houtHalf, houtHalfSucc] with n hrawN hn hn1
    let Wn : ι → ℝ := spectralWeight (y (2 * n))
    let Wn1 : ι → ℝ := spectralWeight (y (2 * (n + 1)))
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
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))
    have hsum1 : ∑ i, Wn1 i = 1 := by
      simpa [Wn1, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * (n + 1)))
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
    rw [hmass, hmassPlus, abs_of_nonneg houtNonneg,
      abs_of_nonneg houtNonneg1] at hface
    have hinc := fiveNodeCompletion_normalizedWeightCocycle_increment
      hlam hblock hnonzero data hcard external beta n
    have hlower := neg_abs_le
      (coefficient * (Real.log mass - Real.log massPlus))
    have hfaceLower : -faceError n ≤
        coefficient * (Real.log mass - Real.log massPlus) := by
      dsimp only [faceError]
      linarith
    unfold fiveNodeCompletionNormalizedWeightLogCocycle
    rw [hinc]
    dsimp only [mass, massPlus, Wn, Wn1] at hfaceLower
    dsimp only [coefficient] at hfaceLower
    linarith
  exact
    fiveNodeCompletionIndividualSummableCocycleWitness_of_movingPivot_linearized_summableError
      hlam hblock hnonzero data hcard external ell r desired beta correction
        hcorrectionContinuous hbetaPos linear faceError hfaceError hK
        hlinearized hcorrection

/-- Distinct omitted root to the right: the logarithmic moving-gap
correction and its full summable nonlinear error are automatic. -/
def fiveNodeCompletionIndividualSummableCocycleWitness_distinct_right
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired alpha betaAlpha : ℝ)
    (beta : Fin 5 → ℝ)
    (hpivotIcc : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r)
    (hralpha : r < alpha)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    (hlinearized :
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      ∀ᶠ n in atTop,
        0 ≤
          2 * Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam external)| +
          2 * ∑ i : Fin 5, beta i *
            Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
                (lam (orderedSpectralIndexEquiv
                  lam hlam data.completion hcard i))| -
          betaAlpha * (theta (n + 1) - theta n) /
            (alpha - theta n)) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let correction : ℝ → ℝ := fun t ↦ betaAlpha * Real.log |alpha - t|
  let r' : ℝ := (r + alpha) / 2
  let K : ℝ := 2 * |betaAlpha| / (alpha - r') ^ 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'alpha : r' < alpha := by dsimp [r']; linarith
  have hthetaUpper : ∀ᶠ n in atTop, theta n < r' := by
    apply fiveNodeCompletionMovingPivot_eventually_lt_of_cluster_le
      hlam hblock hnonzero data hcard (r := r)
    · intro w hw
      exact (hpivotIcc hw).2
    · exact hrr'
  have hthetaUpperSucc : ∀ᶠ n in atTop, theta (n + 1) < r' :=
    (tendsto_add_atTop_nat 1).eventually hthetaUpper
  have hstepZero : Tendsto (fun n ↦ |theta (n + 1) - theta n|)
      atTop (nhds 0) := by
    simpa only [theta] using
      fiveNodeCompletionMovingPivot_abs_step_tendsto_zero
        hlam hblock data hcard
  have hstepSmall : ∀ᶠ n in atTop,
      |theta (n + 1) - theta n| ≤ (alpha - r') / 2 := by
    have hpos : 0 < (alpha - r') / 2 := by linarith
    exact (hstepZero.eventually (eventually_lt_nhds hpos)).mono
      fun _ hn ↦ hn.le
  have hcontinuous : ∀ t ∈ Icc ell r, ContinuousAt correction t := by
    intro t ht
    have hne : alpha - t ≠ 0 := by linarith [ht.2]
    dsimp only [correction]
    have hsub : ContinuousAt (fun s : ℝ ↦ alpha - s) t :=
      continuousAt_const.sub continuousAt_id
    exact continuousAt_const.mul
      (hsub.abs.log (abs_ne_zero.mpr hne))
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hcorrection : ∀ᶠ n in atTop,
      |(correction (theta (n + 1)) - correction (theta n)) -
          (-betaAlpha * (theta (n + 1) - theta n) /
            (alpha - theta n))| ≤
        K * (theta (n + 1) - theta n) ^ 2 := by
    filter_upwards [hthetaUpper, hthetaUpperSucc, hstepSmall] with n hn hn1 hs
    have hrem := fiveNode_distinctGapLog_remainder_right
      (ell := min (theta n) (theta (n + 1))) (r := r')
      (alpha := alpha) (beta := betaAlpha)
      (theta := theta n) (thetaPlus := theta (n + 1))
      ⟨min_le_left _ _, hn.le⟩ ⟨min_le_right _ _, hn1.le⟩
      hr'alpha hs
    dsimp only [correction, K]
    convert hrem using 1
    · ring
    · field_simp [sub_ne_zero.mpr hr'alpha.ne]
      <;> ring
  dsimp only at hlinearized
  have hlinearized' : ∀ᶠ n in atTop,
      0 ≤
        2 * Real.log
          |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
            (lam external)| +
        2 * ∑ i : Fin 5, beta i *
          Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard i))| +
        (-betaAlpha * (theta (n + 1) - theta n) /
          (alpha - theta n)) := by
    filter_upwards [hlinearized] with n hn
    convert hn using 1 <;> ring
  exact fiveNodeCompletionIndividualSummableCocycleWitness_of_rawMultiplier_linearized
    hlam hblock hnonzero data hcard external ell r desired beta correction
      hcontinuous hbetaPos
      (fun n ↦ -betaAlpha * (theta (n + 1) - theta n) /
        (alpha - theta n))
      hK (by simpa only [theta] using hlinearized')
      (by simpa only [theta] using hcorrection)

/-- Distinct omitted root to the left: the logarithmic moving-gap
correction and its full summable nonlinear error are automatic. -/
def fiveNodeCompletionIndividualSummableCocycleWitness_distinct_left
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired alpha betaAlpha : ℝ)
    (beta : Fin 5 → ℝ)
    (hpivotIcc : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r)
    (halphaell : alpha < ell)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    (hlinearized :
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      ∀ᶠ n in atTop,
        0 ≤
          2 * Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam external)| +
          2 * ∑ i : Fin 5, beta i *
            Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
                (lam (orderedSpectralIndexEquiv
                  lam hlam data.completion hcard i))| +
          betaAlpha * (theta (n + 1) - theta n) /
            (theta n - alpha)) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let correction : ℝ → ℝ := fun t ↦ betaAlpha * Real.log |alpha - t|
  let ell' : ℝ := (alpha + ell) / 2
  let K : ℝ := 2 * |betaAlpha| / (ell' - alpha) ^ 2
  have halphaell' : alpha < ell' := by dsimp [ell']; linarith
  have hell'ell : ell' < ell := by dsimp [ell']; linarith
  have hthetaLower : ∀ᶠ n in atTop, ell' < theta n := by
    apply fiveNodeCompletionMovingPivot_eventually_gt_of_cluster_ge
      hlam hblock hnonzero data hcard (ell := ell)
    · intro w hw
      exact (hpivotIcc hw).1
    · exact hell'ell
  have hthetaLowerSucc : ∀ᶠ n in atTop, ell' < theta (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually hthetaLower
  have hstepZero : Tendsto (fun n ↦ |theta (n + 1) - theta n|)
      atTop (nhds 0) := by
    simpa only [theta] using
      fiveNodeCompletionMovingPivot_abs_step_tendsto_zero
        hlam hblock data hcard
  have hstepSmall : ∀ᶠ n in atTop,
      |theta (n + 1) - theta n| ≤ (ell' - alpha) / 2 := by
    have hpos : 0 < (ell' - alpha) / 2 := by linarith
    exact (hstepZero.eventually (eventually_lt_nhds hpos)).mono
      fun _ hn ↦ hn.le
  have hcontinuous : ∀ t ∈ Icc ell r, ContinuousAt correction t := by
    intro t ht
    have hne : alpha - t ≠ 0 := by linarith [ht.1]
    dsimp only [correction]
    have hsub : ContinuousAt (fun s : ℝ ↦ alpha - s) t :=
      continuousAt_const.sub continuousAt_id
    exact continuousAt_const.mul
      (hsub.abs.log (abs_ne_zero.mpr hne))
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hcorrection : ∀ᶠ n in atTop,
      |(correction (theta (n + 1)) - correction (theta n)) -
          (betaAlpha * (theta (n + 1) - theta n) /
            (theta n - alpha))| ≤
        K * (theta (n + 1) - theta n) ^ 2 := by
    filter_upwards [hthetaLower, hthetaLowerSucc, hstepSmall] with n hn hn1 hs
    have hrem := fiveNode_distinctGapLog_remainder_left
      (ell := ell') (r := max (theta n) (theta (n + 1)))
      (alpha := alpha) (beta := betaAlpha)
      (theta := theta n) (thetaPlus := theta (n + 1))
      ⟨hn.le, le_max_left _ _⟩ ⟨hn1.le, le_max_right _ _⟩
      halphaell' hs
    dsimp only [correction, K]
    convert hrem using 1
    · ring
    · field_simp [sub_ne_zero.mpr halphaell'.ne]
      <;> ring
  dsimp only at hlinearized
  exact fiveNodeCompletionIndividualSummableCocycleWitness_of_rawMultiplier_linearized
    hlam hblock hnonzero data hcard external ell r desired beta correction
      hcontinuous hbetaPos
      (fun n ↦ betaAlpha * (theta (n + 1) - theta n) /
        (theta n - alpha))
      hK (by simpa only [theta] using hlinearized)
      (by simpa only [theta] using hcorrection)

/-- Confluent node to the right: the reciprocal moving-gap correction and
its full summable nonlinear error are automatic. -/
def fiveNodeCompletionIndividualSummableCocycleWitness_confluent_right
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired c kappa : ℝ)
    (beta : Fin 5 → ℝ)
    (hpivotIcc : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r)
    (hrc : r < c)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    (hlinearized :
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      ∀ᶠ n in atTop,
        0 ≤
          2 * Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam external)| +
          2 * ∑ i : Fin 5, beta i *
            Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
                (lam (orderedSpectralIndexEquiv
                  lam hlam data.completion hcard i))| +
          kappa * (theta (n + 1) - theta n) / (c - theta n) ^ 2) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let correction : ℝ → ℝ := fun t ↦ kappa / (c - t)
  let r' : ℝ := (r + c) / 2
  let K : ℝ := |kappa| / (c - r') ^ 3
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'c : r' < c := by dsimp [r']; linarith
  have hthetaUpper : ∀ᶠ n in atTop, theta n < r' := by
    apply fiveNodeCompletionMovingPivot_eventually_lt_of_cluster_le
      hlam hblock hnonzero data hcard (r := r)
    · intro w hw
      exact (hpivotIcc hw).2
    · exact hrr'
  have hthetaUpperSucc : ∀ᶠ n in atTop, theta (n + 1) < r' :=
    (tendsto_add_atTop_nat 1).eventually hthetaUpper
  have hcontinuous : ∀ t ∈ Icc ell r, ContinuousAt correction t := by
    intro t ht
    have hne : c - t ≠ 0 := by linarith [ht.2]
    dsimp only [correction]
    fun_prop
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hcorrection : ∀ᶠ n in atTop,
      |(correction (theta (n + 1)) - correction (theta n)) -
          (kappa * (theta (n + 1) - theta n) /
            (c - theta n) ^ 2)| ≤
        K * (theta (n + 1) - theta n) ^ 2 := by
    filter_upwards [hthetaUpper, hthetaUpperSucc] with n hn hn1
    have hrem := fiveNode_confluentGap_remainder_right
      (ell := min (theta n) (theta (n + 1))) (r := r')
      (c := c) (kappa := kappa)
      (theta := theta n) (thetaPlus := theta (n + 1))
      ⟨min_le_left _ _, hn.le⟩ ⟨min_le_right _ _, hn1.le⟩ hr'c
    dsimp only [correction, K]
    convert hrem using 1 <;> ring
  dsimp only at hlinearized
  exact fiveNodeCompletionIndividualSummableCocycleWitness_of_rawMultiplier_linearized
    hlam hblock hnonzero data hcard external ell r desired beta correction
      hcontinuous hbetaPos
      (fun n ↦ kappa * (theta (n + 1) - theta n) /
        (c - theta n) ^ 2)
      hK (by simpa only [theta] using hlinearized)
      (by simpa only [theta] using hcorrection)

/-- Confluent node to the left: the reciprocal moving-gap correction and
its full summable nonlinear error are automatic. -/
def fiveNodeCompletionIndividualSummableCocycleWitness_confluent_left
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired c kappa : ℝ)
    (beta : Fin 5 → ℝ)
    (hpivotIcc : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r)
    (hcell : c < ell)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    (hlinearized :
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      ∀ᶠ n in atTop,
        0 ≤
          2 * Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
              (lam external)| +
          2 * ∑ i : Fin 5, beta i *
            Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
                (lam (orderedSpectralIndexEquiv
                  lam hlam data.completion hcard i))| +
          kappa * (theta (n + 1) - theta n) / (c - theta n) ^ 2) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let correction : ℝ → ℝ := fun t ↦ kappa / (c - t)
  let ell' : ℝ := (c + ell) / 2
  let K : ℝ := |kappa| / (ell' - c) ^ 3
  have hcell' : c < ell' := by dsimp [ell']; linarith
  have hell'ell : ell' < ell := by dsimp [ell']; linarith
  have hthetaLower : ∀ᶠ n in atTop, ell' < theta n := by
    apply fiveNodeCompletionMovingPivot_eventually_gt_of_cluster_ge
      hlam hblock hnonzero data hcard (ell := ell)
    · intro w hw
      exact (hpivotIcc hw).1
    · exact hell'ell
  have hthetaLowerSucc : ∀ᶠ n in atTop, ell' < theta (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually hthetaLower
  have hcontinuous : ∀ t ∈ Icc ell r, ContinuousAt correction t := by
    intro t ht
    have hne : c - t ≠ 0 := by linarith [ht.1]
    dsimp only [correction]
    fun_prop
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hcorrection : ∀ᶠ n in atTop,
      |(correction (theta (n + 1)) - correction (theta n)) -
          (kappa * (theta (n + 1) - theta n) /
            (c - theta n) ^ 2)| ≤
        K * (theta (n + 1) - theta n) ^ 2 := by
    filter_upwards [hthetaLower, hthetaLowerSucc] with n hn hn1
    have hrem := fiveNode_confluentGap_remainder_left
      (ell := ell') (r := max (theta n) (theta (n + 1)))
      (c := c) (kappa := kappa)
      (theta := theta n) (thetaPlus := theta (n + 1))
      ⟨hn.le, le_max_left _ _⟩ ⟨hn1.le, le_max_right _ _⟩ hcell'
    dsimp only [correction, K]
    convert hrem using 1 <;> ring
  dsimp only at hlinearized
  exact fiveNodeCompletionIndividualSummableCocycleWitness_of_rawMultiplier_linearized
    hlam hblock hnonzero data hcard external ell r desired beta correction
      hcontinuous hbetaPos
      (fun n ↦ kappa * (theta (n + 1) - theta n) /
        (c - theta n) ^ 2)
      hK (by simpa only [theta] using hlinearized)
      (by simpa only [theta] using hcorrection)

end

end ProofProject
