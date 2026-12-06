module

public import ProofProject.FiveNodeCompletionOmegaBridge
public import ProofProject.Perturbation
public import ProofProject.AsymptoticallyRegularClusterInterval
public import ProofProject.ThreeStepLimitChord

@[expose] public section


/-!
# Endpoint elimination and finite variation of the five-node completion pivot

The ambient orbit differs from the exact five-face return by a summable
error. Asymptotic regularity of the affine recovery pivot reduces the full
closed-simplex omega problem to an interior-only rigidity statement: two
different pivot cluster values would force a strictly positive five-weight
omega point between them.

The recovery pivot used for completion cluster points is affine in one
ordered weight. We therefore extend it to ambient face weights and show
that the summable face-pseudoorbit defect produces a summable scalar pivot
error. Once the exact face drift is eventually oriented, the pivot
converges and hence its omega set is a singleton.

The interior neutral dynamics enter through separate hypotheses.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant multiplying the zeroth ordered completion weight in the
endpoint-safe affine recovery pivot. -/
def fiveNodeCompletionPivotSlope
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : ℝ :=
  let mu := orderedCompletionSpectrum hlam data hcard
  threeStepLimitEval data.cEven (mu 0) /
    (data.energy * fiveNodeNodalWeight mu 0)

/-- The completion recovery pivot, evaluated on an ambient weight.  Only the
coordinate corresponding to the first ordered completion node is used. -/
def fiveNodeCompletionAmbientRecoveryPivot
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (v : ι → ℝ) : ℝ :=
  let e := orderedSpectralIndexEquiv lam hlam data.completion hcard
  let mu := orderedCompletionSpectrum hlam data hcard
  mu 0 - v (e 0) * fiveNodeCompletionPivotSlope hlam data hcard

@[simp]
theorem fiveNodeCompletionAmbientRecoveryPivot_orderedExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (w : Fin 5 → ℝ) :
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
        (orderedCompletionExtension hlam data hcard w) =
      fiveNodeCompletionRecoveryPivot hlam data hcard w := by
  simp only [fiveNodeCompletionAmbientRecoveryPivot,
    fiveNodeCompletionRecoveryPivot, fiveNodeCompletionPivotSlope,
    orderedCompletionExtension_orderedIndex]
  ring

@[simp]
theorem fiveNodeCompletionAmbientRecoveryPivot_faceRetraction
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (v : ι → ℝ) :
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
        (faceRetraction data.completion v) =
      fiveNodeCompletionRecoveryPivot hlam data hcard
        (fun j ↦ faceRetraction data.completion v
          (orderedSpectralIndexEquiv lam hlam data.completion hcard j)) := by
  simp only [fiveNodeCompletionAmbientRecoveryPivot,
    fiveNodeCompletionRecoveryPivot, fiveNodeCompletionPivotSlope]
  ring

/-- The ambient affine pivot is Lipschitz, with its exact scalar slope. -/
theorem abs_fiveNodeCompletionAmbientRecoveryPivot_sub_le
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (v u : ι → ℝ) :
    |fiveNodeCompletionAmbientRecoveryPivot hlam data hcard v -
        fiveNodeCompletionAmbientRecoveryPivot hlam data hcard u| ≤
      |fiveNodeCompletionPivotSlope hlam data hcard| * dist v u := by
  let e := orderedSpectralIndexEquiv lam hlam data.completion hcard
  have hcoord : |v (e 0) - u (e 0)| ≤ dist v u := by
    simpa [Real.dist_eq] using (dist_le_pi_dist v u (e 0))
  rw [fiveNodeCompletionAmbientRecoveryPivot]
  change |(orderedCompletionSpectrum hlam data hcard 0 -
      v (e 0) * fiveNodeCompletionPivotSlope hlam data hcard) -
    (orderedCompletionSpectrum hlam data hcard 0 -
      u (e 0) * fiveNodeCompletionPivotSlope hlam data hcard)| ≤ _
  have heq :
      (orderedCompletionSpectrum hlam data hcard 0 -
          v (e 0) * fiveNodeCompletionPivotSlope hlam data hcard) -
        (orderedCompletionSpectrum hlam data hcard 0 -
          u (e 0) * fiveNodeCompletionPivotSlope hlam data hcard) =
      -(v (e 0) - u (e 0)) *
        fiveNodeCompletionPivotSlope hlam data hcard := by ring
  rw [heq, abs_mul, abs_neg]
  calc
    |v (e 0) - u (e 0)| *
          |fiveNodeCompletionPivotSlope hlam data hcard| =
        |fiveNodeCompletionPivotSlope hlam data hcard| *
          |v (e 0) - u (e 0)| := mul_comm _ _
    _ ≤ |fiveNodeCompletionPivotSlope hlam data hcard| * dist v u :=
      mul_le_mul_of_nonneg_left hcoord (abs_nonneg _)

/-- The affine completion pivot is asymptotically regular along the actual
orbit.  This uses only the vanishing same-parity signed chord and the
vanishing mass discarded by completion-face retraction. -/
theorem fiveNodeCompletionRecoveryPivot_abs_step_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Tendsto
      (fun n ↦ |fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard (n + 1)) -
        fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard n)|)
      atTop (nhds 0) := by
  let e := orderedSpectralIndexEquiv lam hlam data.completion hcard
  let i0 : ι := e 0
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → ι → ℝ := fun n ↦ faceRetraction data.completion (W n)
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ ι := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hout : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using data.even_outside_summable.tendsto_atTop_zero
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ 1 / 2 :=
    (hout.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ h.le
  have hscaled : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hout : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds (2 * 0)))
  have hdist : Tendsto (fun n ↦ dist (R n) (W n)) atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaled
    filter_upwards [hhalf] with n hn
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by simpa [weightOutsideMass] using hn)
  have hcoordRWabs : Tendsto (fun n ↦ |R n i0 - W n i0|)
      atTop (nhds 0) := by
    apply squeeze_zero (fun n ↦ abs_nonneg _)
    · intro n
      simpa [Real.dist_eq] using dist_le_pi_dist (R n) (W n) i0
    · exact hdist
  have hcoordRW : Tendsto (fun n ↦ R n i0 - W n i0)
      atTop (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 hcoordRWabs
  have hyabs (k : ℕ) : |y k i0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    calc
      y k i0 ^ 2 ≤ ∑ i : ι, y k i ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i0)
      _ = 1 := isThreeStepSpectralBlock_source_unit (hblock k)
  have hyDiff : Tendsto
      (fun n ↦ y (2 * (n + 1)) i0 - y (2 * n) i0)
      atTop (nhds 0) := by
    have h := (threeStepOrbit_sameParity_difference_tendsto_zero hblock).comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hi := tendsto_pi_nhds.1 h i0
    simpa [Pi.sub_apply, Nat.mul_add, Nat.add_assoc] using hi
  have hWdiffAbs : Tendsto (fun n ↦ |W (n + 1) i0 - W n i0|)
      atTop (nhds 0) := by
    have hbound (n : ℕ) :
        |W (n + 1) i0 - W n i0| ≤
          2 * |y (2 * (n + 1)) i0 - y (2 * n) i0| := by
      have hsum : |y (2 * (n + 1)) i0 + y (2 * n) i0| ≤ 2 := by
        calc
          |y (2 * (n + 1)) i0 + y (2 * n) i0| ≤
              |y (2 * (n + 1)) i0| + |y (2 * n) i0| := abs_add_le _ _
          _ ≤ 2 := by linarith [hyabs (2 * (n + 1)), hyabs (2 * n)]
      dsimp [W, spectralWeight]
      rw [sq_sub_sq, abs_mul]
      calc
        |y (2 * (n + 1)) i0 + y (2 * n) i0| *
              |y (2 * (n + 1)) i0 - y (2 * n) i0| =
            |y (2 * (n + 1)) i0 - y (2 * n) i0| *
              |y (2 * (n + 1)) i0 + y (2 * n) i0| := mul_comm _ _
        _ ≤
            |y (2 * (n + 1)) i0 - y (2 * n) i0| * 2 :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = 2 * |y (2 * (n + 1)) i0 - y (2 * n) i0| := by ring
    apply squeeze_zero (fun n ↦ abs_nonneg _) hbound
    simpa only [abs_zero, mul_zero] using (tendsto_const_nhds.mul hyDiff.abs : Tendsto
      (fun n ↦ 2 * |y (2 * (n + 1)) i0 - y (2 * n) i0|)
      atTop (nhds (2 * |(0 : ℝ)|)))
  have hWdiff : Tendsto (fun n ↦ W (n + 1) i0 - W n i0)
      atTop (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 hWdiffAbs
  have hRdiff : Tendsto (fun n ↦ R (n + 1) i0 - R n i0)
      atTop (nhds 0) := by
    have hRWsucc := hcoordRW.comp (tendsto_add_atTop_nat 1)
    have hRWsucc' : Tendsto (fun n ↦ R (n + 1) i0 - W (n + 1) i0)
        atTop (nhds 0) := by
      convert hRWsucc using 1
      ext n
      simp only [Function.comp_apply]
    have hsum := (hRWsucc'.add hWdiff).sub hcoordRW
    convert hsum using 1
    · ext n
      ring
    · ring
  have hpivotDiff : Tendsto
      (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard (n + 1)) -
        fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 0) := by
    let slope := fiveNodeCompletionPivotSlope hlam data hcard
    have hpivotR (m : ℕ) :
        fiveNodeCompletionRecoveryPivot hlam data hcard
            (orderedCompletionRetraction hlam data hcard m) =
          fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (R m) := by
      symm
      dsimp [R, W]
      rw [fiveNodeCompletionAmbientRecoveryPivot_faceRetraction]
      rfl
    have hmul : Tendsto (fun n ↦ -slope * (R (n + 1) i0 - R n i0))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hRdiff : Tendsto
        (fun n ↦ -slope * (R (n + 1) i0 - R n i0))
        atTop (nhds (-slope * 0)))
    apply hmul.congr'
    filter_upwards [] with n
    rw [hpivotR (n + 1), hpivotR n]
    simp only [fiveNodeCompletionAmbientRecoveryPivot]
    simp only [i0, e]
    dsimp [slope, fiveNodeCompletionPivotSlope]
    ring
  simpa only [abs_zero] using hpivotDiff.abs

/-- The affine recovery pivot preserves subsequential limits. -/
theorem tendsto_fiveNodeCompletionRecoveryPivot
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {f : ℕ → Fin 5 → ℝ} {w : Fin 5 → ℝ}
    (hw : Tendsto f atTop (nhds w)) :
    Tendsto (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard (f n))
      atTop (nhds (fiveNodeCompletionRecoveryPivot hlam data hcard w)) := by
  have hw0 : Tendsto (fun n ↦ f n 0) atTop (nhds (w 0)) :=
    tendsto_pi_nhds.1 hw 0
  unfold fiveNodeCompletionRecoveryPivot
  exact tendsto_const_nhds.sub
    ((hw0.mul tendsto_const_nhds).div_const _)

/-- A vector omega point maps to a scalar omega point under the affine
completion recovery pivot. -/
theorem fiveNodeCompletionRecoveryPivot_mapClusterPt
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) {w : Fin 5 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    MapClusterPt (fiveNodeCompletionRecoveryPivot hlam data hcard w) atTop
      (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
        (orderedCompletionRetraction hlam data hcard n)) := by
  obtain ⟨phi, hphi, hwSub⟩ := hw.tendsto_subseq
  have hpivotSub := tendsto_fiveNodeCompletionRecoveryPivot
    hlam data hcard hwSub
  apply MapClusterPt.of_comp hphi.tendsto_atTop hpivotSub.mapClusterPt

/-- Every scalar pivot cluster value avoiding the five completion nodes
lifts to a strictly positive completion-weight omega point. -/
theorem exists_positive_completion_mapClusterPt_of_pivot_mapClusterPt
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) {theta : ℝ}
    (htheta : MapClusterPt theta atTop
      (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
        (orderedCompletionRetraction hlam data hcard n)))
    (hthetaNodes : ∀ i : Fin 5,
      theta ≠ orderedCompletionSpectrum hlam data hcard i) :
    ∃ w : Fin 5 → ℝ,
      MapClusterPt w atTop (orderedCompletionRetraction hlam data hcard) ∧
      fiveNodeCompletionRecoveryPivot hlam data hcard w = theta ∧
      ∀ i, 0 < w i := by
  obtain ⟨phi, hphi, hthetaSub⟩ := htheta.tendsto_subseq
  let r : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  have hrSimplex (n : ℕ) : r (phi n) ∈ stdSimplex ℝ (Fin 5) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) (phi n)
  obtain ⟨w, hwSimplex, psi, hpsi, hwSub⟩ :=
    (isCompact_stdSimplex ℝ (Fin 5)).tendsto_subseq hrSimplex
  have hchi : StrictMono (phi ∘ psi) := hphi.comp hpsi
  have hwSub' : Tendsto (r ∘ (phi ∘ psi)) atTop (nhds w) := by
    apply hwSub.congr'
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hwCluster : MapClusterPt w atTop r :=
    MapClusterPt.of_comp hchi.tendsto_atTop hwSub'.mapClusterPt
  have hpivotSub := tendsto_fiveNodeCompletionRecoveryPivot
    hlam data hcard hwSub
  have hthetaSub' := hthetaSub.comp hpsi.tendsto_atTop
  have hpivotEq : fiveNodeCompletionRecoveryPivot hlam data hcard w = theta :=
    tendsto_nhds_unique hpivotSub hthetaSub'
  have hrec := orderedCompletionRetraction_mapClusterPt_recovery
    hlam hblock data hcard hwCluster
  have hwpos : ∀ i, 0 < w i := by
    intro i
    have hwi : w i ≠ 0 := by
      intro hzero
      have hi := hrec i
      rw [hzero, zero_mul, hpivotEq] at hi
      have hnodal : fiveNodeNodalWeight
          (orderedCompletionSpectrum hlam data hcard) i ≠ 0 :=
        fiveNode_nodalWeight_ne_zero
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective i
      have hgap : orderedCompletionSpectrum hlam data hcard i - theta ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (hthetaNodes i))
      have hrhs : data.energy *
          fiveNodeNodalWeight (orderedCompletionSpectrum hlam data hcard) i *
            (orderedCompletionSpectrum hlam data hcard i - theta) ≠ 0 :=
        mul_ne_zero (mul_ne_zero data.energy_pos.ne' hnodal) hgap
      exact hrhs hi.symm
    exact lt_of_le_of_ne (hwSimplex.1 i) (Ne.symm hwi)
  exact ⟨w, by simpa [r] using hwCluster, hpivotEq, hwpos⟩

/-- The local, interior-only dynamical statement left after connected-omega
reduction: a strictly positive omega point fixes the pivot of every omega
point.  Unlike the original endpoint classification, this predicate makes
no assertion at a vanishing retained coordinate. -/
def FiveNodeCompletionPositiveOmegaPivotRigidity
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Prop :=
  ∀ {w : Fin 5 → ℝ},
    MapClusterPt w atTop (orderedCompletionRetraction hlam data hcard) →
    (∀ i, 0 < w i) →
    ∀ {z : Fin 5 → ℝ},
      MapClusterPt z atTop (orderedCompletionRetraction hlam data hcard) →
      fiveNodeCompletionRecoveryPivot hlam data hcard z =
        fiveNodeCompletionRecoveryPivot hlam data hcard w

/-- Connected omega sets reduce the full endpoint-safe pivot theorem to the
interior rigidity statement.  If two pivot values differed, an intermediate
cluster value avoiding the five spectral nodes would lift to a positive
omega point and contradict rigidity. -/
theorem fiveNodeCompletionPivotOmegaSubsingleton_of_positiveOmegaPivotRigidity
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hrigid : FiveNodeCompletionPositiveOmegaPivotRigidity
      hlam data hcard) :
    FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard := by
  intro w z hw hz
  let pivot : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCompletionRecoveryPivot hlam data hcard
  let pivotSeq : ℕ → ℝ := fun n ↦
    pivot (orderedCompletionRetraction hlam data hcard n)
  have hstep : Tendsto (fun n ↦ |pivotSeq (n + 1) - pivotSeq n|)
      atTop (nhds 0) := by
    simpa [pivotSeq, pivot] using
      fiveNodeCompletionRecoveryPivot_abs_step_tendsto_zero
        hlam hblock data hcard
  have hwPivot : MapClusterPt (pivot w) atTop pivotSeq := by
    simpa [pivotSeq, pivot] using
      fiveNodeCompletionRecoveryPivot_mapClusterPt hlam data hcard hw
  have hzPivot : MapClusterPt (pivot z) atTop pivotSeq := by
    simpa [pivotSeq, pivot] using
      fiveNodeCompletionRecoveryPivot_mapClusterPt hlam data hcard hz
  by_contra hne
  have hcontra {u v : Fin 5 → ℝ}
      (hu : MapClusterPt u atTop (orderedCompletionRetraction hlam data hcard))
      (hv : MapClusterPt v atTop (orderedCompletionRetraction hlam data hcard))
      (huPivot : MapClusterPt (pivot u) atTop pivotSeq)
      (hvPivot : MapClusterPt (pivot v) atTop pivotSeq)
      (hlt : pivot u < pivot v) : False := by
    let mu := orderedCompletionSpectrum hlam data hcard
    obtain ⟨theta, htheta, hthetaNot⟩ :=
      (Set.Ioo_infinite hlt).exists_notMem_finset
        (Finset.univ.image mu)
    have hthetaCluster : MapClusterPt theta atTop pivotSeq :=
      mapClusterPt_between_of_abs_step_tendsto_zero
        huPivot hvPivot htheta.1 htheta.2 hstep
    have hthetaNodes (i : Fin 5) : theta ≠ mu i := by
      intro heq
      apply hthetaNot
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩
    obtain ⟨q, hq, hpivotq, hqpos⟩ :=
      exists_positive_completion_mapClusterPt_of_pivot_mapClusterPt
        hlam hblock hnonzero data hcard
        (by simpa [pivotSeq, pivot] using hthetaCluster) hthetaNodes
    have hrigid := hrigid hq hqpos hu
    change pivot u = pivot q at hrigid
    change pivot q = theta at hpivotq
    have himpossible : pivot u < pivot u := by
      calc
        pivot u < theta := htheta.1
        _ = pivot q := hpivotq.symm
        _ = pivot u := hrigid.symm
    exact (lt_irrefl _ himpossible)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra hw hz hwPivot hzPivot hlt
  · exact hcontra hz hw hzPivot hwPivot hgt

/-- Eventual orientation of the exact completion-face pivot drift. This is
the precise scalar dynamical conclusion supplied by the transverse sign condition. -/
def FiveNodeCompletionExactPivotDriftEventuallyOriented
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Prop :=
  ∀ N : ℕ,
    let wTail : ℕ → ι → ℝ :=
      fun n ↦ spectralWeight (y (2 * (N + n)))
    let v : ℕ → ι → ℝ :=
      fun n ↦ faceRetraction data.completion (wTail n)
    let drift : ℕ → ℝ := fun n ↦
      fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
          (threeStepWeightReturn lam (v n)) -
        fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (v n)
    (∀ᶠ n in atTop, 0 ≤ drift n) ∨
      (∀ᶠ n in atTop, drift n ≤ 0)

theorem fiveNodeCompletionRecoveryPivot_mem_Icc_of_stdSimplex
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) {w : Fin 5 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 5)) :
    fiveNodeCompletionRecoveryPivot hlam data hcard w ∈
      Set.Icc
        (orderedCompletionSpectrum hlam data hcard 0 -
          |fiveNodeCompletionPivotSlope hlam data hcard|)
        (orderedCompletionSpectrum hlam data hcard 0 +
          |fiveNodeCompletionPivotSlope hlam data hcard|) := by
  have hw0 : 0 ≤ w 0 := hw.1 0
  have hw0le : w 0 ≤ 1 := by
    calc
      w 0 ≤ ∑ i : Fin 5, w i :=
        Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ 0)
      _ = 1 := hw.2
  have habs : |w 0 * fiveNodeCompletionPivotSlope hlam data hcard| ≤
      |fiveNodeCompletionPivotSlope hlam data hcard| := by
    rw [abs_mul, abs_of_nonneg hw0]
    nlinarith [abs_nonneg (fiveNodeCompletionPivotSlope hlam data hcard)]
  have hpivotEq :
      fiveNodeCompletionRecoveryPivot hlam data hcard w =
        orderedCompletionSpectrum hlam data hcard 0 -
          w 0 * fiveNodeCompletionPivotSlope hlam data hcard := by
    simp only [fiveNodeCompletionRecoveryPivot,
      fiveNodeCompletionPivotSlope]
    ring
  rw [hpivotEq]
  have habs' := abs_le.mp habs
  constructor <;> linarith

/-- The exact orientation conclusion, together with the proved
summable face-pseudoorbit defect, forces convergence of the affine recovery
pivot. -/
theorem fiveNodeCompletionRecoveryPivot_tendsto_of_exactDriftEventuallyOriented
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (horiented :
      FiveNodeCompletionExactPivotDriftEventuallyOriented hlam data hcard) :
    ∃ theta : ℝ, Tendsto
      (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds theta) := by
  obtain ⟨N, hpseudo⟩ := data.even_retraction_pseudoorbit
  let wTail : ℕ → ι → ℝ :=
    fun n ↦ spectralWeight (y (2 * (N + n)))
  let v : ℕ → ι → ℝ :=
    fun n ↦ faceRetraction data.completion (wTail n)
  let pivot : (ι → ℝ) → ℝ :=
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
  let alpha : ℕ → ℝ := fun n ↦ pivot (v n)
  let mainTerm : ℕ → ℝ := fun n ↦
    pivot (threeStepWeightReturn lam (v n)) - pivot (v n)
  let eta : ℕ → ℝ := fun n ↦
    pivot (v (n + 1)) - pivot (threeStepWeightReturn lam (v n))
  have hetaAbs : Summable (fun n ↦ |eta n|) := by
    apply Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      (fun n ↦ ?_)
      (hpseudo.mul_left |fiveNodeCompletionPivotSlope hlam data hcard|)
    dsimp [eta, pivot]
    exact abs_fiveNodeCompletionAmbientRecoveryPivot_sub_le
      hlam data hcard _ _
  have heta : Summable eta := hetaAbs.of_abs
  have hsimplex (n : ℕ) :
      orderedCompletionRetraction hlam data hcard (N + n) ∈
        stdSimplex ℝ (Fin 5) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) (N + n)
  have halphaEq (n : ℕ) : alpha n =
      fiveNodeCompletionRecoveryPivot hlam data hcard
        (orderedCompletionRetraction hlam data hcard (N + n)) := by
    dsimp [alpha, pivot, v, wTail]
    rw [fiveNodeCompletionAmbientRecoveryPivot_faceRetraction]
    rfl
  let lower := orderedCompletionSpectrum hlam data hcard 0 -
    |fiveNodeCompletionPivotSlope hlam data hcard|
  let upper := orderedCompletionSpectrum hlam data hcard 0 +
    |fiveNodeCompletionPivotSlope hlam data hcard|
  have hbounds (n : ℕ) : alpha n ∈ Set.Icc lower upper := by
    rw [halphaEq n]
    exact fiveNodeCompletionRecoveryPivot_mem_Icc_of_stdSimplex
      hlam data hcard (hsimplex n)
  have hbelow : BddBelow (Set.range alpha) := by
    refine ⟨lower, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hbounds n).1
  have habove : BddAbove (Set.range alpha) := by
    refine ⟨upper, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hbounds n).2
  have hstep (n : ℕ) :
      alpha (n + 1) - alpha n = mainTerm n + eta n := by
    dsimp [alpha, mainTerm, eta]
    ring
  have horientedTail :
      (∀ᶠ n in atTop, 0 ≤ mainTerm n) ∨
        (∀ᶠ n in atTop, mainTerm n ≤ 0) := by
    simpa [mainTerm, pivot, v, wTail] using horiented N
  obtain ⟨theta, hthetaTail⟩ :=
    bounded_tendsto_of_summable_error_and_eventually_oriented
      hbelow habove heta hstep horientedTail
  refine ⟨theta, ?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  have hthetaTail' : Tendsto
      (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
        (orderedCompletionRetraction hlam data hcard (N + n)))
      atTop (nhds theta) := by
    apply hthetaTail.congr'
    exact Filter.Eventually.of_forall fun n ↦ halphaEq n
  simpa only [Nat.add_comm] using hthetaTail'

/-- Convergence of the recovery pivot promotes immediately to the exact
singleton-pivot omega statement expected by the completion bridge. -/
theorem fiveNodeCompletionPivotOmegaSubsingleton_of_recoveryPivot_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) {theta : ℝ}
    (htheta : Tendsto
      (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds theta)) :
    FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard := by
  intro w z hw hz
  have hpivot_of_cluster {u : Fin 5 → ℝ}
      (hu : MapClusterPt u atTop
        (orderedCompletionRetraction hlam data hcard)) :
      fiveNodeCompletionRecoveryPivot hlam data hcard u = theta := by
    obtain ⟨phi, hphi, huSub⟩ := hu.tendsto_subseq
    have hu0 : Tendsto
        (fun n ↦ orderedCompletionRetraction hlam data hcard (phi n) 0)
        atTop (nhds (u 0)) := tendsto_pi_nhds.1 huSub 0
    have hpivotSub : Tendsto
        (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard (phi n)))
        atTop (nhds (fiveNodeCompletionRecoveryPivot hlam data hcard u)) := by
      unfold fiveNodeCompletionRecoveryPivot
      exact (tendsto_const_nhds.sub
        ((hu0.mul tendsto_const_nhds).div_const _))
    have hthetaSub := htheta.comp hphi.tendsto_atTop
    exact tendsto_nhds_unique hpivotSub hthetaSub
  rw [hpivot_of_cluster hw, hpivot_of_cluster hz]

/-- Final finite-variation bridge: only has to establish eventual
orientation of the exact face drift. -/
theorem fiveNodeCompletionPivotOmegaSubsingleton_of_exactDriftEventuallyOriented
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (horiented :
      FiveNodeCompletionExactPivotDriftEventuallyOriented hlam data hcard) :
    FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard := by
  obtain ⟨theta, htheta⟩ :=
    fiveNodeCompletionRecoveryPivot_tendsto_of_exactDriftEventuallyOriented
      hlam hblock hnonzero data hcard horiented
  exact fiveNodeCompletionPivotOmegaSubsingleton_of_recoveryPivot_tendsto
    hlam data hcard htheta

end

end ProofProject
