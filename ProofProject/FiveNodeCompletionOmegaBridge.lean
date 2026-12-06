module

public import ProofProject.ThreeStepCompletionReindex

@[expose] public section


/-!
# The singleton-omega bridge for a five-node completion

the squared-weight uniqueness is stated as uniqueness of the squared-weight
omega limit, whereas the global Lean reduction expects convergence of the
signed even and odd iterates. This module treats the purely topological
bridge between those formulations.

The normalized completion retractions stay in the closed standard simplex,
including when a cluster point lies on a pivot endpoint. Consequently it is
enough to prove that their map-cluster points are pairwise equal. Compactness
then supplies a cluster point and turns uniqueness into convergence; the
existing weight-recovery theorem supplies the signed parity limits.

No assertion about the missing neutral dynamics is made here.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

/-- A sequence contained in a compact set converges once all of its
map-cluster points coincide.  The limit is produced from compactness rather
than included as an assumption. -/
theorem tendsto_of_compact_range_of_subsingleton_mapClusterPts
    {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : ℕ → X}
    (hf : ∀ n, f n ∈ K)
    (homega : ∀ {x z : X},
      MapClusterPt x atTop f → MapClusterPt z atTop f → x = z) :
    ∃ x ∈ K, Tendsto f atTop (nhds x) := by
  have hfrequent : ∃ᶠ n in atTop, f n ∈ K :=
    (Filter.Eventually.of_forall hf).frequently
  obtain ⟨x, hxK, hx⟩ := hK.exists_mapClusterPt_of_frequently hfrequent
  refine ⟨x, hxK, hK.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall hf) ?_⟩
  intro z _hzK hz
  exact homega hz hx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extend ordered coordinates on the completion face by zero to the ambient
spectral type. -/
def orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) : ι → ℝ := fun i ↦
  if hi : i ∈ data.completion then
    w ((orderedSpectralIndexEquiv lam hlam data.completion hcard).symm
      ⟨i, hi⟩)
  else 0

@[simp]
theorem orderedCompletionExtension_orderedIndex
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) (j : Fin m) :
    orderedCompletionExtension hlam data hcard w
        (orderedSpectralIndexEquiv lam hlam data.completion hcard j) =
      w j := by
  simp [orderedCompletionExtension]

theorem orderedCompletionExtension_eq_zero_of_not_mem
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) {i : ι} (hi : i ∉ data.completion) :
    orderedCompletionExtension hlam data hcard w i = 0 := by
  simp [orderedCompletionExtension, hi]

/-- Finite sums against an extended completion weight can be computed in
ordered face coordinates. -/
theorem sum_orderedCompletionExtension_mul
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) (g : ι → ℝ) :
    ∑ j : Fin m, w j *
        g (orderedSpectralIndexEquiv lam hlam data.completion hcard j) =
      ∑ i : ι, orderedCompletionExtension hlam data hcard w i * g i := by
  let e : Fin m ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let wFull : ι → ℝ := orderedCompletionExtension hlam data hcard w
  calc
    ∑ j : Fin m, w j * g (e j) =
        ∑ j : Fin m, wFull (e j) * g (e j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [wFull, e]
    _ = ∑ i : {i // i ∈ data.completion}, wFull i * g i := by
      exact Equiv.sum_comp e (fun i : {i // i ∈ data.completion} ↦
        wFull i * g i)
    _ = ∑ i ∈ data.completion, wFull i * g i :=
      Finset.sum_coe_sort data.completion (fun i ↦ wFull i * g i)
    _ = ∑ i : ι, wFull i * g i := by
      apply Finset.sum_subset (Finset.subset_univ data.completion)
      intro i _ hi
      simp [wFull, orderedCompletionExtension, hi]

/-- Convergence in ordered face coordinates is equivalent to convergence of
the ambient face retraction to the zero extension. -/
theorem faceRetraction_tendsto_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    {phi : ℕ → ℕ} {w : Fin m → ℝ}
    (hordered : Tendsto
      (fun n ↦ orderedCompletionRetraction hlam data hcard (phi n))
      atTop (nhds w)) :
    Tendsto
      (fun n ↦ faceRetraction data.completion
        (spectralWeight (y (2 * phi n))))
      atTop
      (nhds (orderedCompletionExtension hlam data hcard w)) := by
  let e : Fin m ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let r : ℕ → ι → ℝ := fun n ↦
    faceRetraction data.completion (spectralWeight (y (2 * phi n)))
  let wFull : ι → ℝ := orderedCompletionExtension hlam data hcard w
  have hsubtype : Tendsto
      (fun n (i : {i // i ∈ data.completion}) ↦ r n i)
      atTop (nhds (fun i ↦ w (e.symm i))) := by
    have h := tendsto_pi_equiv_symm e hordered
    simpa [orderedCompletionRetraction, e, r, Function.comp_def] using h
  have hfull : Tendsto r atTop (nhds wFull) := by
    apply tendsto_pi_nhds.2
    intro i
    by_cases hi : i ∈ data.completion
    · have hiT := tendsto_pi_nhds.1 hsubtype ⟨i, hi⟩
      simpa [wFull, orderedCompletionExtension, hi] using hiT
    · have hzero : (fun n ↦ r n i) = fun _ ↦ 0 := by
        funext n
        exact faceRetraction_supported data.completion
          (spectralWeight (y (2 * phi n))) i hi
      rw [hzero]
      simpa [wFull, orderedCompletionExtension, hi] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ))
          atTop (nhds 0))
  simpa [r, wFull] using hfull

/-- A cluster point of the ordered face retraction is the limit, along the
same subsequence, of the full even squared weights after zero extension.
Summability of the discarded mass is the only input. -/
theorem orderedCompletionRetraction_mapClusterPt_fullWeight
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    {w : Fin m → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      Tendsto
        (fun n ↦ spectralWeight (y (2 * phi n))) atTop
        (nhds (orderedCompletionExtension hlam data hcard w)) := by
  obtain ⟨phi, hphi, hordered⟩ := hw.tendsto_subseq
  have hret := faceRetraction_tendsto_orderedCompletionExtension
    hlam data hcard hordered
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * phi n))
  have hprob : ∀ n, W n ∈ stdSimplex ℝ ι := by
    intro n
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * phi n))⟩
  have hout : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W, Function.comp_def] using
      data.even_outside_summable.tendsto_atTop_zero.comp hphi.tendsto_atTop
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
  have hdist : Tendsto
      (fun n ↦ dist (faceRetraction data.completion (W n)) (W n))
      atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaled
    filter_upwards [hhalf] with n hn
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by simpa [weightOutsideMass] using hn)
  refine ⟨phi, hphi, ?_⟩
  have hret' : Tendsto
      (fun n ↦ faceRetraction data.completion (W n)) atTop
      (nhds (orderedCompletionExtension hlam data hcard w)) := by
    simpa [W] using hret
  simpa [W] using hret'.congr_dist hdist

/-- Every ordered completion node satisfies the limiting product equation. -/
theorem ThreeStepCompletionData.ordered_completion_equation
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) (i : Fin m) :
    threeStepLimitEval data.cEven
        (orderedCompletionSpectrum hlam data hcard i) *
      threeStepLimitEval data.cOdd
        (orderedCompletionSpectrum hlam data hcard i) = data.energy := by
  have hi :
      (orderedSpectralIndexEquiv lam hlam data.completion hcard i : ι) ∈
        data.completion :=
    (orderedSpectralIndexEquiv lam hlam data.completion hcard i).property
  have hi' :
      (orderedSpectralIndexEquiv lam hlam data.completion hcard i : ι) ∈
        threeStepCompletionIndices lam data.cEven data.cOdd data.energy := by
    rw [← data.completion_eq]
    exact hi
  have heq := (Finset.mem_filter.mp hi').2
  simpa only [orderedCompletionSpectrum] using heq

/-- Neither limiting cubic vanishes at an ordered completion node. -/
theorem ThreeStepCompletionData.ordered_even_eval_ne_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) (i : Fin m) :
    threeStepLimitEval data.cEven
      (orderedCompletionSpectrum hlam data hcard i) ≠ 0 := by
  intro hz
  have hprod := data.ordered_completion_equation hlam hcard i
  rw [hz, zero_mul] at hprod
  exact data.energy_pos.ne' hprod.symm

/-- The endpoint-safe affine recovery coordinate for a five-node omega
weight.  At an interior point it is the usual reciprocal-weight pivot; at a
pivot endpoint it remains well-defined and equals the vanished node. -/
def fiveNodeCompletionRecoveryPivot
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (w : Fin 5 → ℝ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam data hcard
  mu 0 -
    w 0 * threeStepLimitEval data.cEven (mu 0) /
      (data.energy * fiveNodeNodalWeight mu 0)

/-- Every omega weight on a five-node completion satisfies the exact affine
five-node recovery formula with the common limiting cubic and energy.  This
is valid on the closed pivot interval: no positivity or division by a
possibly vanishing limiting weight is used. -/
theorem orderedCompletionRetraction_mapClusterPt_recovery
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {w : Fin 5 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∀ i : Fin 5,
      w i * threeStepLimitEval data.cEven
          (orderedCompletionSpectrum hlam data hcard i) =
        data.energy *
          fiveNodeNodalWeight
            (orderedCompletionSpectrum hlam data hcard) i *
          (orderedCompletionSpectrum hlam data hcard i -
            fiveNodeCompletionRecoveryPivot hlam data hcard w) := by
  let mu : Fin 5 → ℝ := orderedCompletionSpectrum hlam data hcard
  let wFull : ι → ℝ :=
    orderedCompletionExtension hlam data hcard w
  obtain ⟨phi, hphi, hwFull⟩ :=
    orderedCompletionRetraction_mapClusterPt_fullWeight
      hlam hblock data hcard hw
  have hc : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * phi n))) atTop
      (nhds data.cEven) :=
    data.even_coefficients.comp hphi.tendsto_atTop
  have horthFull : ∀ j : Fin 3,
      ∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) * lam i ^ (j : ℕ) = 0 := by
    intro j
    let s : ℕ → ℝ := fun n ↦
      ∑ i : ι, spectralWeight (y (2 * phi n)) i *
        generalMonicEval 3
          (threeStepCoefficients lam (y (2 * phi n))) (lam i) *
        lam i ^ (j : ℕ)
    have hs : Tendsto s atTop
        (nhds (∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) * lam i ^ (j : ℕ))) := by
      dsimp [s]
      apply tendsto_finsetSum
      intro i _
      exact ((tendsto_pi_nhds.1 hwFull i).mul
        (tendsto_threeStepLimitEval_of_coefficients hc (lam i))).mul
          tendsto_const_nhds
    have hsZero : Tendsto s atTop (nhds 0) := by
      have heq : s = fun _ ↦ 0 := by
        funext n
        exact isThreeStepSpectralBlock_orthogonal
          (hblock (2 * phi n)) j
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hs hsZero
  have henergyFull :
      ∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) ^ 2 = data.energy := by
    let s : ℕ → ℝ := fun n ↦
      ∑ i : ι, spectralWeight (y (2 * phi n)) i *
        generalMonicEval 3
          (threeStepCoefficients lam (y (2 * phi n))) (lam i) ^ 2
    have hs : Tendsto s atTop
        (nhds (∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) ^ 2)) := by
      dsimp [s]
      apply tendsto_finsetSum
      intro i _
      exact (tendsto_pi_nhds.1 hwFull i).mul
        ((tendsto_threeStepLimitEval_of_coefficients hc (lam i)).pow 2)
    have hsEnergy : Tendsto s atTop (nhds data.energy) := by
      have hdata := data.energy_tendsto.comp
        (hphi.const_mul (by omega : 0 < 2)).tendsto_atTop
      have heq : s = fun n ↦ threeStepOrbitEnergy lam y (2 * phi n) := by
        funext n
        rfl
      rw [heq]
      change Tendsto (fun n ↦ threeStepOrbitEnergy lam y (2 * phi n))
        atTop (nhds data.energy) at hdata
      exact hdata
    exact tendsto_nhds_unique hs hsEnergy
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3 data.cEven (mu i) *
        mu i ^ (j : ℕ) = 0 := by
    intro j
    have hsum := sum_orderedCompletionExtension_mul
      hlam data hcard w
      (fun i ↦ threeStepLimitEval data.cEven (lam i) *
        lam i ^ (j : ℕ))
    calc
      ∑ i : Fin 5, w i * generalMonicEval 3 data.cEven (mu i) *
          mu i ^ (j : ℕ) =
          ∑ i : Fin 5, w i *
            (threeStepLimitEval data.cEven (mu i) * mu i ^ (j : ℕ)) := by
        simp only [threeStepLimitEval, mul_assoc]
      _ = ∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) * lam i ^ (j : ℕ) := by
        simpa only [mu, orderedCompletionSpectrum, wFull, mul_assoc] using hsum
      _ = 0 := horthFull j
  have henergy : generalMonicEnergy 3 mu w data.cEven = data.energy := by
    unfold generalMonicEnergy
    have hsum := sum_orderedCompletionExtension_mul
      hlam data hcard w
      (fun i ↦ threeStepLimitEval data.cEven (lam i) ^ 2)
    have hh := henergyFull
    rw [← hsum] at hh
    simpa only [mu, orderedCompletionSpectrum, threeStepLimitEval] using hh
  obtain ⟨theta, hrecovery⟩ :=
    fiveNode_cubic_recovery_exists hmu horth
      (henergy.trans_ne data.energy_pos.ne')
  have hnodal0 : fiveNodeNodalWeight mu 0 ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hmu 0
  have hden : data.energy * fiveNodeNodalWeight mu 0 ≠ 0 :=
    mul_ne_zero data.energy_pos.ne' hnodal0
  have htheta : theta = fiveNodeCompletionRecoveryPivot hlam data hcard w := by
    have h0 := hrecovery 0
    rw [henergy] at h0
    change theta = mu 0 -
      w 0 * generalMonicEval 3 data.cEven (mu 0) /
        (data.energy * fiveNodeNodalWeight mu 0)
    have hquot :
        w 0 * generalMonicEval 3 data.cEven (mu 0) /
            (data.energy * fiveNodeNodalWeight mu 0) =
          mu 0 - theta := by
      apply (div_eq_iff hden).2
      simpa only [mul_comm] using h0
    rw [hquot]
    ring
  intro i
  have hi := hrecovery i
  rw [henergy, htheta] at hi
  simpa [mu, threeStepLimitEval] using hi

/-- Equality of the endpoint-safe recovery pivot forces equality of two
five-node completion omega weights. -/
theorem orderedCompletionRetraction_mapClusterPt_eq_of_recoveryPivot_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {w z : Fin 5 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hz : MapClusterPt z atTop
      (orderedCompletionRetraction hlam data hcard))
    (hpivot : fiveNodeCompletionRecoveryPivot hlam data hcard w =
      fiveNodeCompletionRecoveryPivot hlam data hcard z) :
    w = z := by
  have hrecw := orderedCompletionRetraction_mapClusterPt_recovery
    hlam hblock data hcard hw
  have hrecz := orderedCompletionRetraction_mapClusterPt_recovery
    hlam hblock data hcard hz
  funext i
  have hi := hrecw i
  rw [hpivot] at hi
  exact mul_right_cancel₀
    (data.ordered_even_eval_ne_zero hlam hcard i)
    (hi.trans (hrecz i).symm)

/-- At every finite time, the ordered retraction to a nonempty completion
face is a probability weight.  Finite-time positivity is used only to show
that the face mass is nonzero; limiting coordinates are allowed to vanish. -/
theorem orderedCompletionRetraction_mem_stdSimplex_of_nonzero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) {m : ℕ}
    (hcard : data.completion.card = m) (hm : 0 < m) (n : ℕ) :
    orderedCompletionRetraction hlam data hcard n ∈
      stdSimplex ℝ (Fin m) := by
  let e : Fin m ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let w : ι → ℝ := spectralWeight (y (2 * n))
  let r : ι → ℝ := faceRetraction data.completion w
  have hcompletionNonempty : data.completion.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have : data.completion.card = 0 := by simp [hempty]
    omega
  obtain ⟨i, hi⟩ := hcompletionNonempty
  have hwpos : 0 < w i := by
    exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ sq_nonneg _
  have hmasspos : 0 < faceMass data.completion w := by
    have hle : w i ≤ ∑ j ∈ data.completion, w j :=
      Finset.single_le_sum (fun j _ ↦ hw_nonneg j) hi
    exact hwpos.trans_le hle
  have hrnonneg : ∀ j, 0 ≤ r j :=
    faceRetraction_nonneg hw_nonneg hmasspos.le
  have hrsum : ∑ j, r j = 1 := faceRetraction_sum hmasspos.ne'
  constructor
  · intro j
    exact hrnonneg (e j)
  · change ∑ j : Fin m, r (e j) = 1
    calc
      ∑ j : Fin m, r (e j) =
          ∑ j : {i // i ∈ data.completion}, r j := by
        exact Equiv.sum_comp e (fun j : {i // i ∈ data.completion} ↦ r j)
      _ = ∑ j ∈ data.completion, r j :=
        Finset.sum_coe_sort data.completion r
      _ = ∑ j, r j := by
        apply Finset.sum_subset (Finset.subset_univ data.completion)
        intro j _ hj
        exact faceRetraction_supported data.completion w j hj
      _ = 1 := hrsum

/-- The exact source-style missing input for a five-node completion is that
the omega set of its ordered normalized even weights is a subsingleton.
Compactness makes it nonempty, so this is equivalent to assertion
that the squared-weight omega set is a singleton. -/
def FiveNodeCompletionOmegaSubsingleton
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Prop :=
  ∀ {w z : Fin 5 → ℝ},
    MapClusterPt w atTop (orderedCompletionRetraction hlam data hcard) →
    MapClusterPt z atTop (orderedCompletionRetraction hlam data hcard) →
    w = z

/-- The dynamical input left by the algebraic recovery bridge:
all omega weights have the same scalar pivot. This is the positional
conclusion proved informally by the transverse sign condition, and is strictly smaller than
assuming convergence of the five weights. -/
def FiveNodeCompletionPivotOmegaSubsingleton
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Prop :=
  ∀ {w z : Fin 5 → ℝ},
    MapClusterPt w atTop (orderedCompletionRetraction hlam data hcard) →
    MapClusterPt z atTop (orderedCompletionRetraction hlam data hcard) →
    fiveNodeCompletionRecoveryPivot hlam data hcard w =
      fiveNodeCompletionRecoveryPivot hlam data hcard z

/-- Endpoint-safe recovery promotes uniqueness of the scalar pivot on the
omega set to uniqueness of the entire squared-weight omega set. -/
theorem fiveNodeCompletionOmegaSubsingleton_of_pivotOmegaSubsingleton
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hpivot : FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard) :
    FiveNodeCompletionOmegaSubsingleton hlam data hcard := by
  intro w z hw hz
  exact orderedCompletionRetraction_mapClusterPt_eq_of_recoveryPivot_eq
    hlam hblock data hcard hw hz (hpivot hw hz)

/-- Singleton-omega conclusion is exactly enough to discharge the
five-node completion case expected by the global reduction. Pivot-endpoint
limits are retained because compactness is taken in the closed simplex. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_omegaSubsingleton
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (homega : FiveNodeCompletionOmegaSubsingleton hlam data hcard) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  have hsimplex : ∀ n,
      orderedCompletionRetraction hlam data hcard n ∈
        stdSimplex ℝ (Fin 5) := by
    intro n
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) n
  obtain ⟨wStar, _hwStar, hwTendsto⟩ :=
    tendsto_of_compact_range_of_subsingleton_mapClusterPts
      (isCompact_stdSimplex ℝ (Fin 5)) hsimplex homega
  exact
    threeStepOrbit_even_odd_tendsto_of_orderedCompletionRetraction_tendsto
      hlam hblock data hcard hwTendsto

/-- The completion-card-five hypothesis required by the global reduction is
therefore reduced to the scalar positional theorem, not to a disguised
assumption of vector convergence. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_pivotOmegaSubsingleton
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hpivot : FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  exact
    threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_omegaSubsingleton
      hlam hblock hnonzero data hcard
      (fiveNodeCompletionOmegaSubsingleton_of_pivotOmegaSubsingleton
        hlam hblock data hcard hpivot)

end

end ProofProject
