module

public import ProofProject.FiveNodeExternalFiniteMassOneCrossing
public import ProofProject.ThreeStepCompletionReindexDynamics
public import ProofProject.ThreeStepCompletionRetractionPositive

@[expose] public section


/-!
# Exact finite-external model of a five-node completion tail

The external-mass chart is indexed by the original ambient index type.  An
index belonging to the five-node completion is assigned zero external mass;
this harmless duplication avoids a separate complement reindexing.  The
resulting `Sum (Fin 5) ι` moment systems are exactly the original ambient
moment systems.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered restriction of an arbitrary ambient weight to the normalized
five-node completion face. -/
def fiveNodeCompletionCoreRetraction
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (W : ι → ℝ) : Fin 5 → ℝ :=
  fun j ↦ faceRetraction data.completion W
    (orderedSpectralIndexEquiv lam hlam data.completion hcard j)

/-- External masses, extended by zero on the completion itself. -/
def fiveNodeCompletionExternalMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (W : ι → ℝ) : ι → ℝ :=
  fun i ↦ if i ∈ data.completion then 0 else W i

/-- The ambient index represented by a core or external chart coordinate. -/
def fiveNodeCompletionAmbientIndex
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Sum (Fin 5) ι → ι
  | Sum.inl j =>
      orderedSpectralIndexEquiv lam hlam data.completion hcard j
  | Sum.inr i => i

@[simp]
theorem fiveNodeCompletionExternalMass_of_mem
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (W : ι → ℝ)
    {i : ι} (hi : i ∈ data.completion) :
    fiveNodeCompletionExternalMass data W i = 0 := by
  simp [fiveNodeCompletionExternalMass, hi]

@[simp]
theorem fiveNodeCompletionExternalMass_of_not_mem
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (W : ι → ℝ)
    {i : ι} (hi : i ∉ data.completion) :
    fiveNodeCompletionExternalMass data W i = W i := by
  simp [fiveNodeCompletionExternalMass, hi]

theorem sum_fiveNodeCompletionExternalMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (W : ι → ℝ) :
    ∑ i, fiveNodeCompletionExternalMass data W i =
      weightOutsideMass data.completion W := by
  classical
  unfold fiveNodeCompletionExternalMass weightOutsideMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ data.completion <;> simp [hi]

@[simp]
theorem fiveNodeCompletionAmbientSpectrum_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (x : Sum (Fin 5) ι) :
    fiveNodeExternalAmbientSpectrum
        (orderedCompletionSpectrum hlam data hcard) lam x =
      lam (fiveNodeCompletionAmbientIndex hlam data hcard x) := by
  cases x <;> rfl

/-- The core prefactor `1 - external mass` is exactly the retained face
mass. -/
theorem one_sub_sum_fiveNodeCompletionExternalMass_eq_faceMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (W : ι → ℝ)
    (hsum : ∑ i, W i = 1) :
    1 - ∑ i, fiveNodeCompletionExternalMass data W i =
      faceMass data.completion W := by
  rw [sum_fiveNodeCompletionExternalMass]
  have hsplit := faceMass_add_outsideMass data.completion W
  simpa [weightOutsideMass, hsum] using
    (sub_eq_iff_eq_add.mpr hsplit.symm)

/-- On a nonempty retained face, proportional core reduction followed by
face normalization recovers the original retained ambient weight exactly. -/
theorem fiveNodeExternalAmbientWeight_completion_inl
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (W : ι → ℝ)
    (hsum : ∑ i, W i = 1)
    (hmass : faceMass data.completion W ≠ 0) (j : Fin 5) :
    fiveNodeExternalAmbientWeight
        (fiveNodeCompletionCoreRetraction hlam data hcard W)
        (fiveNodeCompletionExternalMass data W) (Sum.inl j) =
      W (orderedSpectralIndexEquiv lam hlam data.completion hcard j) := by
  let e : Fin 5 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  have hj : (e j : ι) ∈ data.completion := (e j).property
  rw [fiveNodeExternalAmbientWeight]
  rw [one_sub_sum_fiveNodeCompletionExternalMass_eq_faceMass data W hsum]
  change faceMass data.completion W *
      faceRetraction data.completion W (e j) = W (e j)
  rw [faceRetraction, if_pos hj]
  field_simp [hmass]

@[simp]
theorem fiveNodeExternalAmbientWeight_completion_inr
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (W : ι → ℝ) (i : ι) :
    fiveNodeExternalAmbientWeight
        (fiveNodeCompletionCoreRetraction hlam data hcard W)
        (fiveNodeCompletionExternalMass data W) (Sum.inr i) =
      if i ∈ data.completion then 0 else W i := by
  rfl

/-- Every finite moment sum in the duplicated external chart is exactly the
corresponding original ambient sum. -/
theorem sum_fiveNodeExternalAmbientWeight_completion_mul
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (W : ι → ℝ)
    (hsum : ∑ i, W i = 1)
    (hmass : faceMass data.completion W ≠ 0)
    (g : ι → ℝ) :
    ∑ x : Sum (Fin 5) ι,
        fiveNodeExternalAmbientWeight
            (fiveNodeCompletionCoreRetraction hlam data hcard W)
            (fiveNodeCompletionExternalMass data W) x *
          g (fiveNodeCompletionAmbientIndex hlam data hcard x) =
      ∑ i, W i * g i := by
  classical
  let e : Fin 5 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  rw [Fintype.sum_sum_type]
  have hleft :
      (∑ j : Fin 5,
        fiveNodeExternalAmbientWeight
            (fiveNodeCompletionCoreRetraction hlam data hcard W)
            (fiveNodeCompletionExternalMass data W) (Sum.inl j) *
          g (fiveNodeCompletionAmbientIndex hlam data hcard (Sum.inl j))) =
        ∑ i ∈ data.completion, W i * g i := by
    calc
      _ = ∑ j : Fin 5, W (e j) * g (e j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [fiveNodeExternalAmbientWeight_completion_inl
          hlam data hcard W hsum hmass]
        rfl
      _ = ∑ i : {i // i ∈ data.completion}, W i * g i := by
        exact Equiv.sum_comp e (fun i : {i // i ∈ data.completion} ↦
          W i * g i)
      _ = ∑ i ∈ data.completion, W i * g i :=
        Finset.sum_coe_sort data.completion (fun i ↦ W i * g i)
  rw [hleft]
  have hface :
      (∑ i ∈ data.completion, W i * g i) =
        ∑ i, if i ∈ data.completion then W i * g i else 0 := by
    simp
  rw [hface, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ data.completion <;>
    simp [fiveNodeCompletionAmbientIndex,
      fiveNodeExternalAmbientWeight_completion_inr, hi]

/-- The first ambient cubic in the finite-external chart is the actual
ambient cubic. -/
theorem threeStepWeightPolynomial_fiveNodeCompletionExternalAmbient
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (W : ι → ℝ)
    (hsum : ∑ i, W i = 1)
    (hmass : faceMass data.completion W ≠ 0) :
    threeStepWeightPolynomial
        (fiveNodeExternalAmbientSpectrum
          (orderedCompletionSpectrum hlam data hcard) lam)
        (fiveNodeExternalAmbientWeight
          (fiveNodeCompletionCoreRetraction hlam data hcard W)
          (fiveNodeCompletionExternalMass data W)) =
      threeStepWeightPolynomial lam W := by
  unfold threeStepWeightPolynomial generalMonicCoefficients
  have hgram :
      finiteMomentGram 3
          (fiveNodeExternalAmbientSpectrum
            (orderedCompletionSpectrum hlam data hcard) lam)
          (fiveNodeExternalAmbientWeight
            (fiveNodeCompletionCoreRetraction hlam data hcard W)
            (fiveNodeCompletionExternalMass data W)) =
        finiteMomentGram 3 lam W := by
    ext j k
    unfold finiteMomentGram
    simpa only [fiveNodeCompletionAmbientSpectrum_eq] using
      sum_fiveNodeExternalAmbientWeight_completion_mul
        hlam data hcard W hsum hmass
        (fun i ↦ lam i ^ ((j : ℕ) + (k : ℕ)))
  have htail :
      generalMonicMomentTail 3
          (fiveNodeExternalAmbientSpectrum
            (orderedCompletionSpectrum hlam data hcard) lam)
          (fiveNodeExternalAmbientWeight
            (fiveNodeCompletionCoreRetraction hlam data hcard W)
            (fiveNodeCompletionExternalMass data W)) =
        generalMonicMomentTail 3 lam W := by
    funext j
    unfold generalMonicMomentTail
    simpa only [fiveNodeCompletionAmbientSpectrum_eq] using
      sum_fiveNodeExternalAmbientWeight_completion_mul
        hlam data hcard W hsum hmass
        (fun i ↦ lam i ^ (3 + (j : ℕ)))
  rw [hgram, htail]

/-- The raw partner cubic in the duplicated external chart is likewise the
actual ambient raw partner cubic. -/
theorem threeStepWeightPolynomial_raw_fiveNodeCompletionExternalAmbient
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (W : ι → ℝ)
    (hsum : ∑ i, W i = 1)
    (hmass : faceMass data.completion W ≠ 0) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := fiveNodeCompletionCoreRetraction hlam data hcard W
    let E := fiveNodeCompletionExternalMass data W
    let lamA := fiveNodeExternalAmbientSpectrum mu lam
    let wA := fiveNodeExternalAmbientWeight w E
    threeStepWeightPolynomial lamA
        (threeStepUnnormalizedNextWeight lamA wA) =
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam W) := by
  dsimp only
  have hP := threeStepWeightPolynomial_fiveNodeCompletionExternalAmbient
    hlam data hcard W hsum hmass
  unfold threeStepWeightPolynomial generalMonicCoefficients
  have hgram :
      finiteMomentGram 3
          (fiveNodeExternalAmbientSpectrum
            (orderedCompletionSpectrum hlam data hcard) lam)
          (threeStepUnnormalizedNextWeight
            (fiveNodeExternalAmbientSpectrum
              (orderedCompletionSpectrum hlam data hcard) lam)
            (fiveNodeExternalAmbientWeight
              (fiveNodeCompletionCoreRetraction hlam data hcard W)
              (fiveNodeCompletionExternalMass data W))) =
        finiteMomentGram 3 lam
          (threeStepUnnormalizedNextWeight lam W) := by
    ext j k
    unfold finiteMomentGram threeStepUnnormalizedNextWeight
    rw [hP]
    simpa only [fiveNodeCompletionAmbientSpectrum_eq, mul_assoc] using
      sum_fiveNodeExternalAmbientWeight_completion_mul
        hlam data hcard W hsum hmass
        (fun i ↦ (threeStepWeightPolynomial lam W).eval (lam i) ^ 2 *
          lam i ^ ((j : ℕ) + (k : ℕ)))
  have htail :
      generalMonicMomentTail 3
          (fiveNodeExternalAmbientSpectrum
            (orderedCompletionSpectrum hlam data hcard) lam)
          (threeStepUnnormalizedNextWeight
            (fiveNodeExternalAmbientSpectrum
              (orderedCompletionSpectrum hlam data hcard) lam)
            (fiveNodeExternalAmbientWeight
              (fiveNodeCompletionCoreRetraction hlam data hcard W)
              (fiveNodeCompletionExternalMass data W))) =
        generalMonicMomentTail 3 lam
          (threeStepUnnormalizedNextWeight lam W) := by
    funext j
    unfold generalMonicMomentTail threeStepUnnormalizedNextWeight
    rw [hP]
    simpa only [fiveNodeCompletionAmbientSpectrum_eq, mul_assoc] using
      sum_fiveNodeExternalAmbientWeight_completion_mul
        hlam data hcard W hsum hmass
        (fun i ↦ (threeStepWeightPolynomial lam W).eval (lam i) ^ 2 *
          lam i ^ (3 + (j : ℕ)))
  rw [hgram, htail]

/-- The full finite-external returned core is the restriction of the actual
ambient unnormalized two-block return shape. -/
theorem fiveNodeExternalReturnedCoreShape_completion_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (W : ι → ℝ)
    (hsum : ∑ i, W i = 1)
    (hmass : faceMass data.completion W ≠ 0) :
    fiveNodeExternalReturnedCoreShape
        (orderedCompletionSpectrum hlam data hcard) lam
        (fiveNodeCompletionCoreRetraction hlam data hcard W)
        (fiveNodeCompletionExternalMass data W) =
      fun j ↦ threeStepUnnormalizedReturnShape lam W
        (orderedSpectralIndexEquiv lam hlam data.completion hcard j) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := fiveNodeCompletionCoreRetraction hlam data hcard W
  let E := fiveNodeCompletionExternalMass data W
  let lamA := fiveNodeExternalAmbientSpectrum mu lam
  let wA := fiveNodeExternalAmbientWeight w E
  have hP : threeStepWeightPolynomial lamA wA =
      threeStepWeightPolynomial lam W := by
    simpa [mu, w, E, lamA, wA] using
      threeStepWeightPolynomial_fiveNodeCompletionExternalAmbient
        hlam data hcard W hsum hmass
  have hQ : threeStepWeightPolynomial lamA
        (threeStepUnnormalizedNextWeight lamA wA) =
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam W) := by
    simpa [mu, w, E, lamA, wA] using
      threeStepWeightPolynomial_raw_fiveNodeCompletionExternalAmbient
        hlam data hcard W hsum hmass
  funext j
  unfold fiveNodeExternalReturnedCoreShape fiveNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  change wA (Sum.inl j) *
      ((threeStepWeightPolynomial lamA wA).eval (lamA (Sum.inl j)) *
        (threeStepWeightPolynomial lamA
          (threeStepUnnormalizedNextWeight lamA wA)).eval
            (lamA (Sum.inl j))) ^ 2 = _
  rw [hP, hQ]
  rw [show wA (Sum.inl j) =
      W (orderedSpectralIndexEquiv lam hlam data.completion hcard j) by
    simpa [wA, w, E] using
      fiveNodeExternalAmbientWeight_completion_inl
        hlam data hcard W hsum hmass j]
  rfl

/-! ## Actual completion-orbit specialization -/

/-- The completion face has positive mass at every finite time on a
persistent-support orbit. -/
theorem ThreeStepCompletionData.faceMass_even_spectralWeight_pos_of_nonzero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (n : ℕ) :
    0 < faceMass data.completion (spectralWeight (y (2 * n))) := by
  let e : Fin 5 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  have hj : (e 0 : ι) ∈ data.completion := (e 0).property
  have hpos : 0 < spectralWeight (y (2 * n)) (e 0) :=
    sq_pos_of_ne_zero (hnonzero (2 * n) (e 0))
  have hle : spectralWeight (y (2 * n)) (e 0) ≤
      ∑ i ∈ data.completion, spectralWeight (y (2 * n)) i :=
    Finset.single_le_sum
      (fun i _ ↦ sq_nonneg (y (2 * n) i)) hj
  exact hpos.trans_le hle

@[simp]
theorem fiveNodeCompletionCoreRetraction_even_spectralWeight
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (n : ℕ) :
    fiveNodeCompletionCoreRetraction hlam data hcard
        (spectralWeight (y (2 * n))) =
      orderedCompletionRetraction hlam data hcard n := by
  rfl

/-- The unnormalized one-block weight is the normalized map multiplied by
its energy. -/
theorem threeStepUnnormalizedNextWeight_eq_energy_mul_map
    {lam W : ι → ℝ}
    (hH : threeStepWeightEnergy lam W ≠ 0) :
    threeStepUnnormalizedNextWeight lam W = fun i ↦
      threeStepWeightEnergy lam W * threeStepWeightMap lam W i := by
  funext i
  unfold threeStepUnnormalizedNextWeight threeStepWeightMap
  rw [← threeStepWeightPolynomial_eval]
  field_simp [hH]

/-- Exact positive returned-core normalization for the actual completion
tail.  This discharges the algebraic `hscale` premise of the one-crossing
consumer. -/
theorem fiveNodeCompletion_externalReturnedCoreRescaled_eq_pos_mul_next
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      fiveNodeExternalReturnedCoreRescaled
          (orderedCompletionSpectrum hlam data hcard) lam
          (orderedCompletionRetraction hlam data hcard n) data.energy
          (fiveNodeCompletionExternalMass data
            (spectralWeight (y (2 * n)))) =
        fun j ↦ c * orderedCompletionRetraction hlam data hcard (n + 1) j := by
  let W : ι → ℝ := spectralWeight (y (2 * n))
  let Wodd : ι → ℝ := spectralWeight (y (2 * n + 1))
  let Wnext : ι → ℝ := spectralWeight (y (2 * (n + 1)))
  let H := threeStepWeightEnergy lam W
  let J := threeStepWeightEnergy lam (threeStepWeightMap lam W)
  let mnext := faceMass data.completion Wnext
  have hsum : ∑ i, W i = 1 := by
    simpa [W, spectralWeight] using
      isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have hmass : 0 < faceMass data.completion W := by
    simpa [W] using
      data.faceMass_even_spectralWeight_pos_of_nonzero
        hlam hnonzero hcard n
  have hmassNext : 0 < mnext := by
    simpa [mnext, Wnext, Nat.mul_add] using
      data.faceMass_even_spectralWeight_pos_of_nonzero
        hlam hnonzero hcard (n + 1)
  have hH : 0 < H := by
    simpa [H, W] using
      isThreeStepSpectralBlock_energy_pos (hblock (2 * n))
  have hmap : threeStepWeightMap lam W = Wodd := by
    simpa [W, Wodd] using
      (spectralWeight_eq_threeStepWeightMap (hblock (2 * n))).symm
  have hJ : 0 < J := by
    dsimp [J]
    rw [hmap]
    simpa [Wodd, Nat.add_assoc] using
      isThreeStepSpectralBlock_energy_pos (hblock (2 * n + 1))
  have hdetMap :
      (finiteMomentGram 3 lam (threeStepWeightMap lam W)).det ≠ 0 := by
    rw [hmap]
    exact (isThreeStepSpectralBlock_gram_posDef
      (hblock (2 * n + 1))).det_pos.ne'
  have hraw : threeStepUnnormalizedNextWeight lam W = fun i ↦
      H * threeStepWeightMap lam W i := by
    simpa [H] using
      threeStepUnnormalizedNextWeight_eq_energy_mul_map hH.ne'
  have hmatrix :
      finiteMomentGram 3 lam (fun i ↦ H * Wodd i) =
        H • finiteMomentGram 3 lam Wodd := by
    ext j k
    simp only [finiteMomentGram, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdetOdd : (finiteMomentGram 3 lam Wodd).det ≠ 0 :=
    (isThreeStepSpectralBlock_gram_posDef
      (hblock (2 * n + 1))).det_pos.ne'
  have hdetRaw :
      (finiteMomentGram 3 lam
        (threeStepUnnormalizedNextWeight lam W)).det ≠ 0 := by
    rw [hraw, hmap, hmatrix, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hH.ne') hdetOdd
  have hshape := threeStepUnnormalizedReturnShape_eq_energy_mul_return
    hH.ne' hdetMap hdetRaw hJ.ne'
  have hreturn : threeStepWeightReturn lam W = Wnext := by
    symm
    simpa [W, Wnext, Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_weight_return hblock (2 * n)
  have hcoreShape := fiveNodeExternalReturnedCoreShape_completion_eq
    hlam data hcard W hsum hmass.ne'
  have hnextCore (j : Fin 5) :
      Wnext (orderedSpectralIndexEquiv
          lam hlam data.completion hcard j) =
        mnext * orderedCompletionRetraction
          hlam data hcard (n + 1) j := by
    let e : Fin 5 ≃ {i // i ∈ data.completion} :=
      orderedSpectralIndexEquiv lam hlam data.completion hcard
    have hj : (e j : ι) ∈ data.completion := (e j).property
    have hm : faceMass data.completion Wnext ≠ 0 := by
      simpa [mnext] using hmassNext.ne'
    change Wnext (e j) = faceMass data.completion Wnext * faceRetraction
      data.completion Wnext (e j)
    rw [faceRetraction, if_pos hj]
    field_simp [hm]
  let c := (data.energy ^ 2)⁻¹ * (H * J) * mnext
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos
      (mul_pos (inv_pos.mpr (sq_pos_of_pos data.energy_pos))
        (mul_pos hH hJ)) hmassNext
  refine ⟨c, hc, ?_⟩
  funext j
  unfold fiveNodeExternalReturnedCoreRescaled
  rw [show fiveNodeExternalReturnedCoreShape
        (orderedCompletionSpectrum hlam data hcard) lam
        (orderedCompletionRetraction hlam data hcard n)
        (fiveNodeCompletionExternalMass data W) j =
      threeStepUnnormalizedReturnShape lam W
        (orderedSpectralIndexEquiv
          lam hlam data.completion hcard j) by
    simpa [W] using congrFun hcoreShape j]
  rw [hshape, hreturn]
  change (data.energy ^ 2)⁻¹ *
      (H * J * Wnext (orderedSpectralIndexEquiv
        lam hlam data.completion hcard j)) =
    c * orderedCompletionRetraction hlam data hcard (n + 1) j
  rw [hnextCore]
  dsimp [c]
  ring

end

end ProofProject
