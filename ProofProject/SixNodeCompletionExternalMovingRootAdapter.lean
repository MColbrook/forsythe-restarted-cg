module

public import ProofProject.SixNodeExternalMovingRootFiniteMassBarrier
public import ProofProject.SixNodeCompletionPseudoOrbitRecurrence
public import ProofProject.SixNodeCompletionRootRecovery
public import ProofProject.ThreeStepCompletionRetractionPositive
public import ProofProject.ThreeStepCompletionReindexDynamics
public import ProofProject.FiveNodeExternalReturnSignTransport

@[expose] public section


/-!
# Exact external-mass representation of a six-node completion tail

The finite-external-mass return is written on `Sum (Fin 6) ι`, whereas a
completion orbit is indexed by `ι`.  We keep a zero external copy of every
completion index.  This avoids choosing an equivalence with the complement
of the completion and is harmless: all moment sums are exactly the original
ambient moment sums.

The main identities below show that the returned six-node core chart is a
positive common multiple of the next ordered completion retraction.  Thus
its moving-root affine normal is exactly the next incoming normal selected
by a pseudo-orbit factor package.  No exact return identity for the
retracted core is asserted.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable { ι : Type*} [Fintype ι] [DecidableEq ι]

/-- External squared-mass coordinates obtained by retaining precisely the
mass outside the limiting completion.  Completion indices have a duplicate
external coordinate, but it is identically zero. -/
def sixNodeCompletionExternalMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (n : ℕ) : ι → ℝ :=
  fun i ↦ if i ∈ data.completion then 0 else spectralWeight (y (2 * n)) i

@[simp]
theorem sum_sixNodeCompletionExternalMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (n : ℕ) :
    ∑ i, sixNodeCompletionExternalMass data n i =
      weightOutsideMass data.completion (spectralWeight (y (2 * n))) := by
  simp only [sixNodeCompletionExternalMass, weightOutsideMass]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ data.completion <;> simp [hi]

private theorem faceMass_spectralWeight_pos
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) :
    0 < faceMass data.completion (spectralWeight (y (2 * n))) := by
  let e : Fin 6 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let W : ι → ℝ := spectralWeight (y (2 * n))
  have hWnonneg (i : ι) : 0 ≤ W i := by
    change 0 ≤ y (2 * n) i ^ 2
    exact sq_nonneg _
  have hWpos : 0 < W (e 0) := by
    simp only [W, spectralWeight]
    exact sq_pos_of_ne_zero (hnonzero (2 * n) (e 0))
  have hle : W (e 0) ≤ ∑ i ∈ data.completion, W i :=
    Finset.single_le_sum (fun i _ ↦ hWnonneg i) (e 0).property
  exact hWpos.trans_le hle

/-- The finite external insertion associated with a completion tail is an
exact reindexing of the original ambient squared weight, at the level of
every scalar spectral moment. -/
theorem sum_sixNodeExternalAmbientWeight_completion_mul
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) (g : ℝ → ℝ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    ∑ x : Sum (Fin 6) ι,
        sixNodeExternalAmbientWeight w E x *
          g (sixNodeExternalAmbientSpectrum mu lam x) =
      ∑ i : ι, spectralWeight (y (2 * n)) i * g (lam i) := by
  dsimp only
  let e : Fin 6 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let W : ι → ℝ := spectralWeight (y (2 * n))
  let m : ℝ := faceMass data.completion W
  let E : ι → ℝ := sixNodeCompletionExternalMass data n
  have hWsum : ∑ i, W i = 1 := by
    simpa [W, spectralWeight] using
      isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have hmpos : 0 < m := by
    simpa [m, W] using
      faceMass_spectralWeight_pos hlam hblock hnonzero data hcard n
  have hsumE : ∑ i, E i = weightOutsideMass data.completion W := by
    simpa [E, W] using sum_sixNodeCompletionExternalMass data n
  have hmE : m + ∑ i, E i = 1 := by
    rw [hsumE]
    simpa [m, W, weightOutsideMass, hWsum] using
      faceMass_add_outsideMass data.completion W
  have hscale : 1 - ∑ i, E i = m := by linarith
  have hcorePoint (j : Fin 6) :
      (1 - ∑ i, E i) *
          orderedCompletionRetraction hlam data hcard n j = W (e j) := by
    rw [hscale]
    change m * faceRetraction data.completion W (e j) = W (e j)
    rw [faceRetraction, if_pos (e j).property]
    rw [show faceMass data.completion W = m by rfl]
    field_simp [hmpos.ne']
  have hcoreSum :
      ∑ j : Fin 6,
          ((1 - ∑ i, E i) *
              orderedCompletionRetraction hlam data hcard n j) *
            g (orderedCompletionSpectrum hlam data hcard j) =
        ∑ i ∈ data.completion, W i * g (lam i) := by
    calc
      _ = ∑ j : Fin 6, W (e j) * g (lam (e j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hcorePoint]
        rfl
      _ = ∑ i : {i // i ∈ data.completion}, W i * g (lam i) := by
        exact Equiv.sum_comp e (fun i : {i // i ∈ data.completion} ↦
          W i * g (lam i))
      _ = ∑ i ∈ data.completion, W i * g (lam i) :=
        Finset.sum_coe_sort data.completion (fun i ↦ W i * g (lam i))
  have hexternalSum :
      ∑ i : ι, E i * g (lam i) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ data.completion),
          W i * g (lam i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ data.completion <;>
      simp [E, sixNodeCompletionExternalMass, W, hi]
  rw [Fintype.sum_sum_type]
  change
    (∑ j : Fin 6,
      ((1 - ∑ i, E i) * orderedCompletionRetraction hlam data hcard n j) *
        g (orderedCompletionSpectrum hlam data hcard j)) +
      ∑ i : ι, E i * g (lam i) = ∑ i : ι, W i * g (lam i)
  rw [hcoreSum, hexternalSum]
  simpa using
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ i ∈ data.completion) (fun i ↦ W i * g (lam i)))

/-- Equality of every finite moment Gram matrix under the preceding exact
completion/external reindexing. -/
theorem finiteMomentGram_sixNodeCompletionExternal_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n r : ℕ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    finiteMomentGram r (sixNodeExternalAmbientSpectrum mu lam)
        (sixNodeExternalAmbientWeight w E) =
      finiteMomentGram r lam (spectralWeight (y (2 * n))) := by
  dsimp only
  ext j k
  unfold finiteMomentGram
  exact sum_sixNodeExternalAmbientWeight_completion_mul
    hlam hblock hnonzero data hcard n
      (fun t ↦ t ^ ((j : ℕ) + (k : ℕ)))

/-- Equality of the corresponding monic moment tails. -/
theorem generalMonicMomentTail_sixNodeCompletionExternal_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n r : ℕ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    generalMonicMomentTail r (sixNodeExternalAmbientSpectrum mu lam)
        (sixNodeExternalAmbientWeight w E) =
      generalMonicMomentTail r lam (spectralWeight (y (2 * n))) := by
  dsimp only
  funext j
  unfold generalMonicMomentTail
  exact sum_sixNodeExternalAmbientWeight_completion_mul
    hlam hblock hnonzero data hcard n (fun t ↦ t ^ (r + (j : ℕ)))

/-- The first cubic of the finite-external representation is exactly the
ambient orbit cubic. -/
theorem threeStepWeightPolynomial_sixNodeCompletionExternal_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    threeStepWeightPolynomial (sixNodeExternalAmbientSpectrum mu lam)
        (sixNodeExternalAmbientWeight w E) =
      threeStepWeightPolynomial lam (spectralWeight (y (2 * n))) := by
  dsimp only
  unfold threeStepWeightPolynomial generalMonicCoefficients
  rw [finiteMomentGram_sixNodeCompletionExternal_eq
      hlam hblock hnonzero data hcard n 3,
    generalMonicMomentTail_sixNodeCompletionExternal_eq
      hlam hblock hnonzero data hcard n 3]

/-- After the first cubic update, the represented ambient weight still has
exactly the same scalar spectral moments as the original ambient update. -/
theorem sum_threeStepUnnormalizedNextWeight_sixNodeCompletionExternal_mul
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) (g : ℝ → ℝ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    let lamA := sixNodeExternalAmbientSpectrum mu lam
    let wA := sixNodeExternalAmbientWeight w E
    ∑ x, threeStepUnnormalizedNextWeight lamA wA x * g (lamA x) =
      ∑ i, threeStepUnnormalizedNextWeight lam
        (spectralWeight (y (2 * n))) i * g (lam i) := by
  dsimp only
  have hP := threeStepWeightPolynomial_sixNodeCompletionExternal_eq
    hlam hblock hnonzero data hcard n
  change
    (∑ x,
      (sixNodeExternalAmbientWeight
          (orderedCompletionRetraction hlam data hcard n)
          (sixNodeCompletionExternalMass data n) x *
        (threeStepWeightPolynomial
          (sixNodeExternalAmbientSpectrum
            (orderedCompletionSpectrum hlam data hcard) lam)
          (sixNodeExternalAmbientWeight
            (orderedCompletionRetraction hlam data hcard n)
            (sixNodeCompletionExternalMass data n))).eval
              (sixNodeExternalAmbientSpectrum
                (orderedCompletionSpectrum hlam data hcard) lam x) ^ 2) *
        g (sixNodeExternalAmbientSpectrum
          (orderedCompletionSpectrum hlam data hcard) lam x)) =
      ∑ i,
        (spectralWeight (y (2 * n)) i *
          (threeStepWeightPolynomial lam
            (spectralWeight (y (2 * n)))).eval (lam i) ^ 2) * g (lam i)
  rw [hP]
  simpa only [mul_assoc] using
    sum_sixNodeExternalAmbientWeight_completion_mul
      hlam hblock hnonzero data hcard n
        (fun t ↦
          (threeStepWeightPolynomial lam
            (spectralWeight (y (2 * n)))).eval t ^ 2 * g t)

/-- Equality of the raw-next moment Gram matrices. -/
theorem finiteMomentGram_raw_sixNodeCompletionExternal_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n r : ℕ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    let lamA := sixNodeExternalAmbientSpectrum mu lam
    let wA := sixNodeExternalAmbientWeight w E
    finiteMomentGram r lamA (threeStepUnnormalizedNextWeight lamA wA) =
      finiteMomentGram r lam
        (threeStepUnnormalizedNextWeight lam
          (spectralWeight (y (2 * n)))) := by
  dsimp only
  ext j k
  unfold finiteMomentGram
  exact sum_threeStepUnnormalizedNextWeight_sixNodeCompletionExternal_mul
    hlam hblock hnonzero data hcard n
      (fun t ↦ t ^ ((j : ℕ) + (k : ℕ)))

/-- Equality of the raw-next monic moment tails. -/
theorem generalMonicMomentTail_raw_sixNodeCompletionExternal_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n r : ℕ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    let lamA := sixNodeExternalAmbientSpectrum mu lam
    let wA := sixNodeExternalAmbientWeight w E
    generalMonicMomentTail r lamA
        (threeStepUnnormalizedNextWeight lamA wA) =
      generalMonicMomentTail r lam
        (threeStepUnnormalizedNextWeight lam
          (spectralWeight (y (2 * n)))) := by
  dsimp only
  funext j
  unfold generalMonicMomentTail
  exact sum_threeStepUnnormalizedNextWeight_sixNodeCompletionExternal_mul
    hlam hblock hnonzero data hcard n (fun t ↦ t ^ (r + (j : ℕ)))

/-- The partner cubic of the represented ambient weight is also exactly the
partner cubic of the original ambient weight. -/
theorem threeStepWeightPolynomial_raw_sixNodeCompletionExternal_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard n
    let E := sixNodeCompletionExternalMass data n
    let lamA := sixNodeExternalAmbientSpectrum mu lam
    let wA := sixNodeExternalAmbientWeight w E
    threeStepWeightPolynomial lamA
        (threeStepUnnormalizedNextWeight lamA wA) =
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam
          (spectralWeight (y (2 * n)))) := by
  dsimp only
  unfold threeStepWeightPolynomial generalMonicCoefficients
  rw [finiteMomentGram_raw_sixNodeCompletionExternal_eq
      hlam hblock hnonzero data hcard n 3,
    generalMonicMomentTail_raw_sixNodeCompletionExternal_eq
      hlam hblock hnonzero data hcard n 3]

/-- On every ordered completion node, the finite-external ambient weight is
the original ambient squared weight. -/
theorem sixNodeExternalAmbientWeight_completion_inl
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) (j : Fin 6) :
    sixNodeExternalAmbientWeight
        (orderedCompletionRetraction hlam data hcard n)
        (sixNodeCompletionExternalMass data n) (Sum.inl j) =
      spectralWeight (y (2 * n))
        (orderedSpectralIndexEquiv lam hlam data.completion hcard j) := by
  let W : ι → ℝ := spectralWeight (y (2 * n))
  let E : ι → ℝ := sixNodeCompletionExternalMass data n
  let m : ℝ := faceMass data.completion W
  let e : Fin 6 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  have hWsum : ∑ i, W i = 1 := by
    simpa [W, spectralWeight] using
      isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have hmpos : 0 < m := by
    simpa [m, W] using
      faceMass_spectralWeight_pos hlam hblock hnonzero data hcard n
  have hsumE : ∑ i, E i = weightOutsideMass data.completion W := by
    simpa [E, W] using sum_sixNodeCompletionExternalMass data n
  have hmE : m + ∑ i, E i = 1 := by
    rw [hsumE]
    simpa [m, W, weightOutsideMass, hWsum] using
      faceMass_add_outsideMass data.completion W
  change (1 - ∑ i, E i) *
      faceRetraction data.completion W (e j) = W (e j)
  rw [faceRetraction, if_pos (e j).property]
  rw [show faceMass data.completion W = m by rfl]
  have hscale : 1 - ∑ i, E i = m := by linarith
  rw [hscale]
  field_simp [hmpos.ne']

/-- Before the irrelevant common normalization, the returned core of the
finite-external representation is exactly the restriction of the original
ambient unnormalised two-block return. -/
theorem sixNodeExternalReturnedCoreShape_completion_eq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) :
    sixNodeExternalReturnedCoreShape
        (orderedCompletionSpectrum hlam data hcard) lam
        (orderedCompletionRetraction hlam data hcard n)
        (sixNodeCompletionExternalMass data n) =
      fun j ↦ threeStepUnnormalizedReturnShape lam
        (spectralWeight (y (2 * n)))
          (orderedSpectralIndexEquiv lam hlam data.completion hcard j) := by
  funext j
  unfold sixNodeExternalReturnedCoreShape sixNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  rw [threeStepWeightPolynomial_sixNodeCompletionExternal_eq
      hlam hblock hnonzero data hcard n,
    threeStepWeightPolynomial_raw_sixNodeCompletionExternal_eq
      hlam hblock hnonzero data hcard n,
    sixNodeExternalAmbientWeight_completion_inl
      hlam hblock hnonzero data hcard n j]
  rfl

private theorem finiteMomentGram_const_mul_eq_smul
    {J : Type*} [Fintype J]
    (r : ℕ) (nu v : J → ℝ) (c : ℝ) :
    finiteMomentGram r nu (fun i ↦ c * v i) =
      c • finiteMomentGram r nu v := by
  ext j k
  unfold finiteMomentGram
  change (∑ i, c * v i * nu i ^ ((j : ℕ) + (k : ℕ))) =
    c * ∑ i, v i * nu i ^ ((j : ℕ) + (k : ℕ))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem finiteMomentGram_const_mul_det_ne_zero
    {J : Type*} [Fintype J]
    {r : ℕ} {nu v : J → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hdet : (finiteMomentGram r nu v).det ≠ 0) :
    (finiteMomentGram r nu (fun i ↦ c * v i)).det ≠ 0 := by
  rw [finiteMomentGram_const_mul_eq_smul, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hdet

/-- The positive scalar relating the normalized finite-external returned
core chart to the next ordered completion retraction. -/
def sixNodeCompletionExternalReturnScale
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) : ℝ :=
  (threeStepEnergy lam (y (2 * n)) *
      threeStepEnergy lam (y (2 * n + 1)) *
      faceMass data.completion (spectralWeight (y (2 * (n + 1))))) /
    threeStepWeightEnergy
      (orderedCompletionSpectrum hlam data hcard)
      (orderedCompletionRetraction hlam data hcard n) ^ 2

/-- The returned core chart of the finite-external insertion is a
displayed positive common multiple of the next ordered completion
retraction. This is the exact cross-time bridge; it does not identify the
next retraction with the exact return of the current retraction. -/
theorem sixNodeExternalReturnedCoreChart_completion_eq_scale_next
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) :
    sixNodeExternalReturnedCoreChart
        (orderedCompletionSpectrum hlam data hcard) lam
        (orderedCompletionRetraction hlam data hcard n)
        (sixNodeCompletionExternalMass data n) =
      fun j ↦ sixNodeCompletionExternalReturnScale hlam data hcard n *
        orderedCompletionRetraction hlam data hcard (n + 1) j := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let W : ι → ℝ := spectralWeight (y (2 * n))
  let Wmid : ι → ℝ := spectralWeight (y (2 * n + 1))
  let Wnext : ι → ℝ := spectralWeight (y (2 * (n + 1)))
  let H : ℝ := threeStepWeightEnergy lam W
  let J : ℝ := threeStepWeightEnergy lam Wmid
  let Hcore : ℝ := threeStepWeightEnergy mu
    (orderedCompletionRetraction hlam data hcard n)
  let mNext : ℝ := faceMass data.completion Wnext
  let e : Fin 6 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  have hHpos : 0 < H := by
    simpa [H, W] using isThreeStepSpectralBlock_energy_pos (hblock (2 * n))
  have hJpos : 0 < J := by
    simpa [J, Wmid] using
      isThreeStepSpectralBlock_energy_pos (hblock (2 * n + 1))
  have hmap : threeStepWeightMap lam W = Wmid := by
    simpa [W, Wmid] using
      (spectralWeight_eq_threeStepWeightMap (hblock (2 * n))).symm
  have hdetMap : (finiteMomentGram 3 lam
      (threeStepWeightMap lam W)).det ≠ 0 := by
    rw [hmap]
    exact (isThreeStepSpectralBlock_gram_posDef
      (hblock (2 * n + 1))).det_pos.ne'
  have hraw : threeStepUnnormalizedNextWeight lam W =
      fun i ↦ H * threeStepWeightMap lam W i := by
    funext i
    unfold threeStepUnnormalizedNextWeight threeStepWeightMap
    rw [← threeStepWeightPolynomial_eval]
    change W i * (threeStepWeightPolynomial lam W).eval (lam i) ^ 2 =
      H * (W i * (threeStepWeightPolynomial lam W).eval (lam i) ^ 2 / H)
    field_simp [hHpos.ne']
  have hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam W)).det ≠ 0 := by
    rw [hraw]
    exact finiteMomentGram_const_mul_det_ne_zero hHpos.ne' hdetMap
  have hreturn : threeStepWeightReturn lam W = Wnext := by
    have h := (threeStepOrbit_weight_return hblock (2 * n)).symm
    simpa [W, Wnext, Nat.mul_add, Nat.add_assoc] using h
  have hshape := threeStepUnnormalizedReturnShape_eq_energy_mul_return
    hHpos.ne' hdetMap hdetRaw (by simpa [hmap, J] using hJpos.ne')
  have hshape' : threeStepUnnormalizedReturnShape lam W =
      fun i ↦ (H * J) * Wnext i := by
    rw [hshape, hreturn]
    simp only [H, J, hmap]
  have hmNextPos : 0 < mNext := by
    simpa [mNext, Wnext] using
      faceMass_spectralWeight_pos hlam hblock hnonzero data hcard (n + 1)
  have hnextPoint (j : Fin 6) : Wnext (e j) =
      mNext * orderedCompletionRetraction hlam data hcard (n + 1) j := by
    change Wnext (e j) =
      mNext * faceRetraction data.completion Wnext (e j)
    rw [faceRetraction, if_pos (e j).property]
    rw [show faceMass data.completion Wnext = mNext by rfl]
    field_simp [hmNextPos.ne']
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwpos (j : Fin 6) :
      0 < orderedCompletionRetraction hlam data hcard n j := by
    apply data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k i ↦ ?_) hcard n j
    exact pow_ne_zero 2 (hnonzero k i)
  have hHcorePos : 0 < Hcore := by
    exact sixNode_threeStepWeightEnergy_pos_of_positive hmu hwpos
  rw [show sixNodeExternalReturnedCoreChart
        (orderedCompletionSpectrum hlam data hcard) lam
        (orderedCompletionRetraction hlam data hcard n)
        (sixNodeCompletionExternalMass data n) =
      fun j ↦ sixNodeExternalReturnedCoreShape
          (orderedCompletionSpectrum hlam data hcard) lam
          (orderedCompletionRetraction hlam data hcard n)
          (sixNodeCompletionExternalMass data n) j / Hcore ^ 2 by rfl]
  rw [sixNodeExternalReturnedCoreShape_completion_eq
    hlam hblock hnonzero data hcard n]
  funext j
  rw [hshape']
  change H * J * Wnext (e j) / Hcore ^ 2 =
    sixNodeCompletionExternalReturnScale hlam data hcard n *
      orderedCompletionRetraction hlam data hcard (n + 1) j
  rw [hnextPoint]
  have hscaleDef : sixNodeCompletionExternalReturnScale hlam data hcard n =
      (H * J * mNext) / Hcore ^ 2 := by
    simp [sixNodeCompletionExternalReturnScale, H, J, Hcore, mNext,
      mu, W, Wmid, Wnext]
  rw [hscaleDef]
  ring

/-- The displayed cross-time scale is strictly positive. -/
theorem sixNodeCompletionExternalReturnScale_pos
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (n : ℕ) :
    0 < sixNodeCompletionExternalReturnScale hlam data hcard n := by
  have hH := isThreeStepSpectralBlock_energy_pos (hblock (2 * n))
  have hJ := isThreeStepSpectralBlock_energy_pos (hblock (2 * n + 1))
  have hm := faceMass_spectralWeight_pos
    hlam hblock hnonzero data hcard (n + 1)
  have hmu : Function.Injective
      (orderedCompletionSpectrum hlam data hcard) :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwpos (j : Fin 6) :
      0 < orderedCompletionRetraction hlam data hcard n j := by
    apply data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k i ↦ ?_) hcard n j
    exact pow_ne_zero 2 (hnonzero k i)
  have hHcore := sixNode_threeStepWeightEnergy_pos_of_positive hmu hwpos
  unfold sixNodeCompletionExternalReturnScale
  exact div_pos (mul_pos (mul_pos hH hJ) hm) (sq_pos_of_pos hHcore)

/-- The recovered monic quadratic, like the affine normal, is invariant
under a positive common scaling of a positive six-node weight. -/
theorem sixNodeExplicitRecoveredQuadratic_const_mul_of_positive
    {mu w : Fin 6 → ℝ} {c : ℝ}
    (hmu : Function.Injective mu) (hw : ∀ i, 0 < w i) (hc : 0 < c) :
    sixNodeExplicitRecoveredQuadratic mu (fun i ↦ c * w i) =
      sixNodeExplicitRecoveredQuadratic mu w := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hmu hw
  have hscaledPos (i : Fin 6) : 0 < c * w i := mul_pos hc (hw i)
  have hdetScaled :=
    sixNode_finiteMomentGram_three_det_ne_zero hmu hscaledPos
  have hH := sixNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hEval (t : ℝ) := threeStepWeightEval_const_mul
    (lam := mu) (w := w) (c := c) (t := t)
      hc.ne' hdet hdetScaled
  have hEnergy := threeStepWeightEnergy_const_mul
    (lam := mu) (w := w) (c := c) hc.ne' hdet hdetScaled
  unfold sixNodeExplicitRecoveredQuadratic
  congr 1
  funext j
  unfold sixNodeRecoveredNodalValue
  rw [hEval, hEnergy]
  field_simp [hc.ne', hH.ne', sixNode_nodalWeight_ne_zero hmu]

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam completion hcard)
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

/-- The moving-lower-root normal of the finite-external return is
exactly the next incoming normal of the shifted completion factor package.
The endpoint coordinate supplied to the joint map is immaterial. -/
theorem externalReturnedMovingLowerNormalJoint_eq_nextIncoming
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingLowerNormalJoint
        (orderedCompletionSpectrum hlam completion hcard) lam
        ((orderedCompletionRetraction hlam completion hcard (N + n), t),
          sixNodeCompletionExternalMass completion (N + n)) =
      factorData.lowerIncomingNormal (n + 1) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let m : ℕ := N + n
  let c : ℝ := sixNodeCompletionExternalReturnScale
    hlam completion hcard m
  let wNext : Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard (m + 1)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hc : 0 < c := by
    exact sixNodeCompletionExternalReturnScale_pos
      hlam hblock hnonzero completion hcard m
  have hwNext (j : Fin 6) : 0 < wNext j := by
    dsimp only [wNext]
    apply completion.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k i ↦ ?_) hcard (m + 1) j
    exact pow_ne_zero 2 (hnonzero k i)
  have hchart :
      sixNodeExternalReturnedCoreJointChart
          mu lam
          ((orderedCompletionRetraction hlam completion hcard m, t),
            sixNodeCompletionExternalMass completion m) =
        fun j ↦ c * wNext j := by
    simpa [sixNodeExternalReturnedCoreJointChart, mu, m, c, wNext] using
      sixNodeExternalReturnedCoreChart_completion_eq_scale_next
        hlam hblock hnonzero completion hcard m
  have hKscale : sixNodeExplicitRecoveredQuadratic mu
        (fun j ↦ c * wNext j) =
      sixNodeExplicitRecoveredQuadratic mu wNext :=
    sixNodeExplicitRecoveredQuadratic_const_mul_of_positive hmu hwNext hc
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hmu hwNext
  have hscaledPos (j : Fin 6) : 0 < c * wNext j := mul_pos hc (hwNext j)
  have hdetScaled :=
    sixNode_finiteMomentGram_three_det_ne_zero hmu hscaledPos
  have hH := sixNode_threeStepWeightEnergy_pos_of_positive hmu hwNext
  have hUscale : sixNodeExplicitFactorNormal mu (fun j ↦ c * wNext j) =
      sixNodeExplicitFactorNormal mu wNext :=
    sixNodeExplicitFactorNormal_const_mul
      hmu hc.ne' hdet hdetScaled hH.ne'
  have hKfactor : sixNodeExplicitRecoveredQuadratic mu wNext =
      (Polynomial.X - Polynomial.C (rho (n + 1))) *
        (Polynomial.X - Polynomial.C (sigma (n + 1))) := by
    simpa [mu, wNext, m, Nat.add_assoc] using
      factorData.explicitRecoveredQuadratic_factorization hmu (n + 1)
  have hroot :
      sixNodeExternalReturnedLowerRootJoint mu lam
          ((orderedCompletionRetraction hlam completion hcard m, t),
            sixNodeCompletionExternalMass completion m) = rho (n + 1) := by
    unfold sixNodeExternalReturnedLowerRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hchart]
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic mu
          (fun j ↦ c * wNext j)).coeff 0 = _
      rw [hKscale, hKfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic mu
          (fun j ↦ c * wNext j)).coeff 1 = _
      rw [hKscale, hKfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (factorData.root0 (n + 1)).2.1.2.trans
        ((orderedCompletionSpectrum_strictMono
          hlam completion hcard (by decide)).trans
            (factorData.root0 (n + 1)).2.2.1)
  have hphase0 : IsSixNodeCanonicalFactorPhase mu wNext
      (factorData.block (n + 1)).phase0 := by
    simpa [mu, wNext, m, Nat.add_assoc] using
      (factorData.block (n + 1)).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase mu
      (threeStepWeightMap mu wNext) (factorData.block (n + 1)).phase1 := by
    simpa [mu, wNext, m, Nat.add_assoc, sixNodeCanonicalWeightOrbit] using
      (factorData.block (n + 1)).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal mu wNext =
      (factorData.block (n + 1)).normal0 :=
    sixNodeExplicitFactorNormal_eq hmu hphase0 hphase1
      (factorData.block (n + 1)).chain.1
  unfold sixNodeExternalReturnedMovingLowerNormalJoint
  change (sixNodeExplicitFactorNormal mu
      (sixNodeExternalReturnedCoreJointChart mu lam
        ((orderedCompletionRetraction hlam completion hcard m, t),
          sixNodeCompletionExternalMass completion m))).eval
      (sixNodeExternalReturnedLowerRootJoint mu lam
        ((orderedCompletionRetraction hlam completion hcard m, t),
          sixNodeCompletionExternalMass completion m)) = _
  rw [hroot, hchart, hUscale, hnormal]
  rfl

/-- Upper-root counterpart of
`externalReturnedMovingLowerNormalJoint_eq_nextIncoming`. -/
theorem externalReturnedMovingUpperNormalJoint_eq_nextIncoming
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingUpperNormalJoint
        (orderedCompletionSpectrum hlam completion hcard) lam
        ((orderedCompletionRetraction hlam completion hcard (N + n), t),
          sixNodeCompletionExternalMass completion (N + n)) =
      factorData.upperIncomingNormal (n + 1) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let m : ℕ := N + n
  let c : ℝ := sixNodeCompletionExternalReturnScale
    hlam completion hcard m
  let wNext : Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard (m + 1)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hc : 0 < c := sixNodeCompletionExternalReturnScale_pos
    hlam hblock hnonzero completion hcard m
  have hwNext (j : Fin 6) : 0 < wNext j := by
    dsimp only [wNext]
    apply completion.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k i ↦ ?_) hcard (m + 1) j
    exact pow_ne_zero 2 (hnonzero k i)
  have hchart :
      sixNodeExternalReturnedCoreJointChart
          mu lam
          ((orderedCompletionRetraction hlam completion hcard m, t),
            sixNodeCompletionExternalMass completion m) =
        fun j ↦ c * wNext j := by
    simpa [sixNodeExternalReturnedCoreJointChart, mu, m, c, wNext] using
      sixNodeExternalReturnedCoreChart_completion_eq_scale_next
        hlam hblock hnonzero completion hcard m
  have hKscale : sixNodeExplicitRecoveredQuadratic mu
        (fun j ↦ c * wNext j) =
      sixNodeExplicitRecoveredQuadratic mu wNext :=
    sixNodeExplicitRecoveredQuadratic_const_mul_of_positive hmu hwNext hc
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hmu hwNext
  have hscaledPos (j : Fin 6) : 0 < c * wNext j := mul_pos hc (hwNext j)
  have hdetScaled :=
    sixNode_finiteMomentGram_three_det_ne_zero hmu hscaledPos
  have hH := sixNode_threeStepWeightEnergy_pos_of_positive hmu hwNext
  have hUscale : sixNodeExplicitFactorNormal mu (fun j ↦ c * wNext j) =
      sixNodeExplicitFactorNormal mu wNext :=
    sixNodeExplicitFactorNormal_const_mul
      hmu hc.ne' hdet hdetScaled hH.ne'
  have hKfactor : sixNodeExplicitRecoveredQuadratic mu wNext =
      (Polynomial.X - Polynomial.C (rho (n + 1))) *
        (Polynomial.X - Polynomial.C (sigma (n + 1))) := by
    simpa [mu, wNext, m, Nat.add_assoc] using
      factorData.explicitRecoveredQuadratic_factorization hmu (n + 1)
  have hroot :
      sixNodeExternalReturnedUpperRootJoint mu lam
          ((orderedCompletionRetraction hlam completion hcard m, t),
            sixNodeCompletionExternalMass completion m) = sigma (n + 1) := by
    unfold sixNodeExternalReturnedUpperRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hchart]
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic mu
          (fun j ↦ c * wNext j)).coeff 0 = _
      rw [hKscale, hKfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic mu
          (fun j ↦ c * wNext j)).coeff 1 = _
      rw [hKscale, hKfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (factorData.root0 (n + 1)).2.1.2.trans
        ((orderedCompletionSpectrum_strictMono
          hlam completion hcard (by decide)).trans
            (factorData.root0 (n + 1)).2.2.1)
  have hphase0 : IsSixNodeCanonicalFactorPhase mu wNext
      (factorData.block (n + 1)).phase0 := by
    simpa [mu, wNext, m, Nat.add_assoc] using
      (factorData.block (n + 1)).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase mu
      (threeStepWeightMap mu wNext) (factorData.block (n + 1)).phase1 := by
    simpa [mu, wNext, m, Nat.add_assoc, sixNodeCanonicalWeightOrbit] using
      (factorData.block (n + 1)).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal mu wNext =
      (factorData.block (n + 1)).normal0 :=
    sixNodeExplicitFactorNormal_eq hmu hphase0 hphase1
      (factorData.block (n + 1)).chain.1
  unfold sixNodeExternalReturnedMovingUpperNormalJoint
  change (sixNodeExplicitFactorNormal mu
      (sixNodeExternalReturnedCoreJointChart mu lam
        ((orderedCompletionRetraction hlam completion hcard m, t),
          sixNodeCompletionExternalMass completion m))).eval
      (sixNodeExternalReturnedUpperRootJoint mu lam
        ((orderedCompletionRetraction hlam completion hcard m, t),
          sixNodeCompletionExternalMass completion m)) = _
  rw [hroot, hchart, hUscale, hnormal]
  rfl

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
