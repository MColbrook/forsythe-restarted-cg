module

public import ProofProject.ThreeStepCompletionData
public import ProofProject.ThreeStepNeutralMassQuadratic
public import ProofProject.FiniteGeometric

@[expose] public section


/-!
# External modes relative to the limiting restart-three completion

This module gives the external-mode reduction in the
completion-level vocabulary used by the five- and six-node arguments.

After the global persistent-support reduction, no coordinate is ever zero.
Consequently an index outside the limiting completion cannot have an
unstable limiting multiplier: the existing scalar recurrence theorem would
delete it at a finite even boundary. The unit-modulus `+1` alternative is
the completion equation itself. Thus every external index is either
strictly stable or has the unique signed-neutral multiplier `-1`.

The retained consequences are exactly those used downstream: a common
geometric envelope for all stable squared mass, summability of neutral
squared mass, and the quadratic bound for the total neutral forcing.
No external-response sign or Uvarov calculation is asserted here.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strict contraction of the limiting signed two-block multiplier. -/
def ThreeStepCompletionStableIndex
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (i : ι) : Prop :=
  |(threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i)) / data.energy| < 1

/-- The unique external unit-modulus alternative: signed multiplier `-1`. -/
def ThreeStepCompletionNeutralIndex
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (i : ι) : Prop :=
  threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i) = -data.energy

/-- The finite set of strictly stable limiting modes. -/
def threeStepCompletionStableIndices
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) : Finset ι := by
  classical
  exact Finset.univ.filter (ThreeStepCompletionStableIndex data)

/-- The finite set of signed-neutral limiting modes. -/
def threeStepCompletionNeutralIndices
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) : Finset ι := by
  classical
  exact Finset.univ.filter (ThreeStepCompletionNeutralIndex data)

/-- Total even-or-odd squared mass carried by strictly stable modes. -/
def threeStepCompletionStableMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ threeStepCompletionStableIndices data, spectralWeight z i

/-- Total even-or-odd squared mass carried by signed-neutral modes. -/
def threeStepCompletionNeutralMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ threeStepCompletionNeutralIndices data, spectralWeight z i

@[simp]
theorem mem_threeStepCompletionStableIndices_iff
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (i : ι) :
    i ∈ threeStepCompletionStableIndices data ↔
      ThreeStepCompletionStableIndex data i := by
  simp [threeStepCompletionStableIndices]

@[simp]
theorem mem_threeStepCompletionNeutralIndices_iff
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (i : ι) :
    i ∈ threeStepCompletionNeutralIndices data ↔
      ThreeStepCompletionNeutralIndex data i := by
  simp [threeStepCompletionNeutralIndices]

/-- A strict stable mode cannot satisfy the completion equation. -/
theorem ThreeStepCompletionStableIndex.not_mem_completion
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    {data : ThreeStepCompletionData lam y} {i : ι}
    (hi : ThreeStepCompletionStableIndex data i) :
    i ∉ data.completion := by
  intro himem
  have hproduct : threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i) = data.energy := by
    have himem' : i ∈ threeStepCompletionIndices lam data.cEven data.cOdd
        data.energy := by
      simpa [data.completion_eq] using himem
    exact (Finset.mem_filter.mp himem').2
  dsimp [ThreeStepCompletionStableIndex] at hi
  rw [hproduct, div_self data.energy_pos.ne', abs_one] at hi
  exact (lt_irrefl 1 hi)

/-- A signed-neutral mode cannot satisfy the completion equation. -/
theorem ThreeStepCompletionNeutralIndex.not_mem_completion
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    {data : ThreeStepCompletionData lam y} {i : ι}
    (hi : ThreeStepCompletionNeutralIndex data i) :
    i ∉ data.completion := by
  intro himem
  have hproduct : threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i) = data.energy := by
    have himem' : i ∈ threeStepCompletionIndices lam data.cEven data.cOdd
        data.energy := by
      simpa [data.completion_eq] using himem
    exact (Finset.mem_filter.mp himem').2
  dsimp [ThreeStepCompletionNeutralIndex] at hi
  linarith [data.energy_pos]

/-- On a persistent-support orbit, every index outside the limiting
completion is either strictly stable or signed neutral. This is the exact
completion-level form of the alternatives in the persistent-support argument. -/
theorem ThreeStepCompletionData.external_stable_or_neutral
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) {i : ι}
    (hi : i ∉ data.completion) :
    ThreeStepCompletionStableIndex data i ∨
      ThreeStepCompletionNeutralIndex data i := by
  let L := threeStepLimitEval data.cEven (lam i) *
    threeStepLimitEval data.cOdd (lam i)
  let m := L / data.energy
  rcases lt_trichotomy |m| 1 with hstable | hunit | hunstable
  · exact Or.inl (by simpa [ThreeStepCompletionStableIndex, m, L] using hstable)
  · rcases threeStep_limitingMultiplier_unit_split data.energy_pos.ne' hunit with
      hplus | hminus
    · exfalso
      apply hi
      rw [data.completion_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [L] using hplus.2⟩
    · exact Or.inr (by
        simpa [ThreeStepCompletionNeutralIndex, L] using hminus.2)
  · obtain ⟨n, hzero⟩ :=
      threeStepOrbit_even_coordinate_deleted_of_limit_cubics
        hblock data.energy_pos data.even_products data.energy_tendsto i
          (by simpa [m, L] using hunstable)
    exact False.elim (hnonzero (2 * n) i hzero)

/-- The external-index finset is exactly the disjoint stable/neutral union
on a persistent-support orbit. -/
theorem ThreeStepCompletionData.externalIndices_eq_stable_union_neutral
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) :
    Finset.univ.filter (fun i ↦ i ∉ data.completion) =
      threeStepCompletionStableIndices data ∪
        threeStepCompletionNeutralIndices data := by
  ext i
  constructor
  · intro hi
    have hiOutside : i ∉ data.completion := (Finset.mem_filter.mp hi).2
    rcases data.external_stable_or_neutral hblock hnonzero hiOutside with
      hs | hn
    · exact Finset.mem_union_left _
        (mem_threeStepCompletionStableIndices_iff data i |>.2 hs)
    · exact Finset.mem_union_right _
        (mem_threeStepCompletionNeutralIndices_iff data i |>.2 hn)
  · intro hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hi with hs | hn
    · exact (mem_threeStepCompletionStableIndices_iff data i |>.1 hs).not_mem_completion
    · exact (mem_threeStepCompletionNeutralIndices_iff data i |>.1 hn).not_mem_completion

/-- Stable and signed-neutral limiting modes are disjoint. -/
theorem threeStepCompletionStableIndices_disjoint_neutralIndices
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) :
    Disjoint (threeStepCompletionStableIndices data)
      (threeStepCompletionNeutralIndices data) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hs hn
  have hs' := mem_threeStepCompletionStableIndices_iff data i |>.1 hs
  have hn' := mem_threeStepCompletionNeutralIndices_iff data i |>.1 hn
  dsimp [ThreeStepCompletionStableIndex] at hs'
  dsimp [ThreeStepCompletionNeutralIndex] at hn'
  rw [hn', neg_div, div_self data.energy_pos.ne', abs_neg, abs_one] at hs'
  exact lt_irrefl 1 hs'

/-- Exact split of all completion-external squared mass into its stable and
neutral parts. -/
theorem ThreeStepCompletionData.outsideMass_eq_stableMass_add_neutralMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) (z : ι → ℝ) :
    weightOutsideMass data.completion (spectralWeight z) =
      threeStepCompletionStableMass data z +
        threeStepCompletionNeutralMass data z := by
  unfold weightOutsideMass threeStepCompletionStableMass
    threeStepCompletionNeutralMass
  rw [data.externalIndices_eq_stable_union_neutral hblock hnonzero]
  exact Finset.sum_union
    (threeStepCompletionStableIndices_disjoint_neutralIndices data)

/-- All stable squared mass has one common geometric envelope. -/
theorem ThreeStepCompletionData.stable_even_mass_geometric
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    ∃ (theta C : ℝ) (N : ℕ),
      0 < theta ∧ theta < 1 ∧ 0 ≤ C ∧
        ∀ n,
          threeStepCompletionStableMass data (y (2 * (N + n))) ≤
            C * theta ^ n := by
  let T := threeStepCompletionStableIndices data
  obtain ⟨theta, C, N, htheta0, htheta1, hC, hbound⟩ :=
    finite_sum_geometric_bound
      (w := fun i n ↦ spectralWeight (y (2 * n)) i) (T := T)
      (fun _ _ ↦ sq_nonneg _)
      (by
        intro i hi
        let L := threeStepLimitEval data.cEven (lam i) *
          threeStepLimitEval data.cOdd (lam i)
        let m := L / data.energy
        let q := (m ^ 2 + 1) / 2
        have hm : |m| < 1 := by
          have hs := mem_threeStepCompletionStableIndices_iff data i |>.1
            (by simpa [T] using hi)
          simpa [ThreeStepCompletionStableIndex, m, L] using hs
        obtain ⟨hq0, hq1, N, hbound⟩ :=
          threeStepOrbit_even_weight_geometric_of_limit_cubics
            hblock data.energy_pos data.even_products data.energy_tendsto i
              (by simpa [m, L] using hm)
        have hqpos : 0 < q := by
          dsimp [q]
          nlinarith [sq_nonneg m]
        exact ⟨q, spectralWeight (y (2 * N)) i, N,
          hqpos, by simpa [q] using hq1, sq_nonneg _, by
            intro j
            simpa [q, m, L] using hbound j⟩)
  exact ⟨theta, C, N, htheta0, htheta1, hC, by
    intro n
    simpa [threeStepCompletionStableMass, T] using hbound n⟩

private theorem summable_finset_sum_of_summable_external
    {T : Finset ι} {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ T, Summable (f i)) :
    Summable (fun n ↦ ∑ i ∈ T, f i n) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i T)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- In particular, the stable squared-mass forcing is summable. -/
theorem ThreeStepCompletionData.stable_even_mass_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Summable (fun n ↦
      threeStepCompletionStableMass data (y (2 * n))) := by
  classical
  unfold threeStepCompletionStableMass
  apply summable_finset_sum_of_summable_external
  intro i hi
  have hs := mem_threeStepCompletionStableIndices_iff data i |>.1 hi
  have hiOutside := hs.not_mem_completion
  have hne : threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i) ≠ data.energy := by
    intro heq
    apply hiOutside
    rw [data.completion_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  exact threeStepOrbit_external_even_weight_summable
    hblock data.even_products data.energy_tendsto i hne

/-- The total signed-neutral squared mass is summable. This is a
completion-level specialization of the persistent-support argument. -/
theorem ThreeStepCompletionData.neutral_even_mass_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Summable (fun n ↦
      threeStepCompletionNeutralMass data (y (2 * n))) := by
  classical
  unfold threeStepCompletionNeutralMass
  apply summable_finset_sum_of_summable_external
  intro i hi
  have hn := mem_threeStepCompletionNeutralIndices_iff data i |>.1 hi
  have hne : threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i) ≠ data.energy := by
    dsimp [ThreeStepCompletionNeutralIndex] at hn
    intro heq
    linarith [data.energy_pos]
  exact threeStepOrbit_external_even_weight_summable
    hblock data.even_products data.energy_tendsto i hne

/-- One completion-neutral coordinate has the exact `-1` multiplier limit. -/
theorem ThreeStepCompletionData.neutral_even_multiplier_tendsto_neg_one
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) {i : ι}
    (hi : ThreeStepCompletionNeutralIndex data i) :
    Tendsto (fun n ↦
      threeStepSignedTwoBlockMultiplier lam y i (2 * n)) atTop
      (nhds (-1)) := by
  have h := threeStepOrbit_even_signedMultiplier_tendsto i data.energy_pos
    (data.even_products (lam i)) data.energy_tendsto
  dsimp [ThreeStepCompletionNeutralIndex] at hi
  have hquot : (threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i)) / data.energy = -1 := by
    rw [hi]
    exact neg_div_self data.energy_pos.ne'
  simpa [hquot] using h

/-- One completion-neutral squared mass is quadratically small in the
remaining square-root energy defect. -/
theorem ThreeStepCompletionData.neutral_even_weight_quadratic
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) {i : ι}
    (hi : ThreeStepCompletionNeutralIndex data i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      spectralWeight (y (2 * n)) i ≤
        K * (Real.sqrt data.energy -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) ^ 2 := by
  exact threeStepOrbit_neutral_even_weight_le_sqrtEnergyDefect_sq
    hblock hnonzero data.energy_pos data.energy_tendsto
      data.even_coefficients data.odd_coefficients i hi

/-- The total neutral forcing is quadratically small in the remaining
square-root energy defect, uniformly over the finite neutral set. -/
theorem ThreeStepCompletionData.neutral_even_mass_quadratic
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      threeStepCompletionNeutralMass data (y (2 * n)) ≤
        K * (Real.sqrt data.energy -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) ^ 2 := by
  classical
  let T := threeStepCompletionNeutralIndices data
  have hex (i : ι) : ∃ K : ℝ, 0 < K ∧
      (i ∈ T → ∀ᶠ n in atTop,
        spectralWeight (y (2 * n)) i ≤
          K * (Real.sqrt data.energy -
            Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) ^ 2) := by
    by_cases hi : i ∈ T
    · obtain ⟨K, hK, hlate⟩ :=
        data.neutral_even_weight_quadratic hblock hnonzero
          (mem_threeStepCompletionNeutralIndices_iff data i |>.1
            (by simpa [T] using hi))
      exact ⟨K, hK, fun _ ↦ hlate⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hi h)⟩
  choose K hK hlate using hex
  let Ksum := 1 + ∑ i ∈ T, K i
  have hKsum : 0 < Ksum := by
    have hnonneg : 0 ≤ ∑ i ∈ T, K i := by
      apply Finset.sum_nonneg
      intro i hi
      exact (hK i).le
    dsimp [Ksum]
    linarith
  have hall : ∀ᶠ n in atTop, ∀ i, i ∈ T →
      spectralWeight (y (2 * n)) i ≤
        K i * (Real.sqrt data.energy -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) ^ 2 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ T
    · exact (hlate i hi).mono fun _ hn _ ↦ hn
    · exact Filter.Eventually.of_forall fun _ hmem ↦ False.elim (hi hmem)
  refine ⟨Ksum, hKsum, ?_⟩
  filter_upwards [hall] with n hn
  let X := Real.sqrt data.energy -
    Real.sqrt (threeStepOrbitEnergy lam y (2 * n))
  have hsum : (∑ i ∈ T, spectralWeight (y (2 * n)) i) ≤
      (∑ i ∈ T, K i) * X ^ 2 := by
    calc
      (∑ i ∈ T, spectralWeight (y (2 * n)) i) ≤
          ∑ i ∈ T, K i * X ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact hn i hi
      _ = (∑ i ∈ T, K i) * X ^ 2 := by
        rw [Finset.sum_mul]
  have hcoeff : (∑ i ∈ T, K i) ≤ Ksum := by
    dsimp [Ksum]
    linarith
  have hfinal := hsum.trans
    (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg X))
  simpa [threeStepCompletionNeutralMass, T, X] using hfinal

/-- The quadratic neutral forcing is little-oh of the remaining
square-root energy defect.  This is the form used when a positive radial
term must absorb all neutral-mass remainders. -/
theorem ThreeStepCompletionData.neutral_even_mass_isLittleO_sqrtEnergyDefect
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      threeStepCompletionNeutralMass data (y (2 * n)) ≤
        epsilon * (Real.sqrt data.energy -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) := by
  obtain ⟨K, hK, hquad⟩ :=
    data.neutral_even_mass_quadratic hblock hnonzero
  let energy : ℕ → ℝ := threeStepOrbitEnergy lam y
  let X : ℕ → ℝ := fun n ↦
    Real.sqrt data.energy - Real.sqrt (energy (2 * n))
  have hmono : Monotone energy := threeStepOrbit_energy_mono hblock
  have henergyLe (n : ℕ) : energy n ≤ data.energy := by
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨n, fun m hm ↦ hmono hm⟩
  have hXnonneg (n : ℕ) : 0 ≤ X n := by
    dsimp [X]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (henergyLe (2 * n)))
  have henergyEven : Tendsto (fun n ↦ energy (2 * n)) atTop
      (nhds data.energy) :=
    data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  have hXzero : Tendsto X atTop (nhds 0) := by
    have hsqrt := Real.continuous_sqrt.tendsto data.energy |>.comp henergyEven
    have hconst : Tendsto (fun _ : ℕ ↦ Real.sqrt data.energy) atTop
        (nhds (Real.sqrt data.energy)) := tendsto_const_nhds
    simpa [X] using hconst.sub hsqrt
  intro epsilon hepsilon
  have hsmall : ∀ᶠ n in atTop, K * X n ≤ epsilon := by
    have ht : Tendsto (fun n ↦ K * X n) atTop (nhds 0) :=
      by simpa using hXzero.const_mul K
    exact (ht.eventually (eventually_lt_nhds hepsilon)).mono
      fun _ h ↦ h.le
  filter_upwards [hquad, hsmall] with n hn hKn
  calc
    threeStepCompletionNeutralMass data (y (2 * n)) ≤ K * X n ^ 2 := by
      simpa [X, energy] using hn
    _ = (K * X n) * X n := by ring
    _ ≤ epsilon * X n :=
      mul_le_mul_of_nonneg_right hKn (hXnonneg n)
    _ = epsilon * (Real.sqrt data.energy -
        Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) := by
      rfl

/-- A geometrically bounded sequence is little-oh of a positive
multiplicative recurrence whose ratio tends to one. This is the scalar
comparison. -/
private theorem geometric_upper_isLittleO_of_positive_ratio_tendsto_one
    {S E r : ℕ → ℝ} {theta C : ℝ} {N : ℕ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1) (hC : 0 ≤ C)
    (hupper : ∀ n, S (N + n) ≤ C * theta ^ n)
    (hEpos : ∀ n, 0 < E n)
    (hrec : ∀ n, E (n + 1) = r n * E n)
    (hr : Tendsto r atTop (nhds 1)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ n in atTop, S n ≤ epsilon * E n := by
  intro epsilon hepsilon
  let rho := (theta + 1) / 2
  have hthetaRho : theta < rho := by dsimp [rho]; linarith
  have hrho0 : 0 < rho := htheta0.trans hthetaRho
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have hratioEventually : ∀ᶠ n in atTop, rho ≤ r n :=
    hr.eventually (eventually_ge_nhds hrho1)
  obtain ⟨Nr, hNr⟩ := eventually_atTop.mp hratioEventually
  let M := N + Nr
  have hupperM (n : ℕ) : S (M + n) ≤ C * theta ^ n := by
    have hraw := hupper (Nr + n)
    have hindex : N + (Nr + n) = M + n := by dsimp [M]; omega
    rw [hindex] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left
      (pow_add_le_larger_pow htheta0.le le_rfl htheta1.le Nr n) hC)
  have hlowerM (n : ℕ) : E M * rho ^ n ≤ E (M + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hratio : rho ≤ r (M + n) :=
          hNr (M + n) (by dsimp [M]; omega)
        calc
          E M * rho ^ (n + 1) = rho * (E M * rho ^ n) := by
            rw [pow_succ]
            ring
          _ ≤ rho * E (M + n) :=
            mul_le_mul_of_nonneg_left ih hrho0.le
          _ ≤ r (M + n) * E (M + n) :=
            mul_le_mul_of_nonneg_right hratio (hEpos _).le
          _ = E (M + (n + 1)) := by
            rw [← hrec (M + n)]
            congr 1
  let a := theta / rho
  have ha0 : 0 ≤ a := div_nonneg htheta0.le hrho0.le
  have ha1 : a < 1 := (div_lt_one hrho0).2 hthetaRho
  let A := C / E M
  have hA0 : 0 ≤ A := div_nonneg hC (hEpos M).le
  have htend : Tendsto (fun n : ℕ ↦ A * a ^ n) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul A
  have hsmall : ∀ᶠ n in atTop, A * a ^ n < epsilon :=
    htend.eventually (eventually_lt_nhds hepsilon)
  obtain ⟨Ns, hNs⟩ := eventually_atTop.mp hsmall
  refine eventually_atTop.mpr ⟨M + Ns, ?_⟩
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsmall' := hNs (Ns + j) (by omega)
  have hscalePos : 0 < E M * rho ^ (Ns + j) :=
    mul_pos (hEpos M) (pow_pos hrho0 _)
  have hidentity :
      (A * a ^ (Ns + j)) * (E M * rho ^ (Ns + j)) =
        C * theta ^ (Ns + j) := by
    dsimp [A, a]
    rw [div_pow]
    field_simp [ne_of_gt (hEpos M), ne_of_gt hrho0]
  have hgeom : C * theta ^ (Ns + j) <
      epsilon * (E M * rho ^ (Ns + j)) := by
    rw [← hidentity]
    exact mul_lt_mul_of_pos_right hsmall' hscalePos
  have hidx : M + Ns + j = M + (Ns + j) := by omega
  rw [hidx]
  calc
    S (M + (Ns + j)) ≤ C * theta ^ (Ns + j) := hupperM _
    _ ≤ epsilon * (E M * rho ^ (Ns + j)) := hgeom.le
    _ ≤ epsilon * E (M + (Ns + j)) :=
      mul_le_mul_of_nonneg_left (hlowerM _) hepsilon.le

/-- If at least one neutral mode exists, geometrically stable mass is
little-oh of the total neutral forcing. This is persistent-support argument in a directly usable
eventual-inequality form. -/
theorem ThreeStepCompletionData.stable_even_mass_isLittleO_neutral_even_mass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      threeStepCompletionStableMass data (y (2 * n)) ≤
        epsilon * threeStepCompletionNeutralMass data (y (2 * n)) := by
  obtain ⟨i, hi⟩ := hneutral
  obtain ⟨theta, C, N, htheta0, htheta1, hC, hstable⟩ :=
    data.stable_even_mass_geometric hblock
  let S : ℕ → ℝ := fun n ↦
    threeStepCompletionStableMass data (y (2 * n))
  let E : ℕ → ℝ := fun n ↦ spectralWeight (y (2 * n)) i
  let r : ℕ → ℝ := fun n ↦
    threeStepSignedTwoBlockMultiplier lam y i (2 * n) ^ 2
  have hEpos (n : ℕ) : 0 < E n := by
    exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
  have hrec (n : ℕ) : E (n + 1) = r n * E n := by
    dsimp [E, r]
    simpa [Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_squaredWeight_twoBlock_recurrence hblock i (2 * n)
  have hneutralI : ThreeStepCompletionNeutralIndex data i :=
    mem_threeStepCompletionNeutralIndices_iff data i |>.1 hi
  have hr : Tendsto r atTop (nhds 1) := by
    have hm := (data.neutral_even_multiplier_tendsto_neg_one hneutralI).pow 2
    simpa [r] using hm
  have hlittle : ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ n in atTop, S n ≤ epsilon * E n :=
    geometric_upper_isLittleO_of_positive_ratio_tendsto_one
      htheta0 htheta1 hC (by simpa [S] using hstable)
      hEpos hrec hr
  intro epsilon hepsilon
  filter_upwards [hlittle epsilon hepsilon] with n hn
  have hsingle : E n ≤
      threeStepCompletionNeutralMass data (y (2 * n)) := by
    dsimp [E, threeStepCompletionNeutralMass]
    exact Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (y (2 * n) j)) hi
  exact hn.trans
    (mul_le_mul_of_nonneg_left hsingle hepsilon.le)

/-- Full pointwise wrapper: every external persistent mode comes with all
stable or neutral quantitative data. -/
theorem ThreeStepCompletionData.external_mode_package
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) {i : ι}
    (hi : i ∉ data.completion) :
    (ThreeStepCompletionStableIndex data i ∧
      ∃ (q C : ℝ) (N : ℕ),
        0 < q ∧ q < 1 ∧ 0 ≤ C ∧
          ∀ n, spectralWeight (y (2 * (N + n))) i ≤ C * q ^ n) ∨
    (ThreeStepCompletionNeutralIndex data i ∧
      Summable (fun n ↦ spectralWeight (y (2 * n)) i) ∧
      Tendsto (fun n ↦
        threeStepSignedTwoBlockMultiplier lam y i (2 * n)) atTop
        (nhds (-1)) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        spectralWeight (y (2 * n)) i ≤
          K * (Real.sqrt data.energy -
            Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) ^ 2) := by
  rcases data.external_stable_or_neutral hblock hnonzero hi with hs | hn
  · left
    refine ⟨hs, ?_⟩
    let L := threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i)
    let m := L / data.energy
    let q := (m ^ 2 + 1) / 2
    obtain ⟨hq0, hq1, N, hbound⟩ :=
      threeStepOrbit_even_weight_geometric_of_limit_cubics
        hblock data.energy_pos data.even_products data.energy_tendsto i
          (by simpa [ThreeStepCompletionStableIndex, m, L] using hs)
    have hqpos : 0 < q := by
      dsimp [q]
      nlinarith [sq_nonneg m]
    exact ⟨q, spectralWeight (y (2 * N)) i, N,
      hqpos, by simpa [q] using hq1, sq_nonneg _, by
        intro n
        simpa [q, m, L] using hbound n⟩
  · right
    refine ⟨hn, ?_, data.neutral_even_multiplier_tendsto_neg_one hn,
      data.neutral_even_weight_quadratic hblock hnonzero hn⟩
    have hne : threeStepLimitEval data.cEven (lam i) *
        threeStepLimitEval data.cOdd (lam i) ≠ data.energy := by
      dsimp [ThreeStepCompletionNeutralIndex] at hn
      intro heq
      linarith [data.energy_pos]
    exact threeStepOrbit_external_even_weight_summable
      hblock data.even_products data.energy_tendsto i hne

end

end ProofProject
