module

public import ProofProject.ThreeStepDynamics
public import ProofProject.TwoStepThreeNode
public import ProofProject.ThreeStepFiveNodeReindex

@[expose] public section


/-!
# Persistent support for restart-three spectral orbits

An exact spectral block can delete a coordinate, but can never recreate one.
Since the index type is finite, the active support is therefore constant on a
tail.  This isolates every later support-face argument from the finitely many
earlier exact deletions.
-/

namespace ProofProject

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restricting a finite sum to a subtype does not change it when all terms
outside the subtype vanish. -/
theorem sum_subtype_eq_sum_of_eq_zero_outside
    {M : Type*} [AddCommMonoid M] (S : Finset ι) (f : ι → M)
    (hout : ∀ i, i ∉ S → f i = 0) :
    (∑ i : {i // i ∈ S}, f i) = ∑ i : ι, f i := by
  calc
    (∑ i : {i // i ∈ S}, f i) = ∑ i ∈ S, f i := by
      symm
      exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) f
    _ = ∑ i : ι, f i := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i hi hiS
      exact hout i hiS

/-- A zero coordinate remains zero after one restart-three block. -/
theorem isThreeStepSpectralBlock_zero_persistent
    {lam y z : ι → ℝ} (hblock : IsThreeStepSpectralBlock lam y z)
    {i : ι} (hi : y i = 0) : z i = 0 := by
  rw [isThreeStepSpectralBlock_eq hblock i, hi, mul_zero, neg_zero, zero_div]

/-- Active coordinates can only be deleted by one block. -/
theorem isThreeStepSpectralBlock_activeIndices_subset
    {lam y z : ι → ℝ} (hblock : IsThreeStepSpectralBlock lam y z) :
    activeIndices z ⊆ activeIndices y := by
  intro i hi
  rw [mem_activeIndices] at hi ⊢
  intro hyi
  exact hi (isThreeStepSpectralBlock_zero_persistent hblock hyi)

/-- An exact block supported on `S` restricts to an exact block on the subtype
`{i // i ∈ S}`. -/
theorem isThreeStepSpectralBlock_restrict_support
    {lam y z : ι → ℝ} {S : Finset ι}
    (hblock : IsThreeStepSpectralBlock lam y z)
    (hout : ∀ i, i ∉ S → y i = 0) :
    IsThreeStepSpectralBlock
      (fun i : {i // i ∈ S} ↦ lam i)
      (fun i : {i // i ∈ S} ↦ y i)
      (fun i : {i // i ∈ S} ↦ z i) := by
  dsimp [IsThreeStepSpectralBlock] at hblock ⊢
  obtain ⟨a, hyunit, hGram, ha0, horth, henergy, hnext⟩ := hblock
  have hsum (g : ℝ → ℝ) :
      (∑ i : {i // i ∈ S}, spectralWeight (fun j : {j // j ∈ S} ↦ y j) i *
          g (lam i)) =
        ∑ i : ι, spectralWeight y i * g (lam i) := by
    simpa [spectralWeight] using
      (sum_subtype_eq_sum_of_eq_zero_outside S
        (fun i ↦ y i ^ 2 * g (lam i)) (fun i hi ↦ by simp [hout i hi]))
  have hGramEq :
      finiteMomentGram 3 (fun i : {i // i ∈ S} ↦ lam i)
          (spectralWeight (fun i : {i // i ∈ S} ↦ y i)) =
        finiteMomentGram 3 lam (spectralWeight y) := by
    ext j k
    exact hsum (fun t ↦ t ^ ((j : ℕ) + (k : ℕ)))
  have hEnergyEq :
      cubicMonicEnergy (fun i : {i // i ∈ S} ↦ lam i)
          (spectralWeight (fun i : {i // i ∈ S} ↦ y i)) a =
        cubicMonicEnergy lam (spectralWeight y) a := by
    exact hsum (fun t ↦ generalMonicEval 3 a t ^ 2)
  refine ⟨a, ?_, ?_, ha0, ?_, ?_, ?_⟩
  · exact (sum_subtype_eq_sum_of_eq_zero_outside S
      (fun i ↦ y i ^ 2) (fun i hi ↦ by simp [hout i hi])).trans hyunit
  · rw [hGramEq]
    exact hGram
  · intro j
    have hj :
        (∑ i : ι, spectralWeight y i *
          (generalMonicEval 3 a (lam i) * lam i ^ (j : ℕ))) = 0 := by
      simpa [mul_assoc] using horth j
    simpa [mul_assoc] using
      (hsum (fun t ↦ generalMonicEval 3 a t * t ^ (j : ℕ))).trans hj
  · rw [hEnergyEq]
    exact henergy
  · intro i
    rw [hnext i, hEnergyEq]

/-- Active supports along an exact restart-three orbit form a decreasing
sequence of finite sets. -/
theorem threeStepOrbit_activeIndices_antitone
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Antitone (fun k ↦ activeIndices (y k)) := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ n hmn ih =>
      exact (isThreeStepSpectralBlock_activeIndices_subset (hblock n)).trans ih

/-- There is a last exact deletion: from some time onward the active support
is one fixed finite set. -/
theorem threeStepOrbit_eventually_constant_activeIndices
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      activeIndices (y k) = activeIndices (y N) := by
  let cards : Set ℕ := Set.range fun k ↦ (activeIndices (y k)).card
  have hcards : cards.Nonempty := Set.range_nonempty _
  obtain ⟨N, hN⟩ : ∃ N,
      (activeIndices (y N)).card = sInf cards := by
    obtain ⟨N, hN⟩ := Nat.sInf_mem hcards
    exact ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsubset : activeIndices (y k) ⊆ activeIndices (y N) :=
    threeStepOrbit_activeIndices_antitone hblock hk
  apply Finset.eq_of_subset_of_card_le hsubset
  rw [hN]
  exact Nat.sInf_le ⟨k, rfl⟩

/-- On the stabilized support every coordinate is nonzero, at every later
time, while all coordinates outside it vanish identically. -/
theorem threeStepOrbit_exists_persistent_support
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ (N : ℕ) (S : Finset ι),
      S = activeIndices (y N) ∧
      (∀ k, N ≤ k → ∀ i, i ∈ S → y k i ≠ 0) ∧
      (∀ k, N ≤ k → ∀ i, i ∉ S → y k i = 0) := by
  obtain ⟨N, hN⟩ := threeStepOrbit_eventually_constant_activeIndices hblock
  refine ⟨N, activeIndices (y N), rfl, ?_, ?_⟩
  · intro k hk i hi
    rw [← mem_activeIndices, hN k hk]
    exact hi
  · intro k hk i hi
    rw [← not_ne_iff]
    rw [← mem_activeIndices, hN k hk]
    exact hi

/-- Once the exact persistent support has five nodes, the shifted orbit
restricted to that support has convergent even and odd subsequences. -/
theorem threeStepOrbit_persistentSupport_fiveNode_convergence
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {N : ℕ} {S : Finset ι} (hScard : S.card = 5)
    (hin : ∀ k, N ≤ k → ∀ i, i ∈ S → y k i ≠ 0)
    (hout : ∀ k, N ≤ k → ∀ i, i ∉ S → y k i = 0) :
    let lamS : {i // i ∈ S} → ℝ := fun i ↦ lam i
    let yS : ℕ → {i // i ∈ S} → ℝ := fun k i ↦ y (N + k) i
    ∃ u v : {i // i ∈ S} → ℝ,
      Filter.Tendsto (fun n ↦ yS (2 * n)) Filter.atTop (nhds u) ∧
      Filter.Tendsto (fun n ↦ yS (2 * n + 1)) Filter.atTop (nhds v) := by
  dsimp only
  let lamS : {i // i ∈ S} → ℝ := fun i ↦ lam i
  let yS : ℕ → {i // i ∈ S} → ℝ := fun k i ↦ y (N + k) i
  have hlamS : Function.Injective lamS := hlam.comp Subtype.val_injective
  have hblockS :
      ∀ k, IsThreeStepSpectralBlock lamS (yS k) (yS (k + 1)) := by
    intro k
    have hk : N ≤ N + k := Nat.le_add_right N k
    have hrestrict := isThreeStepSpectralBlock_restrict_support
      (hblock (N + k)) (hout (N + k) hk)
    simpa [lamS, yS, Nat.add_assoc] using hrestrict
  have hnonzeroS : ∀ k i, yS k i ≠ 0 := by
    intro k i
    exact hin (N + k) (Nat.le_add_right N k) i i.property
  have hcardSubtype : Fintype.card {i // i ∈ S} = 5 := by
    simpa using hScard
  exact fiveNodeOrbit_even_odd_tendsto_of_card_eq_five
    hlamS hblockS hnonzeroS hcardSubtype

end

end ProofProject
