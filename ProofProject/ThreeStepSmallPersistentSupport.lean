module

public import ProofProject.ThreeStepPersistentSupport

@[expose] public section


/-!
# Restart-three convergence after stabilization on at most five nodes

An exact orbit can delete coordinates only finitely many times.  If the
resulting persistent support has at most five nodes, the four-support theorem
and the exact five-node theorem cover all possibilities.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extend a function on a finite subtype by zero. -/
def extendFinsetSubtype (S : Finset ι) (u : {i // i ∈ S} → ℝ) : ι → ℝ :=
  fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0

/-- Pointwise convergence on a fixed support extends to convergence of the
zero-extended vectors. -/
theorem tendsto_extendFinsetSubtype_of_restrict
    {S : Finset ι} {f : ℕ → ι → ℝ} {u : {i // i ∈ S} → ℝ}
    (hout : ∀ n i, i ∉ S → f n i = 0)
    (hrestrict : Tendsto
      (fun n (i : {i // i ∈ S}) ↦ f n i) atTop (nhds u)) :
    Tendsto f atTop (nhds (extendFinsetSubtype S u)) := by
  apply tendsto_pi_nhds.2
  intro i
  by_cases hi : i ∈ S
  · have hiLimit := tendsto_pi_nhds.1 hrestrict ⟨i, hi⟩
    simpa [extendFinsetSubtype, hi] using hiLimit
  · have hzero : (fun n ↦ f n i) = fun _ ↦ 0 := by
      funext n
      exact hout n i hi
    rw [hzero]
    simpa [extendFinsetSubtype, hi] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))

/-- If an exact injectively indexed restart-three orbit ever has at most five
active coordinates, its even and odd signed subsequences converge.  Support
antitonicity makes this equivalent to saying that its persistent support has
cardinality at most five. -/
theorem threeStepOrbit_even_odd_tendsto_of_eventual_active_card_le_five
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hsmall : ∃ K, (activeIndices (y K)).card ≤ 5) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨K, hKcard⟩ := hsmall
  obtain ⟨N, S, hS, hin, hout⟩ :=
    threeStepOrbit_exists_persistent_support hblock
  let Q := max N K
  let M := 2 * Q
  let yTail : ℕ → ι → ℝ := fun k ↦ y (M + k)
  have hNQ : N ≤ Q := by dsimp [Q]; omega
  have hKQ : K ≤ Q := by dsimp [Q]; omega
  have hNM : N ≤ M := by dsimp [M]; omega
  have hactive_eq (k : ℕ) (hk : N ≤ k) : activeIndices (y k) = S := by
    ext i
    rw [mem_activeIndices]
    constructor
    · intro hi
      by_contra hiS
      exact hi (hout k hk i hiS)
    · intro hiS
      exact hin k hk i hiS
  have hScard : S.card ≤ 5 := by
    have hsubset : activeIndices (y Q) ⊆ activeIndices (y K) :=
      threeStepOrbit_activeIndices_antitone hblock hKQ
    have hcardQ : (activeIndices (y Q)).card ≤ 5 :=
      (Finset.card_le_card hsubset).trans hKcard
    rw [hactive_eq Q hNQ] at hcardQ
    exact hcardQ
  have hblockTail :
      ∀ k, IsThreeStepSpectralBlock lam (yTail k) (yTail (k + 1)) := by
    intro k
    simpa [yTail, Nat.add_assoc] using hblock (M + k)
  have hinTail : ∀ k i, i ∈ S → yTail k i ≠ 0 := by
    intro k i hi
    exact hin (M + k) (by omega) i hi
  have houtTail : ∀ k i, i ∉ S → yTail k i = 0 := by
    intro k i hi
    exact hout (M + k) (by omega) i hi
  have hunshift
      {u v : ι → ℝ}
      (hu : Tendsto (fun n ↦ yTail (2 * n)) atTop (nhds u))
      (hv : Tendsto (fun n ↦ yTail (2 * n + 1)) atTop (nhds v)) :
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
    constructor
    · apply (tendsto_add_atTop_iff_nat Q).mp
      simpa [yTail, M, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hu
    · apply (tendsto_add_atTop_iff_nat Q).mp
      simpa [yTail, M, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hv
  by_cases hfour : S.card ≤ 4
  · have houtWeight : ∀ k i, i ∉ S → spectralWeight (yTail k) i = 0 := by
      intro k i hi
      simp [spectralWeight, houtTail k i hi]
    obtain ⟨u, v, hu, hv⟩ :=
      threeStepOrbit_even_odd_tendsto_of_support_subset_card_le_four
        hlam hfour hblockTail houtWeight
    exact ⟨u, v, (hunshift hu hv).1, (hunshift hu hv).2⟩
  · have hfive : S.card = 5 := by omega
    obtain ⟨uS, vS, huS, hvS⟩ :=
      threeStepOrbit_persistentSupport_fiveNode_convergence
        hlam hblockTail (N := 0) (S := S) hfive
        (by intro k _ i hi; exact hinTail k i hi)
        (by intro k _ i hi; exact houtTail k i hi)
    let u := extendFinsetSubtype S uS
    let v := extendFinsetSubtype S vS
    have huTail : Tendsto (fun n ↦ yTail (2 * n)) atTop (nhds u) := by
      apply tendsto_extendFinsetSubtype_of_restrict
        (S := S) (u := uS) (f := fun n ↦ yTail (2 * n))
      · intro n i hi
        exact houtTail (2 * n) i hi
      · simpa using huS
    have hvTail : Tendsto (fun n ↦ yTail (2 * n + 1)) atTop (nhds v) := by
      apply tendsto_extendFinsetSubtype_of_restrict
        (S := S) (u := vS) (f := fun n ↦ yTail (2 * n + 1))
      · intro n i hi
        exact houtTail (2 * n + 1) i hi
      · simpa using hvS
    exact ⟨u, v, (hunshift huTail hvTail).1, (hunshift huTail hvTail).2⟩

end

end ProofProject
