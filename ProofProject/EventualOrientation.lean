module

public import ProofProject.Orientation

@[expose] public section


/-!
# Eventual one-dimensional orientation

This is the order-theoretic endpoint of the five-node argument.  A defect
whose sign is preserved eventually orients a bounded scalar parameter; no
quantitative summability of its increments is required.
-/

namespace ProofProject

noncomputable section

open Filter Set

theorem eventual_sign_oriented_tendsto
    {alpha defect : ℕ → ℝ}
    (hsign : ∀ᶠ n in atTop,
      (0 < defect n → 0 < defect (n + 1)) ∧
      (defect n < 0 → defect (n + 1) < 0) ∧
      (defect n = 0 → defect (n + 1) = 0))
    (horient : ∀ᶠ n in atTop,
      (0 < defect n → alpha n ≤ alpha (n + 1)) ∧
      (defect n < 0 → alpha (n + 1) ≤ alpha n) ∧
      (defect n = 0 → alpha (n + 1) = alpha n))
    (habove : BddAbove (Set.range alpha))
    (hbelow : BddBelow (Set.range alpha)) :
    ∃ a : ℝ, Tendsto alpha atTop (nhds a) := by
  obtain ⟨Ns, hNs⟩ := eventually_atTop.mp hsign
  obtain ⟨No, hNo⟩ := eventually_atTop.mp horient
  let N := max Ns No
  let aTail : ℕ → ℝ := fun k ↦ alpha (N + k)
  let dTail : ℕ → ℝ := fun k ↦ defect (N + k)
  have hs (k : ℕ) :
      (0 < dTail k → 0 < dTail (k + 1)) ∧
      (dTail k < 0 → dTail (k + 1) < 0) ∧
      (dTail k = 0 → dTail (k + 1) = 0) := by
    have h := hNs (N + k) ((le_max_left _ _).trans (Nat.le_add_right _ _))
    simpa [dTail, Nat.add_assoc] using h
  have ho (k : ℕ) :
      (0 < dTail k → aTail k ≤ aTail (k + 1)) ∧
      (dTail k < 0 → aTail (k + 1) ≤ aTail k) ∧
      (dTail k = 0 → aTail (k + 1) = aTail k) := by
    have h := hNo (N + k) ((le_max_right _ _).trans (Nat.le_add_right _ _))
    simpa [aTail, dTail, Nat.add_assoc] using h
  have haboveTail : BddAbove (Set.range aTail) := by
    rcases habove with ⟨B, hB⟩
    exact ⟨B, fun x hx ↦ by
      obtain ⟨k, rfl⟩ := hx
      exact hB ⟨N + k, rfl⟩⟩
  have hbelowTail : BddBelow (Set.range aTail) := by
    rcases hbelow with ⟨B, hB⟩
    exact ⟨B, fun x hx ↦ by
      obtain ⟨k, rfl⟩ := hx
      exact hB ⟨N + k, rfl⟩⟩
  rcases lt_trichotomy (dTail 0) 0 with hneg | hzero | hpos
  · have hdneg : ∀ k, dTail k < 0 := by
      intro k
      induction k with
      | zero => exact hneg
      | succ k ih => exact (hs k).2.1 ih
    have hanti : Antitone aTail := antitone_nat_of_succ_le fun k ↦
      (ho k).2.1 (hdneg k)
    refine ⟨⨅ k, aTail k, ?_⟩
    have ht := tendsto_atTop_ciInf hanti hbelowTail
    apply (tendsto_add_atTop_iff_nat N).1
    simpa [aTail, Nat.add_comm] using ht
  · have hdzero : ∀ k, dTail k = 0 := by
      intro k
      induction k with
      | zero => exact hzero
      | succ k ih => exact (hs k).2.2 ih
    have haconst : ∀ k, aTail k = aTail 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact ((ho k).2.2 (hdzero k)).trans ih
    refine ⟨aTail 0, ?_⟩
    apply (tendsto_add_atTop_iff_nat N).1
    have ht : Tendsto aTail atTop (nhds (aTail 0)) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun k ↦ (haconst k).symm
    simpa [aTail, Nat.add_comm] using ht
  · have hdpos : ∀ k, 0 < dTail k := by
      intro k
      induction k with
      | zero => exact hpos
      | succ k ih => exact (hs k).1 ih
    have hmono : Monotone aTail := monotone_nat_of_le_succ fun k ↦
      (ho k).1 (hdpos k)
    refine ⟨⨆ k, aTail k, ?_⟩
    have ht := tendsto_atTop_ciSup hmono haboveTail
    apply (tendsto_add_atTop_iff_nat N).1
    simpa [aTail, Nat.add_comm] using ht

end

end ProofProject
