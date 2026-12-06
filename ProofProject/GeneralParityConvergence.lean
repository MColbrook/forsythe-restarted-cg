module

public import ProofProject.GeneralMomentGramInverse

@[expose] public section


/-!
# Parity convergence for finite coefficient vectors

This is the degree-independent completion of the coefficient argument.  Once
the two-step increments of every coefficient are summable, both parity
subsequences converge as vectors in the finite product topology.
-/

namespace ProofProject

noncomputable section

open scoped Topology
open Filter

/-- Summable two-step increments force convergence of both parity
subsequences of a finite real coefficient vector. -/
theorem finiteVector_tendsto_by_parity_of_summable_twoStep
    {r : ℕ} (a : ℕ → Fin r → ℝ)
    (hsum : ∀ j : Fin r, Summable (fun k ↦ |a (k + 2) j - a k j|)) :
    ∃ aEven aOdd : Fin r → ℝ,
      Tendsto (fun n ↦ a (2 * n)) atTop (nhds aEven) ∧
      Tendsto (fun n ↦ a (2 * n + 1)) atTop (nhds aOdd) := by
  have hinjEven : Function.Injective (fun n : ℕ ↦ 2 * n) := by
    intro p q hpq
    dsimp at hpq
    omega
  have hinjOdd : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := by
    intro p q hpq
    dsimp at hpq
    omega
  have heven (j : Fin r) :
      ∃ x : ℝ, Tendsto (fun n ↦ a (2 * n) j) atTop (nhds x) := by
    have hs : Summable
        (fun n ↦ dist (a (2 * n) j) (a (2 * (n + 1)) j)) := by
      refine ((hsum j).comp_injective hinjEven).congr (fun n ↦ ?_)
      simp only [Function.comp_apply, Real.dist_eq]
      rw [abs_sub_comm]
      congr 2 <;> omega
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)
  have hodd (j : Fin r) :
      ∃ x : ℝ, Tendsto (fun n ↦ a (2 * n + 1) j) atTop (nhds x) := by
    have hs : Summable
        (fun n ↦ dist (a (2 * n + 1) j) (a (2 * (n + 1) + 1) j)) := by
      refine ((hsum j).comp_injective hinjOdd).congr (fun n ↦ ?_)
      simp only [Function.comp_apply, Real.dist_eq]
      rw [abs_sub_comm]
      congr 2 <;> omega
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)
  let aEven : Fin r → ℝ := fun j ↦ Classical.choose (heven j)
  let aOdd : Fin r → ℝ := fun j ↦ Classical.choose (hodd j)
  refine ⟨aEven, aOdd, tendsto_pi_nhds.2 ?_, tendsto_pi_nhds.2 ?_⟩
  · intro j
    exact Classical.choose_spec (heven j)
  · intro j
    exact Classical.choose_spec (hodd j)

end

end ProofProject
