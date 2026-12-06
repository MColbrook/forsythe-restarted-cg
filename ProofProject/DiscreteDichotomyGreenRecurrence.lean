module

public import ProofProject.TwoSidedSequenceGreen
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section


/-!
# Exact recurrence for a discrete dichotomy Green formula

This is the algebra behind the Lyapunov--Perron sum.  A stable evolution is
summed from the initial index forward, while a complementary evolution is
summed backward from infinity.  The diagonal projection terms add to the
identity, so the two sums solve the inhomogeneous recurrence exactly.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Evolution identities sufficient for the two-sided Green recurrence.
Indices start at zero; a physical initial index is introduced later simply by
shifting the step sequence. -/
structure DiscreteDichotomyEvolution (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  step : ℕ → E →L[ℝ] E
  stableProjection : E →L[ℝ] E
  terminalProjection : E →L[ℝ] E
  projection_sum : stableProjection + terminalProjection = 1
  stable : ℕ → ℕ → E →L[ℝ] E
  terminal : ℕ → ℕ → E →L[ℝ] E
  stable_succ : ∀ n k, k < n →
    step n ∘L stable n k = stable (n + 1) k
  stable_diagonal : ∀ n, stable (n + 1) n = stableProjection
  terminal_succ : ∀ n j,
    step n ∘L terminal n (n + 1 + j) = terminal (n + 1) (n + 1 + j)
  terminal_diagonal : ∀ n,
    step n ∘L terminal n n = terminalProjection

/-- Stable history in the Green formula. -/
def DiscreteDichotomyEvolution.stableValue
    (D : DiscreteDichotomyEvolution E) (forcing : ℕ → E) (n : ℕ) : E :=
  ∑ k ∈ Finset.range n, D.stable n k (forcing k)

/-- Terminal tail in the Green formula. -/
def DiscreteDichotomyEvolution.terminalValue
    (D : DiscreteDichotomyEvolution E) (forcing : ℕ → E) (n : ℕ) : E :=
  ∑' j, D.terminal n (n + j) (forcing (n + j))

/-- Stable history minus terminal tail. -/
def DiscreteDichotomyEvolution.greenValue
    (D : DiscreteDichotomyEvolution E) (forcing : ℕ → E) (n : ℕ) : E :=
  D.stableValue forcing n - D.terminalValue forcing n

/-- The finite stable history satisfies the forward recurrence with the
stable projection of the new forcing term. -/
theorem DiscreteDichotomyEvolution.stableValue_succ
    (D : DiscreteDichotomyEvolution E) (forcing : ℕ → E) (n : ℕ) :
    D.stableValue forcing (n + 1) =
      D.step n (D.stableValue forcing n) + D.stableProjection (forcing n) := by
  rw [DiscreteDichotomyEvolution.stableValue,
    DiscreteDichotomyEvolution.stableValue, Finset.sum_range_succ]
  congr 1
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [← D.stable_succ n k hkn]
    rfl
  · rw [D.stable_diagonal]

/-- The terminal tail satisfies the complementary backward recurrence. -/
theorem DiscreteDichotomyEvolution.step_terminalValue
    (D : DiscreteDichotomyEvolution E) (forcing : ℕ → E) (n : ℕ)
    (hsummable : ∀ m, Summable
      (fun j ↦ D.terminal m (m + j) (forcing (m + j)))) :
    D.step n (D.terminalValue forcing n) =
      D.terminalProjection (forcing n) + D.terminalValue forcing (n + 1) := by
  let tail : ℕ → E := fun j ↦
    D.terminal n (n + 1 + j) (forcing (n + 1 + j))
  have htail : Summable tail := by
    have hcomp := (hsummable n).comp_injective Nat.succ_injective
    apply hcomp.congr
    intro j
    dsimp only [tail, Function.comp_apply]
    congr 2 <;> omega
  have hsplit : D.terminalValue forcing n =
      D.terminal n n (forcing n) + ∑' j, tail j := by
    rw [DiscreteDichotomyEvolution.terminalValue]
    rw [(hsummable n).tsum_eq_zero_add]
    congr 1
    apply tsum_congr
    intro j
    dsimp only [tail]
    congr 2 <;> omega
  rw [hsplit, map_add]
  have hdiag : D.step n (D.terminal n n (forcing n)) =
      D.terminalProjection (forcing n) := by
    rw [← D.terminal_diagonal n]
    rfl
  rw [hdiag, D.step n |>.map_tsum htail]
  congr 1
  rw [DiscreteDichotomyEvolution.terminalValue]
  apply tsum_congr
  intro j
  dsimp only [tail]
  have happ := DFunLike.congr_fun (D.terminal_succ n j)
    (forcing (n + 1 + j))
  simpa only [ContinuousLinearMap.comp_apply] using happ

/-- The two-sided Green formula solves `e_{n+1} = A_n e_n + f_n`
exactly. -/
theorem DiscreteDichotomyEvolution.greenValue_succ
    (D : DiscreteDichotomyEvolution E) (forcing : ℕ → E) (n : ℕ)
    (hsummable : ∀ m, Summable
      (fun j ↦ D.terminal m (m + j) (forcing (m + j)))) :
    D.greenValue forcing (n + 1) =
      D.step n (D.greenValue forcing n) + forcing n := by
  have hs := D.stableValue_succ forcing n
  have ht := D.step_terminalValue forcing n hsummable
  have hproj : D.stableProjection (forcing n) +
      D.terminalProjection (forcing n) = forcing n := by
    have happ := DFunLike.congr_fun D.projection_sum (forcing n)
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] using happ
  rw [DiscreteDichotomyEvolution.greenValue,
    DiscreteDichotomyEvolution.greenValue, map_sub, hs]
  rw [ht]
  calc
    _ = D.step n (D.stableValue forcing n) -
          (D.terminalProjection (forcing n) +
            D.terminalValue forcing (n + 1)) +
          (D.stableProjection (forcing n) +
            D.terminalProjection (forcing n)) := by abel
    _ = _ := by rw [hproj]

end

end ProofProject
