module

public import Mathlib

@[expose] public section


/-!
# Abstract logarithmic-cocycle contradiction

These lemmas separate the order/topology endpoint of the neutral-mode argument
from the restart-specific algebra producing the cocycle increment.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

/-- An eventually nondecreasing real sequence has no subsequence tending to
`-∞`. -/
theorem false_of_eventually_nonneg_increment_and_subseq_tendsto_atBot
    {J : ℕ → ℝ} {φ : ℕ → ℕ}
    (hmono : ∀ᶠ n in atTop, 0 ≤ J (n + 1) - J n)
    (hφ : StrictMono φ)
    (hbot : Tendsto (fun n ↦ J (φ n)) atTop atBot) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmono
  have htailAdd : ∀ k, J N ≤ J (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hs := hN (N + k) (by omega)
        have hstep : J (N + k) ≤ J (N + (k + 1)) := by
          rw [show N + (k + 1) = (N + k) + 1 by omega]
          linarith
        exact ih.trans hstep
  have htail : ∀ n, N ≤ n → J N ≤ J n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact htailAdd k
  have hφlate : ∀ᶠ n in atTop, N ≤ φ n :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop N)
  have hbelow : ∀ᶠ n in atTop, J N ≤ J (φ n) :=
    hφlate.mono fun n hn ↦ htail (φ n) hn
  have hstrict : ∀ᶠ n in atTop, J (φ n) < J N - 1 :=
    hbot.eventually (eventually_lt_atBot (J N - 1))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hbelow
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hstrict
  have hlo := hK₀ (max K₀ K₁) (le_max_left _ _)
  have hhi := hK₁ (max K₀ K₁) (le_max_right _ _)
  linarith

/-- If one positive weight tends to zero while finitely many core weights tend
to positive limits, the associated logarithmic cocycle tends to `-∞`. -/
theorem weighted_log_cocycle_tendsto_atBot
    {S : Finset ι} {w : ℕ → ι → ℝ} {Lambda wStar : ι → ℝ}
    {external : ι}
    (hext : Tendsto (fun n ↦ w n external) atTop (nhds 0))
    (hextPos : ∀ n, 0 < w n external)
    (hcore : ∀ j ∈ S, Tendsto (fun n ↦ w n j) atTop (nhds (wStar j)))
    (hcorePos : ∀ j ∈ S, 0 < wStar j) :
    Tendsto
      (fun n ↦ Real.log (w n external) +
        ∑ j ∈ S, Lambda j * Real.log (w n j))
      atTop atBot := by
  have hextWithin : Tendsto (fun n ↦ w n external) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hext, Eventually.of_forall fun n ↦ hextPos n⟩
  have hextLog : Tendsto (fun n ↦ Real.log (w n external)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hextWithin
  have hcoreLog (j : ι) (hj : j ∈ S) :
      Tendsto (fun n ↦ Lambda j * Real.log (w n j)) atTop
        (nhds (Lambda j * Real.log (wStar j))) := by
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_log (hcorePos j hj).ne').tendsto.comp (hcore j hj))
  have hsum : Tendsto
      (fun n ↦ ∑ j ∈ S, Lambda j * Real.log (w n j)) atTop
      (nhds (∑ j ∈ S, Lambda j * Real.log (wStar j))) :=
    tendsto_finsetSum S hcoreLog
  exact hextLog.atBot_add hsum

end

end ProofProject
