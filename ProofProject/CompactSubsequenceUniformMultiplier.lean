module

public import ProofProject.SixNodeCompletionFixedForwardCompactness

@[expose] public section


/-!
# Uniform constants from clusterwise subsequence estimates

Several completion-tail Taylor estimates are naturally proved after passing
to a convergent subsequence of simplex weights.  The local Taylor constant
may depend on the limiting weight and on the chosen subsequence.  This file
records the compactness argument which nevertheless produces one eventual
constant for the original sequence.

The point is quantitative: a failure of every uniform constant permits a
subsequence on which the required multiplier tends to infinity.  A
convergent subsubsequence then contradicts its finite local constant.
-/

namespace ProofProject

noncomputable section

open Filter Set
open Asymptotics
open scoped Topology

/-- If every convergent subsequence of a simplex-valued sequence admits an
eventual bound `a <= C * b` (with a subsequence-dependent finite `C`), then
the original sequence admits one eventual uniform constant.  Only
nonnegativity of `b` is used; in the completion application `b` is the
square of the energy defect. -/
theorem exists_eventually_mul_bound_of_convergent_simplex_subsequence_bounds
    {z : ℕ → Fin 6 → ℝ} {a b : ℕ → ℝ}
    (hz : ∀ n, z n ∈ stdSimplex ℝ (Fin 6))
    (hb : ∀ n, 0 ≤ b n)
    (hlocal : ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
      StrictMono phi →
      Tendsto (fun n ↦ z (phi n)) atTop (nhds base) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        a (phi n) ≤ C * b (phi n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, a n ≤ C * b n := by
  by_contra hnot
  have hno (C : ℝ) (hC : 0 ≤ C) :
      ¬ ∀ᶠ n in atTop, a n ≤ C * b n := by
    intro hCbound
    exact hnot ⟨C, hC, hCbound⟩
  have hchoose (m M : ℕ) : ∃ n : ℕ, M ≤ n ∧
      (m : ℝ) * b n < a n := by
    have hfrequent : ∃ᶠ n in atTop,
        ¬ a n ≤ (m : ℝ) * b n :=
      not_eventually.mp (hno (m : ℝ) (Nat.cast_nonneg m))
    rw [frequently_atTop] at hfrequent
    obtain ⟨n, hnM, hn⟩ := hfrequent M
    exact ⟨n, hnM, lt_of_not_ge hn⟩
  choose next hnext hviolate using hchoose
  let phi : ℕ → ℕ :=
    Nat.rec (next 0 0) (fun m previous ↦ next (m + 1) (previous + 1))
  have hphiStep (m : ℕ) : phi m < phi (m + 1) := by
    change phi m < next (m + 1) (phi m + 1)
    exact (Nat.lt_succ_self _).trans_le (hnext (m + 1) (phi m + 1))
  have hphi : StrictMono phi := strictMono_nat_of_lt_succ hphiStep
  have hviolatePhi (m : ℕ) :
      (m : ℝ) * b (phi m) < a (phi m) := by
    cases m with
    | zero => exact hviolate 0 0
    | succ m => exact hviolate (m + 1) (phi m + 1)
  obtain ⟨base, _hbase, psi, hpsi, hzSub⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).tendsto_subseq
      (fun n ↦ hz (phi n))
  let theta : ℕ → ℕ := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  have hzTheta : Tendsto (fun n ↦ z (theta n)) atTop
      (nhds base) := by
    simpa only [theta, Function.comp_def, Function.comp_assoc] using hzSub
  obtain ⟨C, hC, hbound⟩ := hlocal theta base htheta hzTheta
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let n := max N m
  have hnN : N ≤ n := le_max_left _ _
  have hmn : m ≤ n := le_max_right _ _
  have hnpsi : n ≤ psi n := StrictMono.id_le hpsi n
  have hCpsi : C < (psi n : ℝ) := by
    exact hm.trans_le (by exact_mod_cast hmn.trans hnpsi)
  have hbTheta : 0 ≤ b (theta n) := hb _
  have hcoefficient : C * b (theta n) ≤
      (psi n : ℝ) * b (theta n) :=
    mul_le_mul_of_nonneg_right hCpsi.le hbTheta
  have hbad : (psi n : ℝ) * b (theta n) < a (theta n) := by
    simpa only [theta, Function.comp_apply] using hviolatePhi (psi n)
  exact (not_lt_of_ge ((hN n hnN).trans hcoefficient)) hbad

/-- A continuity-rate analogue of the preceding compactness principle.
If the pullback of `a` is little-o of the pullback of `b` along every
convergent subsequence of simplex weights, then `a = o(b)` on the original
sequence.  This is the sequential compactness step used when a local
boundary chart supplies continuity, but no uniform quadratic constant. -/
theorem isLittleO_of_convergent_simplex_subsequence_isLittleO
    {z : ℕ → Fin 6 → ℝ} {a b : ℕ → ℝ}
    (hz : ∀ n, z n ∈ stdSimplex ℝ (Fin 6))
    (hlocal : ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
      StrictMono phi →
      Tendsto (fun n ↦ z (phi n)) atTop (nhds base) →
      (fun n ↦ a (phi n)) =o[atTop] (fun n ↦ b (phi n))) :
    a =o[atTop] b := by
  apply IsLittleO.of_bound
  intro epsilon hepsilon
  by_contra hnot
  have hfrequent : ∃ᶠ n in atTop,
      ¬ ‖a n‖ ≤ epsilon * ‖b n‖ :=
    not_eventually.mp hnot
  have hchoose (M : ℕ) : ∃ n : ℕ, M ≤ n ∧
      epsilon * ‖b n‖ < ‖a n‖ := by
    rw [frequently_atTop] at hfrequent
    obtain ⟨n, hnM, hn⟩ := hfrequent M
    exact ⟨n, hnM, lt_of_not_ge hn⟩
  choose next hnext hviolate using hchoose
  let phi : ℕ → ℕ :=
    Nat.rec (next 0) (fun _ previous ↦ next (previous + 1))
  have hphiStep (m : ℕ) : phi m < phi (m + 1) := by
    change phi m < next (phi m + 1)
    exact (Nat.lt_succ_self _).trans_le (hnext (phi m + 1))
  have hphi : StrictMono phi := strictMono_nat_of_lt_succ hphiStep
  have hviolatePhi (m : ℕ) :
      epsilon * ‖b (phi m)‖ < ‖a (phi m)‖ := by
    cases m with
    | zero => exact hviolate 0
    | succ m => exact hviolate (phi m + 1)
  obtain ⟨base, _hbase, psi, hpsi, hzSub⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).tendsto_subseq
      (fun n ↦ hz (phi n))
  let theta : ℕ → ℕ := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  have hzTheta : Tendsto (fun n ↦ z (theta n)) atTop
      (nhds base) := by
    simpa only [theta, Function.comp_def, Function.comp_assoc] using hzSub
  have hbound := (hlocal theta base htheta hzTheta).bound hepsilon
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hbad : epsilon * ‖b (theta N)‖ < ‖a (theta N)‖ := by
    simpa only [theta, Function.comp_apply] using hviolatePhi (psi N)
  exact (not_lt_of_ge (hN N le_rfl)) hbad

end

end ProofProject
