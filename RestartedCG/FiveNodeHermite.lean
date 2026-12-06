module

public import RestartedCG.FiveNodeHermiteStatement
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section


namespace RestartedCG

open Polynomial Filter Set
open scoped Topology

/-- A polynomial of degree at most the number of its distinct prescribed
zeros is a scalar multiple of their nodal polynomial. -/
theorem eq_constant_mul_nodal (J : Finset ℝ) (P : ℝ[X])
    (hdeg : P.natDegree ≤ J.card) (hzero : ∀ e ∈ J, P.eval e = 0) :
    ∃ c : ℝ, P = C c * Lagrange.nodal J id := by
  classical
  let D : ℝ[X] := Lagrange.nodal J id
  have hDvd : D ∣ P := by
    dsimp only [D]
    rw [Lagrange.nodal_eq]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact pairwise_coprime_X_sub_C (s := id) Function.injective_id hab
    · intro a ha
      exact dvd_iff_isRoot.mpr (hzero a ha)
  obtain ⟨R, hR⟩ := hDvd
  have hRdeg : R.natDegree ≤ 0 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [hR, natDegree_mul (Lagrange.nodal_ne_zero (s := J) (v := id)) hR0] at hdeg
      simp only [Lagrange.natDegree_nodal] at hdeg
      omega
  refine ⟨R.coeff 0, ?_⟩
  calc
    P = D * R := hR
    _ = D * C (R.coeff 0) := congrArg (D * ·) (eq_C_of_natDegree_le_zero hRdeg)
    _ = C (R.coeff 0) * Lagrange.nodal J id := mul_comm _ _

theorem fiveNodeHermite : fiveNodeHermiteStatement := by
  intro J α ξ P
  dsimp only
  intro hdeg hξzero hzero hmatch hξcont hξder hsign
  classical
  let D : ℝ[X] := Lagrange.nodal J id
  obtain ⟨c, hc⟩ := eq_constant_mul_nodal J P hdeg (fun e he ↦ (hzero e he).trans (hξzero e he))
  change P = C c * D at hc
  change (∀ᶠ z in 𝓝[≠] α, ξ z / D.eval z ≤ 0) at hsign
  have hcoefDer (ha : α ∈ J) : D.derivative.eval α ≠ 0 ∧ c = P.derivative.eval α / D.derivative.eval α := by
    have hD' : D.derivative.eval α ≠ 0 := by
      dsimp only [D]
      have hder := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) ha
      simp only [id_eq] at hder
      rw [hder]
      exact Lagrange.eval_nodal_not_at_node (fun i hi ↦ (Finset.mem_erase.mp hi).1.symm)
    have hP' : P.derivative.eval α = c * D.derivative.eval α := by
      rw [hc, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    exact ⟨hD', by rw [hP', mul_div_cancel_right₀ _ hD']⟩
  have hcoefVal (ha : α ∉ J) : D.eval α ≠ 0 ∧ c = ξ α / D.eval α := by
    have hD : D.eval α ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i hi h ↦ ha (h ▸ hi))
    have hP : ξ α = c * D.eval α := by rw [← hmatch, hc, eval_mul, eval_C]
    exact ⟨hD, by rw [hP, mul_div_cancel_right₀ _ hD]⟩
  have hlim : Tendsto (fun z ↦ ξ z / D.eval z) (𝓝[≠] α) (𝓝 c) := by
    by_cases ha : α ∈ J
    · have hDzero : D.eval α = 0 := Lagrange.eval_nodal_at_node (v := id) ha
      rw [(hcoefDer ha).2]
      refine ((hξder ha).tendsto_slope.div (D.hasDerivAt α).tendsto_slope (hcoefDer ha).1).congr' ?_
      have hpunc : ∀ᶠ z in 𝓝[≠] α, z ≠ α := by
        filter_upwards [show ∀ᶠ z in 𝓝[≠] α, z ∈ ({α} : Set ℝ)ᶜ from self_mem_nhdsWithin] with z hz
        exact hz
      filter_upwards [hpunc] with z hz
      change slope ξ α z / slope (fun y ↦ D.eval y) α z = ξ z / D.eval z
      rw [slope_def_field, slope_def_field, hξzero α ha, hDzero, sub_zero, sub_zero,
        div_div_div_cancel_right₀ (sub_ne_zero.mpr hz)]
    · rw [(hcoefVal ha).2]
      exact ((hξcont.div (D.hasDerivAt α).continuousAt (hcoefVal ha).1).tendsto).mono_left nhdsWithin_le_nhds
  have hcSign := le_of_tendsto hlim hsign
  refine ⟨c, hc, hcSign, hlim, hcoefDer, hcoefVal, fun g hg ↦ ?_⟩
  rw [hc, eval_mul, eval_C]
  exact mul_nonpos_of_nonpos_of_nonneg hcSign hg

end RestartedCG

#print axioms RestartedCG.fiveNodeHermite
