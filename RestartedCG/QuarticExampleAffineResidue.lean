module

public import RestartedCG.QuarticExampleAffineResidueStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedCoreNodalDerivativeNeZero (nodes : Fin 6 → ℝ) (hn : Function.Injective nodes)
    (i : Fin 6) : prescribedCoreNodalDerivative nodes i ≠ 0 := by
  have h := Lagrange.nodalWeight_ne_zero (s := (Finset.univ : Finset (Fin 6)))
    (v := nodes) hn.injOn (Finset.mem_univ i)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
  intro hz
  unfold prescribedCoreNodalDerivative at hz
  rw [hz, inv_zero] at h
  exact h rfl

theorem prescribedAffineCoreResidue : PrescribedAffineCoreResidue := by
  intro nodes residues hn hmoment
  let D := prescribedCoreNodalDerivative nodes
  let m := prescribedResidueSlope nodes residues
  let b := prescribedResidueIntercept nodes residues
  let P : Polynomial ℝ := C m * X + C b
  let δ : Fin 6 → ℝ := fun i ↦ residues i - P.eval (nodes i) / D i
  have hD := prescribedCoreNodalDerivativeNeZero nodes hn
  have heval (t : ℝ) : P.eval t = m * t + b := by simp [P]
  have hden : nodes 1 - nodes 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ (by decide : (1 : Fin 6) ≠ 0) (hn h)
  have h0 : δ 0 = 0 := by
    dsimp only [δ]
    rw [heval]
    change residues 0 - (m * nodes 0 + (residues 0 * D 0 - m * nodes 0)) / D 0 = 0
    rw [show m * nodes 0 + (residues 0 * D 0 - m * nodes 0) = residues 0 * D 0 by ring,
      mul_div_cancel_right₀ _ (hD 0), sub_self]
  have h1 : δ 1 = 0 := by
    dsimp only [δ]
    rw [heval]
    change residues 1 - (m * nodes 1 + (residues 0 * D 0 - m * nodes 0)) / D 1 = 0
    have hm : m * (nodes 1 - nodes 0) = residues 1 * D 1 - residues 0 * D 0 := by
      exact div_mul_cancel₀ _ hden
    have he : m * nodes 1 + (residues 0 * D 0 - m * nodes 0) = residues 1 * D 1 := by
      linarith only [hm]
    rw [he, mul_div_cancel_right₀ _ (hD 1), sub_self]
  have hP : P.natDegree ≤ 1 := by
    calc
      _ ≤ max (C m * X : Polynomial ℝ).natDegree (C b).natDegree := natDegree_add_le _ _
      _ ≤ 1 := max_le ((natDegree_C_mul_le m (X : Polynomial ℝ)).trans (by simp)) (by simp)
  have hδ (p : Polynomial ℝ) (hp : p.natDegree < 4) :
      ∑ i, δ i * p.eval (nodes i) = 0 := by
    have hdeg : (P * p).natDegree < 5 :=
      natDegree_mul_le.trans_lt (by omega)
    have hsum := sum_eval_div_nodal_derivative_eq_zero nodes hn hdeg
    calc
      _ = (∑ i, residues i * p.eval (nodes i)) -
          ∑ i, (P * p).eval (nodes i) / D i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [δ, eval_mul]
        ring
      _ = _ := by rw [hmoment p hp]; exact sub_eq_zero.mpr hsum.symm
  let tail (i : Fin 4) := nodes i.succ.succ
  have htail : Function.Injective tail := by
    intro i j h
    exact Fin.succ_injective _ (Fin.succ_injective _ (hn h))
  have ht (j : Fin 4) : δ j.succ.succ = 0 := by
    let p := Lagrange.interpolate Finset.univ tail (Pi.single j (1 : ℝ))
    have hdeg := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin 4)))
      (Pi.single j (1 : ℝ)) htail.injOn
    have hp : p.natDegree < 4 := by
      by_cases hp₀ : p = 0
      · simp [hp₀]
      · have hh : p.degree < (4 : WithBot ℕ) := by simpa [p] using hdeg
        rw [degree_eq_natDegree hp₀] at hh
        exact_mod_cast hh
    have htest (i : Fin 4) : p.eval (tail i) = (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i :=
      Lagrange.eval_interpolate_at_node _ htail.injOn (Finset.mem_univ i)
    have h := hδ p hp
    have h1' : δ ((0 : Fin 5).succ) = 0 := h1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [h0, h1', zero_mul, zero_add] at h
    change (∑ i : Fin 4, δ i.succ.succ * p.eval (tail i)) = 0 at h
    simp only [htest] at h
    rwa [show (∑ i : Fin 4, δ i.succ.succ * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i) =
      δ j.succ.succ by simp [Pi.single_apply, mul_ite, eq_comm]] at h
  have hAll (i : Fin 6) : δ i = 0 := Fin.cases h0 (Fin.cases h1 ht) i
  intro i
  have h := sub_eq_zero.mp (hAll i)
  change residues i * D i = m * nodes i + b
  rw [show residues i = P.eval (nodes i) / D i from h, div_mul_cancel₀ _ (hD i), heval]

end ForsytheCG