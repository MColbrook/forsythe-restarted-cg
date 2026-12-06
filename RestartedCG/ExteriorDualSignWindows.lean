module

public import RestartedCG.ExteriorDualSignWindowsStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

private theorem boundedDegreeFixedEvalTendsto
    (m : ℕ) (p : ℕ → ℝ[X]) (q : ℝ[X]) (x : ℝ)
    (hp : ∀ n, (p n).natDegree ≤ m) (hq : q.natDegree ≤ m)
    (h : ∀ j, Tendsto (fun n ↦ (p n).coeff j) atTop (𝓝 (q.coeff j))) :
    Tendsto (fun n ↦ (p n).eval x) atTop (𝓝 (q.eval x)) := by
  have hp' (n : ℕ) := (p n).eval_eq_sum_range' (Nat.lt_succ_of_le (hp n)) x
  rw [q.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x]
  simp only [hp']
  exact tendsto_finsetSum _ fun j _ ↦ (h j).mul_const _

theorem exteriorDualSignWindows : ExteriorDualSignWindows := by
  classical
  intro A p a b c d l r hp hwidth hseparated haway hsub
  apply (eventually_all_finset A).mpr
  intro g hg
  by_contra h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨ψ, ρ, σ, hψ, hρ, hσ, hlim⟩ := hsub φ hφ
  let Q := Lagrange.nodal A id * (X - C ρ) * (X - C σ)
  have hQ : Q.natDegree ≤ A.card + 2 := by
    dsimp only [Q]
    calc
      _ ≤ ((Lagrange.nodal A id) * (X - C ρ)).natDegree + (X - C σ).natDegree :=
        natDegree_mul_le
      _ ≤ ((Lagrange.nodal A id).natDegree + (X - C ρ).natDegree) + (X - C σ).natDegree :=
        Nat.add_le_add_right natDegree_mul_le _
      _ = _ := by rw [Lagrange.natDegree_nodal, natDegree_X_sub_C, natDegree_X_sub_C]
  have hl := boundedDegreeFixedEvalTendsto _ _ Q (l g) (fun n ↦ hp _) hQ hlim
  have hr := boundedDegreeFixedEvalTendsto _ _ Q (r g) (fun n ↦ hp _) hQ hlim
  have hNondeg : 0 ≤ Q.eval (l g) * Q.eval (r g) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hl.mul hr) (fun n ↦ le_of_not_gt (hbad (ψ n)))
  have hProdPos (z : ℝ) (hz : z < l g ∨ r g < z) : 0 < (l g - z) * (r g - z) := by
    rcases hz with hLeft | hRight
    · exact mul_pos (sub_pos.mpr hLeft)
        (sub_pos.mpr (hLeft.trans ((hwidth g hg).1.trans (hwidth g hg).2)))
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (((hwidth g hg).1.trans (hwidth g hg).2).trans hRight))
        (sub_neg.mpr hRight)
  have hρ' : ρ < l g ∨ r g < ρ := (haway g hg).1.elim
    (fun h₁ ↦ Or.inr (h₁.trans_le hρ.1)) (fun h₂ ↦ Or.inl (hρ.2.trans_lt h₂))
  have hσ' : σ < l g ∨ r g < σ := (haway g hg).2.elim
    (fun h₁ ↦ Or.inr (h₁.trans_le hσ.1)) (fun h₂ ↦ Or.inl (hσ.2.trans_lt h₂))
  have hE : 0 < (∏ z ∈ A.erase g, (l g - z)) * (∏ z ∈ A.erase g, (r g - z)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_pos fun z hz ↦ hProdPos z
      (hseparated g hg z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1)
  have hNodal (x : ℝ) :
      (Lagrange.nodal A id).eval x = (x - g) * ∏ z ∈ A.erase g, (x - z) := by
    rw [Lagrange.eval_nodal]
    simp only [id_eq]
    exact (Finset.mul_prod_erase A _ hg).symm
  have hL : (l g - g) * (r g - g) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr (hwidth g hg).1) (sub_pos.mpr (hwidth g hg).2)
  have hNeg : Q.eval (l g) * Q.eval (r g) < 0 := by
    simp only [Q, eval_mul, eval_sub, eval_X, eval_C, hNodal]
    calc
      _ = ((l g - g) * (r g - g)) *
          (((∏ z ∈ A.erase g, (l g - z)) * (∏ z ∈ A.erase g, (r g - z))) *
            (((l g - ρ) * (r g - ρ)) * ((l g - σ) * (r g - σ)))) := by ring
      _ < 0 := mul_neg_of_neg_of_pos hL (mul_pos hE (mul_pos (hProdPos ρ hρ') (hProdPos σ hσ')))
  exact hNeg.not_ge hNondeg

theorem sixNodeGapLimitUniqueness : SixNodeGapLimitUniqueness := by
  classical
  intro A a b c d ρ σ hbc hρ hσ hA Q
  have hEval (x : ℝ) :
      Q.IsRoot x ↔ x ∈ A ∨ x = ρ ∨ x = σ := by
    have hzero : (Lagrange.nodal A id).eval x = 0 ↔ x ∈ A := by
      rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨i, hi, he⟩
        have hz : x = i := sub_eq_zero.mp he
        simpa only [hz] using hi
      · exact fun hx ↦ ⟨x, hx, sub_self _⟩
    change Q.eval x = 0 ↔ _
    simp only [Q, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero, hzero, or_assoc]
  constructor
  · intro x hx
    rw [hEval]
    constructor
    · rintro (hg | hr | hσ')
      · exact ((hA x hg).1 hx).elim
      · exact hr
      · exact ((hx.2.trans_lt (hbc.trans_le hσ.1)).ne hσ').elim
    · exact fun h ↦ Or.inr (Or.inl h)
  · intro x hx
    rw [hEval]
    constructor
    · rintro (hg | hr | hσ')
      · exact ((hA x hg).2 hx).elim
      · exact ((hρ.2.trans_lt (hbc.trans_le hx.1)).ne hr.symm).elim
      · exact hσ'
    · exact fun h ↦ Or.inr (Or.inr h)

end RestartedCG
