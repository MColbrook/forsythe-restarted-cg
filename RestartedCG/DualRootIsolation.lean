module

public import RestartedCG.DualRootIsolationStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

theorem consecutiveNodalDerivativeSigns : ConsecutiveNodalDerivativeSigns := by
  classical
  intro S a b ha hb hab hconsecutive
  let E := (S.erase a).erase b
  have ha' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab.ne, ha⟩
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩
  have hEa : S.erase a = insert b E := (Finset.insert_erase hb').symm
  have hEb : S.erase b = insert a E := by
    change S.erase b = insert a ((S.erase a).erase b)
    have hSwap : (S.erase a).erase b = (S.erase b).erase a := by
      ext x
      simp only [Finset.mem_erase]
      tauto
    rw [hSwap, Finset.insert_erase ha']
  have hNa : a ∉ E := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hNb : b ∉ E := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hp : 0 < (∏ x ∈ E, (a - x)) * (∏ x ∈ E, (b - x)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxb, hx'⟩
    rcases Finset.mem_erase.mp hx' with ⟨hxa, hxS⟩
    rcases hconsecutive x hxS with h | h
    · have hxa' : x < a := lt_of_le_of_ne h hxa
      exact mul_pos (sub_pos.mpr hxa') (sub_pos.mpr (hxa'.trans hab))
    · have hxb' : b < x := lt_of_le_of_ne h hxb.symm
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans hxb')) (sub_neg.mpr hxb')
  change (Lagrange.nodal S id).derivative.eval (id a) *
    (Lagrange.nodal S id).derivative.eval (id b) < 0
  rw [Lagrange.eval_nodal_derivative_eval_node_eq ha, Lagrange.eval_nodal_derivative_eval_node_eq hb,
    Lagrange.eval_nodal, Lagrange.eval_nodal, hEa, hEb, Finset.prod_insert hNb, Finset.prod_insert hNa]
  simp only [id_eq]
  calc
    _ = ((a - b) * (b - a)) * ((∏ x ∈ E, (a - x)) * (∏ x ∈ E, (b - x))) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hab) (sub_pos.mpr hab)) hp

theorem dualGapSignChange : DualGapSignChange := by
  intro S a b K P w H ha hb hab hconsecutive hH hwa hwb hP h
  let D := (Lagrange.nodal S id).derivative
  have hSign : D.eval a * D.eval b < 0 :=
    consecutiveNodalDerivativeSigns S a b ha hb hab hconsecutive
  have ha' : D.eval a ≠ 0 := fun hz ↦ by simp only [hz, zero_mul, lt_self_iff_false] at hSign
  have hb' : D.eval b ≠ 0 := fun hz ↦ by simp only [hz, mul_zero, lt_self_iff_false] at hSign
  have hA : K.eval a = w a * P.eval a * D.eval a / H := by
    have he : w a * P.eval a = H * K.eval a / D.eval a := h a ha
    apply (eq_div_iff hH.ne').2
    have hx := (eq_div_iff ha').1 he
    linarith only [hx, mul_comm H (K.eval a)]
  have hB : K.eval b = w b * P.eval b * D.eval b / H := by
    have he : w b * P.eval b = H * K.eval b / D.eval b := h b hb
    apply (eq_div_iff hH.ne').2
    have hx := (eq_div_iff hb').1 he
    linarith only [hx, mul_comm H (K.eval b)]
  rw [hA, hB, div_mul_div_comm]
  apply div_neg_of_neg_of_pos _ (mul_pos hH hH)
  have he :
      w a * P.eval a * D.eval a * (w b * P.eval b * D.eval b) =
        (w a * w b) * (P.eval a * P.eval b) * (D.eval a * D.eval b) := by ring
  rw [he]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hwa hwb) hP) hSign

private theorem root_in_open_interval (P : ℝ[X]) (a b : ℝ)
    (hab : a < b) (h : P.eval a * P.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, P.IsRoot x := by
  have ha : P.eval a ≠ 0 := fun hz ↦ by simp only [hz, zero_mul, lt_self_iff_false] at h
  have hb : P.eval b ≠ 0 := fun hz ↦ by simp only [hz, mul_zero, lt_self_iff_false] at h
  have hc : ∃ x ∈ Set.Icc a b, P.eval x = 0 := by
    rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (intermediate_value_Icc' hab.le P.continuous.continuousOn)
        (show (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) from ⟨h₂.le, h₁.le⟩)
    · exact (intermediate_value_Icc hab.le P.continuous.continuousOn)
        (show (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval b) from ⟨h₁.le, h₂.le⟩)
  obtain ⟨x, hx, hz⟩ := hc
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hz⟩
  · exact fun h ↦ ha (h ▸ hz)
  · exact fun h ↦ hb (h ▸ hz)

theorem polynomialSignWindowIsolation.{u} : PolynomialSignWindowIsolation.{u} := by
  classical
  intro ι _ S l r P hgap hsep hP hsign
  let a (i : ι) := if hi : i ∈ S then (root_in_open_interval P (l i) (r i) (hgap i hi) (hsign i hi)).choose else 0
  have ha (i : ι) (hi : i ∈ S) : a i ∈ Set.Ioo (l i) (r i) ∧ P.IsRoot (a i) := by
    simpa only [a, dif_pos hi] using (root_in_open_interval P (l i) (r i) (hgap i hi) (hsign i hi)).choose_spec
  have haInj : Set.InjOn a (S : Set ι) := by
    intro i hi j hj hval
    by_contra hn
    have hj' := (ha j hj).1
    rw [← hval] at hj'
    exact Set.disjoint_left.mp (hsep i hi j hj hn) (ha i hi).1 hj'
  let roots := S.image a
  have hc : roots.card = S.card := Finset.card_image_of_injOn haInj
  have hsub : roots.val ⊆ P.roots := by
    intro x hx
    change x ∈ roots at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots hP.monic.ne_zero).mpr (ha i hi).2
  have hLe := Finset.val_le_iff_val_subset.mpr hsub
  have heq : roots.val = P.roots := by
    apply Multiset.eq_of_le_of_card_le hLe
    exact (Polynomial.card_roots' _).trans (by rw [hP.natDegree_eq]; exact hc.symm.le)
  have hCard : P.roots.card = P.natDegree := by rw [← heq, hP.natDegree_eq]; exact hc
  have hFactor : P = ∏ i ∈ S, (X - C (a i)) := by
    calc
      P = ∏ x ∈ roots, (X - C x) := by
        have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP.monic hCard
        rw [← heq] at hp
        exact hp.symm
      _ = _ := Finset.prod_image (fun _ hi _ hj hij ↦ haInj hi hj hij)
  refine ⟨a, ha, hFactor, fun i hi x hx ↦ ⟨?_, fun hh ↦ hh ▸ (ha i hi).2⟩⟩
  intro hr
  have hx' : x ∈ roots := by
    change x ∈ roots.val
    rw [heq]
    exact (mem_roots hP.monic.ne_zero).mpr hr
  obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp hx'
  by_cases hji : j = i
  · simpa only [hji] using hval.symm
  · exact (Set.disjoint_left.mp (hsep j hj i hi hji) (ha j hj).1 (hval ▸ hx)).elim

end RestartedCG
