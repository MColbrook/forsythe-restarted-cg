module

public import RestartedCG.SixNodeOuterLagrangeStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

theorem sixNodeOuterLagrangeSigns : SixNodeOuterLagrangeSigns := by
  intro e g he D L hD
  have hpos (i j : Fin 6) (h : j < i) : 0 < e i - e j := sub_pos.mpr (he h)
  have hneg (i j : Fin 6) (h : i < j) : e i - e j < 0 := sub_neg.mpr (he h)
  have hd0 : D.derivative.eval (e 0) < 0 := by
    have hs : Finset.univ.erase (0 : Fin 6) = {1, 2, 3, 4, 5} := by decide
    change (Lagrange.nodal Finset.univ e).derivative.eval (e 0) < 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ _), Lagrange.eval_nodal, hs]
    change (e 0 - e 1) * ((e 0 - e 2) * ((e 0 - e 3) * ((e 0 - e 4) * ((e 0 - e 5) * (1))))) < 0
    rw [mul_one]
    exact (mul_neg_of_neg_of_pos (hneg 0 1 (by decide))
        (mul_pos_of_neg_of_neg (hneg 0 2 (by decide))
          (mul_neg_of_neg_of_pos (hneg 0 3 (by decide))
            (mul_pos_of_neg_of_neg (hneg 0 4 (by decide)) (hneg 0 5 (by decide))))))
  have hd1 : 0 < D.derivative.eval (e 1) := by
    have hs : Finset.univ.erase (1 : Fin 6) = {0, 2, 3, 4, 5} := by decide
    change 0 < (Lagrange.nodal Finset.univ e).derivative.eval (e 1)
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ _), Lagrange.eval_nodal, hs]
    change 0 < (e 1 - e 0) * ((e 1 - e 2) * ((e 1 - e 3) * ((e 1 - e 4) * ((e 1 - e 5) * (1)))))
    rw [mul_one]
    exact (mul_pos (hpos 1 0 (by decide))
        (mul_pos_of_neg_of_neg (hneg 1 2 (by decide))
          (mul_neg_of_neg_of_pos (hneg 1 3 (by decide))
            (mul_pos_of_neg_of_neg (hneg 1 4 (by decide)) (hneg 1 5 (by decide))))))
  have hd2 : D.derivative.eval (e 2) < 0 := by
    have hs : Finset.univ.erase (2 : Fin 6) = {0, 1, 3, 4, 5} := by decide
    change (Lagrange.nodal Finset.univ e).derivative.eval (e 2) < 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ _), Lagrange.eval_nodal, hs]
    change (e 2 - e 0) * ((e 2 - e 1) * ((e 2 - e 3) * ((e 2 - e 4) * ((e 2 - e 5) * (1))))) < 0
    rw [mul_one]
    exact (mul_neg_of_pos_of_neg (hpos 2 0 (by decide))
        (mul_neg_of_pos_of_neg (hpos 2 1 (by decide))
          (mul_neg_of_neg_of_pos (hneg 2 3 (by decide))
            (mul_pos_of_neg_of_neg (hneg 2 4 (by decide)) (hneg 2 5 (by decide))))))
  have hd3 : 0 < D.derivative.eval (e 3) := by
    have hs : Finset.univ.erase (3 : Fin 6) = {0, 1, 2, 4, 5} := by decide
    change 0 < (Lagrange.nodal Finset.univ e).derivative.eval (e 3)
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ _), Lagrange.eval_nodal, hs]
    change 0 < (e 3 - e 0) * ((e 3 - e 1) * ((e 3 - e 2) * ((e 3 - e 4) * ((e 3 - e 5) * (1)))))
    rw [mul_one]
    exact (mul_pos (hpos 3 0 (by decide))
        (mul_pos (hpos 3 1 (by decide))
          (mul_pos (hpos 3 2 (by decide))
            (mul_pos_of_neg_of_neg (hneg 3 4 (by decide)) (hneg 3 5 (by decide))))))
  have hd4 : D.derivative.eval (e 4) < 0 := by
    have hs : Finset.univ.erase (4 : Fin 6) = {0, 1, 2, 3, 5} := by decide
    change (Lagrange.nodal Finset.univ e).derivative.eval (e 4) < 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ _), Lagrange.eval_nodal, hs]
    change (e 4 - e 0) * ((e 4 - e 1) * ((e 4 - e 2) * ((e 4 - e 3) * ((e 4 - e 5) * (1))))) < 0
    rw [mul_one]
    exact (mul_neg_of_pos_of_neg (hpos 4 0 (by decide))
        (mul_neg_of_pos_of_neg (hpos 4 1 (by decide))
          (mul_neg_of_pos_of_neg (hpos 4 2 (by decide))
            (mul_neg_of_pos_of_neg (hpos 4 3 (by decide)) (hneg 4 5 (by decide))))))
  have hd5 : 0 < D.derivative.eval (e 5) := by
    have hs : Finset.univ.erase (5 : Fin 6) = {0, 1, 2, 3, 4} := by decide
    change 0 < (Lagrange.nodal Finset.univ e).derivative.eval (e 5)
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ _), Lagrange.eval_nodal, hs]
    change 0 < (e 5 - e 0) * ((e 5 - e 1) * ((e 5 - e 2) * ((e 5 - e 3) * ((e 5 - e 4) * (1)))))
    rw [mul_one]
    exact (mul_pos (hpos 5 0 (by decide))
        (mul_pos (hpos 5 1 (by decide))
          (mul_pos (hpos 5 2 (by decide))
            (mul_pos (hpos 5 3 (by decide)) (hpos 5 4 (by decide))))))
  have hLneg (i : Fin 6) (h : 0 < (g - e i) * D.derivative.eval (e i)) : L i < 0 :=
    div_neg_of_neg_of_pos hD h
  have hLpos (i : Fin 6) (h : (g - e i) * D.derivative.eval (e i) < 0) : 0 < L i :=
    div_pos_of_neg_of_neg hD h
  constructor
  · rintro ⟨hleft, hright⟩ i
    have hgp : 0 < g - e 0 := sub_pos.mpr hleft
    have hgn (i : Fin 6) (hi : 1 ≤ i) : g - e i < 0 :=
      sub_neg.mpr (hright.trans_le (he.monotone hi))
    fin_cases i
    · exact iff_of_false ((hLpos 0 (mul_neg_of_pos_of_neg hgp hd0)).not_gt) (by decide)
    · exact iff_of_false ((hLpos 1 (mul_neg_of_neg_of_pos (hgn 1 (by decide)) hd1)).not_gt) (by decide)
    · exact iff_of_true (hLneg 2 (mul_pos_of_neg_of_neg (hgn 2 (by decide)) hd2)) (by decide)
    · exact iff_of_false ((hLpos 3 (mul_neg_of_neg_of_pos (hgn 3 (by decide)) hd3)).not_gt) (by decide)
    · exact iff_of_true (hLneg 4 (mul_pos_of_neg_of_neg (hgn 4 (by decide)) hd4)) (by decide)
    · exact iff_of_false ((hLpos 5 (mul_neg_of_neg_of_pos (hgn 5 (by decide)) hd5)).not_gt) (by decide)
  · rintro ⟨hleft, hright⟩ i
    have hgp (i : Fin 6) (hi : i ≤ 4) : 0 < g - e i :=
      sub_pos.mpr ((he.monotone hi).trans_lt hleft)
    have hgn : g - e 5 < 0 := sub_neg.mpr hright
    fin_cases i
    · exact iff_of_false ((hLpos 0 (mul_neg_of_pos_of_neg (hgp 0 (by decide)) hd0)).not_gt) (by decide)
    · exact iff_of_true (hLneg 1 (mul_pos (hgp 1 (by decide)) hd1)) (by decide)
    · exact iff_of_false ((hLpos 2 (mul_neg_of_pos_of_neg (hgp 2 (by decide)) hd2)).not_gt) (by decide)
    · exact iff_of_true (hLneg 3 (mul_pos (hgp 3 (by decide)) hd3)) (by decide)
    · exact iff_of_false ((hLpos 4 (mul_neg_of_pos_of_neg (hgp 4 (by decide)) hd4)).not_gt) (by decide)
    · exact iff_of_false ((hLpos 5 (mul_neg_of_neg_of_pos hgn hd5)).not_gt) (by decide)

theorem vanishingWeightWithNegativeExponent.{u} : VanishingWeightWithNegativeExponent.{u} := by
  intro ι _ a W w g c hc hw hW hg hLower
  refine ⟨fun n i ha ↦ Real.rpow_le_one (hw n i).1.le (hw n i).2 ha, ?_⟩
  by_contra! hz
  have hrpow (i : ι) : Tendsto (fun n ↦ w n i ^ a i) atTop (𝓝 (W i ^ a i)) := by
    have hnonzero : W i ≠ 0 ∨ 0 ≤ a i := by
      by_cases ha : a i < 0
      · exact Or.inl (hz i ha)
      · exact Or.inr (not_lt.mp ha)
    exact (Real.continuousAt_rpow_const (W i) (a i) hnonzero).tendsto.comp (hW i)
  have hprod : Tendsto (fun n ↦ ∏ i, w n i ^ a i) atTop (𝓝 (∏ i, W i ^ a i)) :=
    tendsto_finsetProd _ (fun i _ ↦ hrpow i)
  have htotal : Tendsto (fun n ↦ g n * ∏ i, w n i ^ a i) atTop (𝓝 0) := by
    simpa only [zero_mul] using hg.mul hprod
  exact (not_le_of_gt hc) (le_of_tendsto_of_tendsto tendsto_const_nhds htotal hLower)

theorem sixNodeOuterWeightVanishing : SixNodeOuterWeightVanishing := by
  intro e g he D L hD w W externalWeight c hc hw hW hExt hProd
  obtain ⟨i, hi, hiZero⟩ :=
    (vanishingWeightWithNegativeExponent L W w externalWeight c hc hw hW hExt hProd).2
  obtain ⟨hLeft, hRight⟩ := sixNodeOuterLagrangeSigns e g he hD
  constructor
  · intro h
    rcases (hLeft h i).mp hi with rfl | rfl
    · exact Or.inl hiZero
    · exact Or.inr hiZero
  · intro h
    rcases (hRight h i).mp hi with rfl | rfl
    · exact Or.inl hiZero
    · exact Or.inr hiZero

end RestartedCG
