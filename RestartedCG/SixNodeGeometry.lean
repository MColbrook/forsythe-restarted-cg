module

public import RestartedCG.SixNodeGeometryStatement
public import RestartedCG.DualRootIsolation

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

theorem sixNodeNegativeNodalGaps : SixNodeNegativeNodalGaps := by
  classical
  intro e t he J D hD
  by_contra h
  have h01 (h' : t ∈ Set.Ioo (e 0) (e 1)) := h (Or.inl h')
  have h23 (h' : t ∈ Set.Ioo (e 2) (e 3)) := h (Or.inr (Or.inl h'))
  have h45 (h' : t ∈ Set.Ioo (e 4) (e 5)) := h (Or.inr (Or.inr h'))
  have h01' : t ≤ e 0 ∨ e 1 ≤ t := by
    by_cases hL : t ≤ e 0
    · exact Or.inl hL
    · exact Or.inr (le_of_not_gt fun hR ↦ h01 ⟨lt_of_not_ge hL, hR⟩)
  have h23' : t ≤ e 2 ∨ e 3 ≤ t := by
    by_cases hL : t ≤ e 2
    · exact Or.inl hL
    · exact Or.inr (le_of_not_gt fun hR ↦ h23 ⟨lt_of_not_ge hL, hR⟩)
  have h45' : t ≤ e 4 ∨ e 5 ≤ t := by
    by_cases hL : t ≤ e 4
    · exact Or.inl hL
    · exact Or.inr (le_of_not_gt fun hR ↦ h45 ⟨lt_of_not_ge hL, hR⟩)
  have hp (i j : Fin 6) (hij : i ≤ j) (hs : t ≤ e i ∨ e j ≤ t) :
      0 ≤ (t - e i) * (t - e j) := by
    rcases hs with hl | hr
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
        (sub_nonpos.mpr (hl.trans (he.monotone hij)))
    · exact mul_nonneg (sub_nonneg.mpr ((he.monotone hij).trans hr)) (sub_nonneg.mpr hr)
  have hprod : 0 ≤ ((t - e 0) * (t - e 1)) *
      ((t - e 2) * (t - e 3)) * ((t - e 4) * (t - e 5)) :=
    mul_nonneg (mul_nonneg (hp 0 1 (by decide) h01') (hp 2 3 (by decide) h23'))
      (hp 4 5 (by decide) h45')
  change (Lagrange.nodal (Finset.univ.image e) id).eval t < 0 at hD
  rw [Lagrange.eval_nodal, Finset.prod_image (fun _ _ _ _ h ↦ he.injective h)] at hD
  simp only [id_eq, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at hD
  change (t - e 0) * ((t - e 1) * ((t - e 2) * ((t - e 3) * ((t - e 4) * (t - e 5))))) < 0 at hD
  have hEq : (t - e 0) * ((t - e 1) * ((t - e 2) * ((t - e 3) * ((t - e 4) * (t - e 5))))) =
      ((t - e 0) * (t - e 1)) * ((t - e 2) * (t - e 3)) * ((t - e 4) * (t - e 5)) := by ring
  rw [hEq] at hD
  exact hD.not_ge hprod

theorem sixNodeQuadraticSigns : SixNodeQuadraticSigns := by
  classical
  intro e P R u h x y z he J D hx hy hz hP hh hu hRec
  have heJ (i : Fin 6) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hAlt (i : Fin 5) : D.derivative.eval (e i.castSucc) * D.derivative.eval (e i.succ) < 0 := by
    apply consecutiveNodalDerivativeSigns J _ _ (heJ _) (heJ _)
    · apply he
      change i.val < i.val + 1
      omega
    · intro t ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      by_cases hj : j.val ≤ i.val
      · exact Or.inl (he.monotone hj)
      · exact Or.inr (he.monotone (show i.val + 1 ≤ j.val by omega))
  have hd5 : 0 < D.derivative.eval (e 5) := by
    change 0 < (Lagrange.nodal J id).derivative.eval (id (e 5))
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (heJ (5 : Fin 6)), Lagrange.eval_nodal]
    apply Finset.prod_pos
    intro t ht
    obtain ⟨htne, htJ⟩ := Finset.mem_erase.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htJ
    have hj : j < (5 : Fin 6) :=
      lt_of_le_of_ne (by omega) (fun hh ↦ htne (congrArg e hh))
    exact sub_pos.mpr (he hj)
  have hd4 : D.derivative.eval (e 4) < 0 := by
    have h4 := hAlt (4 : Fin 5)
    change D.derivative.eval (e 4) * D.derivative.eval (e 5) < 0 at h4
    rcases mul_neg_iff.mp h4 with ⟨_, hbad⟩ | ⟨hn, _⟩
    · exact (hd5.not_gt hbad).elim
    · exact hn
  have hd3 : 0 < D.derivative.eval (e 3) := by
    have h3 := hAlt (3 : Fin 5)
    change D.derivative.eval (e 3) * D.derivative.eval (e 4) < 0 at h3
    rcases mul_neg_iff.mp h3 with ⟨hp, _⟩ | ⟨_, hbad⟩
    · exact hp
    · exact (hd4.not_gt hbad).elim
  have hd2 : D.derivative.eval (e 2) < 0 := by
    have h2 := hAlt (2 : Fin 5)
    change D.derivative.eval (e 2) * D.derivative.eval (e 3) < 0 at h2
    rcases mul_neg_iff.mp h2 with ⟨_, hbad⟩ | ⟨hn, _⟩
    · exact (hd3.not_gt hbad).elim
    · exact hn
  have hd1 : 0 < D.derivative.eval (e 1) := by
    have h1 := hAlt (1 : Fin 5)
    change D.derivative.eval (e 1) * D.derivative.eval (e 2) < 0 at h1
    rcases mul_neg_iff.mp h1 with ⟨hp, _⟩ | ⟨_, hbad⟩
    · exact hp
    · exact (hd2.not_gt hbad).elim
  have hRec' (i : Fin 6) (hn : D.derivative.eval (e i) ≠ 0) :
      R.eval (e i) = (u (e i) * P.eval (e i) * D.derivative.eval (e i)) / h := by
    apply (eq_div_iff hh.ne').2
    have he := (eq_div_iff hn).1 (hRec (e i) (heJ i))
    linarith only [he, mul_comm h (R.eval (e i))]
  have hPpos (t : ℝ) (hLeft : x < t) (hMid : t < y) (hRight : t < z) :
      0 < P.eval t := by
    simp only [hP, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hLeft) (sub_neg.mpr hMid))
      (sub_neg.mpr hRight)
  have hPneg (t : ℝ) (hLeft : x < t) (hMid : y < t) (hRight : t < z) :
      P.eval t < 0 := by
    simp only [hP, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hLeft) (sub_pos.mpr hMid))
      (sub_neg.mpr hRight)
  have hP1 := hPpos (e 1) hx.2 ((he (show (1 : Fin 6) < 2 from by decide)).trans hy.1)
    ((he (show (1 : Fin 6) < 4 from by decide)).trans hz.1)
  have hP2 := hPpos (e 2) (hx.2.trans (he (show (1 : Fin 6) < 2 from by decide))) hy.1
    ((he (show (2 : Fin 6) < 4 from by decide)).trans hz.1)
  have hP3 := hPneg (e 3) (hx.2.trans (he (show (1 : Fin 6) < 3 from by decide))) hy.2
    ((he (show (3 : Fin 6) < 4 from by decide)).trans hz.1)
  have hP4 := hPneg (e 4) (hx.2.trans (he (show (1 : Fin 6) < 4 from by decide)))
    (hy.2.trans (he (show (3 : Fin 6) < 4 from by decide))) hz.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRec' 1 hd1.ne']
    exact div_nonneg (mul_nonneg (mul_nonneg (hu _ (heJ _)) hP1.le) hd1.le) hh.le
  · rw [hRec' 2 hd2.ne]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hu _ (heJ _)) hP2.le) hd2.le) hh.le
  · rw [hRec' 3 hd3.ne']
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hu _ (heJ _)) hP3.le)
        hd3.le) hh.le
  · rw [hRec' 4 hd4.ne]
    exact div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hu _ (heJ _)) hP4.le)
        hd4.le) hh.le

end RestartedCG
