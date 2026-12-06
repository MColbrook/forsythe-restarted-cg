module

public import RestartedCG.FiveNodeRootGeometryStatement

@[expose] public section


open Set

namespace RestartedCG

theorem fiveNodeRootGeometry : FiveNodeRootGeometry := by
  intro e r j α h he hj hh hr hval
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  have h34 : e 3 < e 4 := he (by decide)
  have hc0 : (0 : Fin 4).castSucc = (0 : Fin 5) := by decide
  have hc1 : (1 : Fin 4).castSucc = (1 : Fin 5) := by decide
  have hc2 : (2 : Fin 4).castSucc = (2 : Fin 5) := by decide
  have hc3 : (3 : Fin 4).castSucc = (3 : Fin 5) := by decide
  have hs0 : (0 : Fin 4).succ = (1 : Fin 5) := by decide
  have hs1 : (1 : Fin 4).succ = (2 : Fin 5) := by decide
  have hs2 : (2 : Fin 4).succ = (3 : Fin 5) := by decide
  have hs3 : (3 : Fin 4).succ = (4 : Fin 5) := by decide
  have D (z : ℝ) : fiveNodeNodalValue e z =
      (z - e 0) * ((z - e 1) * ((z - e 2) * ((z - e 3) * (z - e 4)))) := by
    simp [fiveNodeNodalValue, Fin.prod_univ_succ, Fin.succ]
  have hD0 (z : ℝ) (hz : z ∈ Ioo (e 0) (e 1)) : 0 < fiveNodeNodalValue e z := by
    rw [D]
    exact mul_pos (sub_pos.mpr hz.1) (mul_pos_of_neg_of_neg (sub_neg.mpr hz.2)
      (mul_neg_of_neg_of_pos (sub_neg.mpr (hz.2.trans h12))
        (mul_pos_of_neg_of_neg (sub_neg.mpr (hz.2.trans (h12.trans h23)))
          (sub_neg.mpr (hz.2.trans (h12.trans (h23.trans h34)))))))
  have hD1 (z : ℝ) (hz : z ∈ Icc (e 1) (e 2)) : fiveNodeNodalValue e z ≤ 0 := by
    rw [D]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h01.le.trans hz.1))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.1)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2)
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hz.2.trans h23.le))
            (sub_nonpos.mpr (hz.2.trans (h23.le.trans h34.le))))))
  have hD2 (z : ℝ) (hz : z ∈ Icc (e 2) (e 3)) : 0 ≤ fiveNodeNodalValue e z := by
    rw [D]
    exact mul_nonneg (sub_nonneg.mpr (h01.le.trans (h12.le.trans hz.1)))
      (mul_nonneg (sub_nonneg.mpr (h12.le.trans hz.1)) (mul_nonneg (sub_nonneg.mpr hz.1)
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.2) (sub_nonpos.mpr (hz.2.trans h34.le)))))
  have hD3 (z : ℝ) (hz : z ∈ Ioo (e 3) (e 4)) : fiveNodeNodalValue e z < 0 := by
    rw [D]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (h01.trans (h12.trans (h23.trans hz.1))))
      (mul_neg_of_pos_of_neg (sub_pos.mpr (h12.trans (h23.trans hz.1)))
        (mul_neg_of_pos_of_neg (sub_pos.mpr (h23.trans hz.1))
          (mul_neg_of_pos_of_neg (sub_pos.mpr hz.1) (sub_neg.mpr hz.2))))
  have hSide (i : Fin 3) :
      (j i = 0 → r i < α) ∧ (j i = 1 → α < r i) ∧
      (j i = 2 → r i < α) ∧ (j i = 3 → α < r i) := by
    have hv : fiveNodeNodalValue e (r i) * (r i - α) < 0 := by rw [hval i]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hj0
      have hri : r i ∈ Ioo (e 0) (e 1) := by simpa only [hj0, hc0, hs0] using hr i
      exact sub_neg.mp (neg_of_mul_neg_right hv (hD0 _ hri).le)
    · intro hj1
      have hri : r i ∈ Ioo (e 1) (e 2) := by simpa only [hj1, hc1, hs1] using hr i
      exact sub_pos.mp (pos_of_mul_neg_right hv (hD1 _ ⟨hri.1.le, hri.2.le⟩))
    · intro hj2
      have hri : r i ∈ Ioo (e 2) (e 3) := by simpa only [hj2, hc2, hs2] using hr i
      exact sub_neg.mp (neg_of_mul_neg_right hv (hD2 _ ⟨hri.1.le, hri.2.le⟩))
    · intro hj3
      have hri : r i ∈ Ioo (e 3) (e 4) := by simpa only [hj3, hc3, hs3] using hr i
      exact sub_pos.mp (pos_of_mul_neg_right hv (hD3 _ hri).le)
  have hj01 : j 0 < j 1 := hj (by decide)
  have hj12 : j 1 < j 2 := hj (by decide)
  have hp (z : ℝ) : (∏ i, (z - r i)) = (z - r 0) * ((z - r 1) * (z - r 2)) := by
    simp [Fin.prod_univ_succ, Fin.succ]
  have hj1 : j 1 = 1 ∨ j 1 = 2 := by omega
  rcases hj1 with h1 | h1
  · have h0 : j 0 = 0 := by omega
    have h2 : j 2 = 2 ∨ j 2 = 3 := by omega
    have hr1 : r 1 ∈ Ioo (e 1) (e 2) := by simpa only [h1, hc1, hs1] using hr 1
    have hα1 := (hSide 1).2.1 h1
    rcases h2 with h2 | h2
    · have hr2 : r 2 ∈ Ioo (e 2) (e 3) := by simpa only [h2, hc2, hs2] using hr 2
      exact ((hα1.trans (hr1.2.trans hr2.1)).not_gt ((hSide 2).2.2.1 h2)).elim
    · have hr0α := (hSide 0).1 h0
      have hr2α := (hSide 2).2.2.2 h2
      refine Or.inr ⟨h0, h1, h2, hα1.trans hr1.2, hr0α, hα1, ?_, ?_⟩
      · rw [hp]
        exact mul_pos (sub_pos.mpr hr0α)
          (mul_pos_of_neg_of_neg (sub_neg.mpr hα1) (sub_neg.mpr hr2α))
      · intro z hz
        exact mul_nonneg (hD2 z hz) (sub_nonneg.mpr ((hα1.trans hr1.2).le.trans hz.1))
  · have h2 : j 2 = 3 := by omega
    have h0 : j 0 = 0 ∨ j 0 = 1 := by omega
    have hr1 : r 1 ∈ Ioo (e 2) (e 3) := by simpa only [h1, hc2, hs2] using hr 1
    have hr1α := (hSide 1).2.2.1 h1
    rcases h0 with h0 | h0
    · have hr0α := (hSide 0).1 h0
      have hα2 := (hSide 2).2.2.2 h2
      refine Or.inl ⟨h0, h1, h2, hr1.1.trans hr1α, hr1α, hα2, ?_, ?_⟩
      · rw [hp]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hr0α)
          (mul_neg_of_pos_of_neg (sub_pos.mpr hr1α) (sub_neg.mpr hα2))
      · intro z hz
        exact mul_nonneg_of_nonpos_of_nonpos (hD1 z hz)
          (sub_nonpos.mpr (hz.2.trans (hr1.1.trans hr1α).le))
    · have hr0 : r 0 ∈ Ioo (e 1) (e 2) := by simpa only [h0, hc1, hs1] using hr 0
      have hα0 := (hSide 0).2.1 h0
      exact ((hα0.trans (hr0.2.trans hr1.1)).not_gt hr1α).elim

end RestartedCG
