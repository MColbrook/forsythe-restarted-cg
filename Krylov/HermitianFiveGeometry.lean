module
public import RestartedCG.FiveNodeCommonCoreGeometry
public import Krylov.HermitianDual

/-! # The missing gap of a reciprocal cubic on five positive-level nodes

The sign argument is adapted from the authors' `RestartedCG.FiveNodeRootGeometry`.
The level is now `h t^6`. Allowing equality at a root equal to zero
gives the same strict bounds on the endpoints of the missing gap. -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian

theorem five_gap_pattern (e : Fin 5 → ℝ) (r : Fin 3 → ℝ) (j : Fin 3 → Fin 4) (α : ℝ)
    (he : StrictMono e) (hj : StrictMono j)
    (hr : ∀ i, r i ∈ Ioo (e (j i).castSucc) (e (j i).succ))
    (hv : ∀ i, fiveNodeNodalValue e (r i)*(r i-α) ≤ 0) :
    (j 0=0 ∧ j 1=2 ∧ j 2=3 ∧ e 2 < α ∧ α < e 4) ∨
    (j 0=0 ∧ j 1=1 ∧ j 2=3 ∧ e 0 < α ∧ α < e 2) := by
  have h01 := he (show (0 : Fin 5) < 1 from by decide)
  have h12 := he (show (1 : Fin 5) < 2 from by decide)
  have h23 := he (show (2 : Fin 5) < 3 from by decide)
  have h34 := he (show (3 : Fin 5) < 4 from by decide)
  have hside (i) :
      (j i=0 → r i ≤ α) ∧ (j i=1 → α ≤ r i) ∧
      (j i=2 → r i ≤ α) ∧ (j i=3 → α ≤ r i) := by
    have D : fiveNodeNodalValue e (r i) =
        (r i-e 0)*((r i-e 1)*((r i-e 2)*((r i-e 3)*(r i-e 4)))) := by
      simp [fiveNodeNodalValue,Fin.prod_univ_succ,Fin.succ]
    have G := hr i
    have V := hv i
    rw [D] at V
    constructor
    · intro h; rw [h] at G; change e 0 < r i ∧ r i < e 1 at G
      have a := sub_pos.mpr G.1
      have b := sub_neg.mpr G.2
      have c := sub_neg.mpr (G.2.trans h12)
      have d := sub_neg.mpr (G.2.trans (h12.trans h23))
      have f := sub_neg.mpr (G.2.trans (h12.trans (h23.trans h34)))
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right V
        (mul_pos a (mul_pos_of_neg_of_neg b (mul_neg_of_neg_of_pos c (mul_pos_of_neg_of_neg d f)))))
    constructor
    · intro h; rw [h] at G; change e 1 < r i ∧ r i < e 2 at G
      have a := sub_pos.mpr (h01.trans G.1)
      have b := sub_pos.mpr G.1
      have c := sub_neg.mpr G.2
      have d := sub_neg.mpr (G.2.trans h23)
      have f := sub_neg.mpr (G.2.trans (h23.trans h34))
      exact sub_nonneg.mp (nonneg_of_mul_nonpos_right V
        (mul_neg_of_pos_of_neg a (mul_neg_of_pos_of_neg b
          (mul_neg_of_neg_of_pos c (mul_pos_of_neg_of_neg d f)))))
    constructor
    · intro h; rw [h] at G; change e 2 < r i ∧ r i < e 3 at G
      have a := sub_pos.mpr (h01.trans (h12.trans G.1))
      have b := sub_pos.mpr (h12.trans G.1)
      have c := sub_pos.mpr G.1
      have d := sub_neg.mpr G.2
      have f := sub_neg.mpr (G.2.trans h34)
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right V
        (mul_pos a (mul_pos b (mul_pos c (mul_pos_of_neg_of_neg d f)))))
    · intro h; rw [h] at G; change e 3 < r i ∧ r i < e 4 at G
      have a := sub_pos.mpr (h01.trans (h12.trans (h23.trans G.1)))
      have b := sub_pos.mpr (h12.trans (h23.trans G.1))
      have c := sub_pos.mpr (h23.trans G.1)
      have d := sub_pos.mpr G.1
      have f := sub_neg.mpr G.2
      exact sub_nonneg.mp (nonneg_of_mul_nonpos_right V
        (mul_neg_of_pos_of_neg a (mul_neg_of_pos_of_neg b
          (mul_neg_of_pos_of_neg c (mul_neg_of_pos_of_neg d f)))))
  have j01 := hj (show (0 : Fin 3) < 1 from by decide)
  have j12 := hj (show (1 : Fin 3) < 2 from by decide)
  have G0 := hr 0
  have G1 := hr 1
  have G2 := hr 2
  rcases (show j 1=1 ∨ j 1=2 by omega) with h1 | h1
  · have h0 : j 0=0 := by omega
    rw [h0] at G0; rw [h1] at G1
    change e 0 < r 0 ∧ r 0 < e 1 at G0
    change e 1 < r 1 ∧ r 1 < e 2 at G1
    have hα := (hside 1).2.1 h1
    rcases (show j 2=2 ∨ j 2=3 by omega) with h2 | h2
    · rw [h2] at G2; change e 2 < r 2 ∧ r 2 < e 3 at G2
      exact ((hα.trans_lt (G1.2.trans G2.1)).not_ge ((hside 2).2.2.1 h2)).elim
    · exact Or.inr ⟨h0,h1,h2,G0.1.trans_le ((hside 0).1 h0),hα.trans_lt G1.2⟩
  · have h2 : j 2=3 := by omega
    rw [h1] at G1; rw [h2] at G2
    change e 2 < r 1 ∧ r 1 < e 3 at G1
    change e 3 < r 2 ∧ r 2 < e 4 at G2
    have hα := (hside 1).2.2.1 h1
    rcases (show j 0=0 ∨ j 0=1 by omega) with h0 | h0
    · exact Or.inl ⟨h0,h1,h2,G1.1.trans_le hα,((hside 2).2.2.2 h2).trans_lt G2.2⟩
    · rw [h0] at G0; change e 1 < r 0 ∧ r 0 < e 2 at G0
      exact ((hα.trans_lt (((hside 0).2.1 h0).trans_lt (G0.2.trans G1.1))).false).elim

end ForsytheKrylov.Hermitian
