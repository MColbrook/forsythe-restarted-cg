module

public import RestartedCG.PrescribedFloquetProductOrderStatement

@[expose] public section


namespace ForsytheCG

open Finset

private theorem sortReverseNat (s : Finset ℕ) :
    (s.sort (· ≤ ·)).reverse = s.sort (· ≥ ·) := by
  have hPerm : List.Perm (s.sort (· ≤ ·)).reverse (s.sort (· ≥ ·)) :=
    (List.reverse_perm _).trans ((s.sort_perm_toList _).trans (s.sort_perm_toList _).symm)
  exact hPerm.eq_of_pairwise' (List.pairwise_reverse.mpr (s.pairwise_sort _)) (s.pairwise_sort _)

theorem prescribedFloquetProductOrder : PrescribedFloquetProductOrder := by
  intro R _ _ B
  refine ⟨fun n ↦ by simp [prescribedFloquetForward], ?_, ?_⟩
  · intro m n h
    simp only [prescribedFloquetForward, sortReverseNat]
    rw [Nat.Ico_succ_right_eq_insert_Ico h, Finset.sort_insert (· ≥ ·)
      (fun a ha ↦ (Finset.mem_Ico.mp ha).2.le) (by simp)]
    rfl
  · intro m n h
    simp only [prescribedFloquetForward]
    have hInsert : Ico m n = insert m (Ico (m + 1) n) := by
      ext a
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hSort : (insert m (Ico (m + 1) n)).sort (· ≤ ·) = m :: (Ico (m + 1) n).sort (· ≤ ·) :=
      Finset.sort_insert (· ≤ ·)
        (fun a ha ↦ Nat.le_of_succ_le (Finset.mem_Ico.mp ha).1)
        (by simp only [Finset.mem_Ico]; omega)
    conv_lhs => rw [hInsert, hSort, List.reverse_cons, List.map_append, List.prod_append]
    simp

theorem prescribedFloquetKernelEvolution : PrescribedFloquetKernelEvolution := by
  intro R _ _ B S U W N V A st cu hBS hBU hS hSU hW hElse
  obtain ⟨hDiag, hLast, hFirst⟩ := prescribedFloquetProductOrder R B
  have hAc (P : R) (hBP : Commute B P) (k : ℕ) : Commute (A k) P :=
    (Commute.one_left P).add_left (hBP.smul_left _)
  have hVSc (n k : ℕ) : Commute (V n k) S := by
    dsimp only [V, prescribedFloquetForward]
    let L := ((Ico n k).sort (· ≤ ·)).reverse
    change Commute ((L.map A).prod) S
    induction L with
    | nil => exact Commute.one_left S
    | cons j _ ih => exact (hAc S hBS j).mul_left ih
  have hWSc (n k : ℕ) : Commute (W n k) S := by
    by_cases h : N ≤ n ∧ n ≤ k
    · have h₁ := (hW n k h.1 h.2).1
      have h₂ := (hW n k h.1 h.2).2
      exact show W n k * S = S * W n k by
        calc
          _ = W n k * (S * (V n k * W n k)) := by rw [h₁, mul_one]
          _ = W n k * ((S * V n k) * W n k) := by rw [mul_assoc]
          _ = W n k * ((V n k * S) * W n k) := by rw [(hVSc n k).eq]
          _ = (W n k * V n k) * (S * W n k) := by simp only [mul_assoc]
          _ = _ := by rw [h₂, one_mul]
    · rw [hElse n k h]
      exact Commute.one_left S
  refine ⟨fun k ↦ (hAc S hBS k).symm.eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k
    dsimp only [st]
    rw [← mul_assoc, (hVSc k n).symm.eq, mul_assoc, hS]
  · intro n k
    dsimp only [cu]
    rw [← mul_assoc, (hWSc n k).symm.eq, mul_assoc, hSU, mul_zero]
  · intro k
    dsimp only [st, V]
    rw [hDiag, one_mul]
  · intro k hk
    dsimp only [cu]
    have h := (hW k k hk le_rfl).1
    change prescribedFloquetForward B k k * W k k = 1 at h
    rw [hDiag, one_mul] at h
    rw [h, one_mul]
  · intro n k h
    dsimp only [st, V]
    rw [hLast k n h, mul_assoc]
  · intro n k hn h
    have hEq : A n * W n k = W (n + 1) k := by
      apply (left_inv_eq_right_inv (hW (n + 1) k (by omega) h).2 ?_).symm
      rw [← mul_assoc, ← show V n k = V (n + 1) k * A n from hFirst n k h]
      exact (hW n k hn h.le).1
    dsimp only [cu]
    rw [← mul_assoc, hEq]
  · intro n k hn h
    have hEq : W n (k + 1) * A k = W n k := by
      apply left_inv_eq_right_inv ?_ (hW n k hn h).1
      rw [mul_assoc, ← show V n (k + 1) = A k * V n k from hLast n k h]
      exact (hW n (k + 1) hn (h.trans (Nat.le_succ _))).2
    dsimp only [cu]
    rw [mul_assoc, (hAc U hBU k).symm.eq, ← mul_assoc, hEq]

end ForsytheCG
