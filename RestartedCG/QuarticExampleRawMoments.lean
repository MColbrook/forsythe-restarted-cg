module

public import RestartedCG.QuarticExampleRawMomentsStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

private theorem prescribedMoment_apply (nodes w : Fin 8 → ℝ) (n : ℕ) :
    prescribedMoment nodes n w = ∑ i : Fin 8, w i * nodes i ^ n := by
  simp [prescribedMoment, mul_comm]

private theorem prescribedGram_apply (nodes w : Fin 8 → ℝ) (r s : Fin 4) :
    prescribedRawGram nodes w r s = prescribedMoment nodes (1 + (r : ℕ) + (s : ℕ)) w := by
  rw [prescribedMoment_apply]
  unfold prescribedRawGram finiteMomentGram
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_add, pow_one]
  ring

private theorem prescribedMoment_abs_le (nodes w : Fin 8 → ℝ)
    (hNodes : ∀ i, nodes i ∈ Set.Ioo 1 10) (n m : ℕ) (hnm : n ≤ m) :
    |prescribedMoment nodes n w| ≤ ∑ i : Fin 8, |w i| * (10 : ℝ) ^ m := by
  rw [prescribedMoment_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h₀ : 0 ≤ nodes i := zero_le_one.trans (hNodes i).1.le
  rw [abs_mul, abs_of_nonneg (pow_nonneg h₀ n)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ h₀ (hNodes i).2.le n).trans (pow_le_pow_right₀ (by norm_num) hnm))
    (abs_nonneg _)

private theorem sumAbs_le_of_bounded (w : Fin 8 → ℝ) (D : ℝ) (h : ∀ i, |w i| ≤ D) :
    (∑ i, |w i|) ≤ 8 * D := by
  exact (Finset.sum_le_sum fun i _ ↦ h i).trans (by simp)

theorem prescribedRawMomentBounds : PrescribedRawMomentBounds := by
  intro nodes hNodes
  have hr (r : Fin 4) : (r : ℕ) ≤ 3 := by omega
  have hm (h : Fin 8 → ℝ) (r : Fin 4) :
      |prescribedMoment nodes r h| ≤ 1000 * (∑ i : Fin 8, |h i|) := by
    have ha := prescribedMoment_abs_le nodes h hNodes (r : ℕ) 3 (hr r)
    simpa only [← Finset.sum_mul, mul_comm, show (10 : ℝ) ^ (3 : ℕ) = 1000 by norm_num] using ha
  have hrow (h : Fin 8 → ℝ) (r : Fin 4) :
      (∑ s : Fin 4, |prescribedRawGram nodes h r s|) ≤ 11110000 * ∑ i : Fin 8, |h i| := by
    calc
      _ ≤ ∑ s : Fin 4, ∑ i : Fin 8, |h i| * (10 : ℝ) ^ (4 + (s : ℕ)) :=
        Finset.sum_le_sum fun s _ ↦ by
          rw [prescribedGram_apply]
          exact prescribedMoment_abs_le nodes h hNodes _ _ (by have := hr r; omega)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        norm_num [Fin.sum_univ_four]
        ring
  refine ⟨?_, ?_, ?_, ?_, hrow, ?_, ?_⟩
  · intro w r s
    simpa only [prescribedGram_apply] using (prescribedMoment nodes (1 + (r : ℕ) + (s : ℕ))).hasFDerivAt
  · intro w r
    refine ⟨(prescribedMoment nodes r).hasFDerivAt, ?_⟩
    refine lt_of_le_of_lt ?_ (by norm_num [supplementDyadic] : (8000 : ℝ) < _)
    apply (prescribedMoment nodes r).opNorm_le_bound (by norm_num)
    intro h
    rw [Real.norm_eq_abs]
    apply (hm h r).trans
    have hh := sumAbs_le_of_bounded h ‖h‖ (fun i ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm h i)
    linarith only [hh]
  · intro w hw r
    change |prescribedMoment nodes r w| < _
    apply (hm w r).trans_lt
    have hh := sumAbs_le_of_bounded w 2 hw
    norm_num [supplementDyadic]
    linarith only [hh]
  · intro w hw hmass
    have hs (r : Fin 4) : prescribedRawGram nodes w r r ≤ 10000000 := by
      rw [prescribedGram_apply]
      apply (le_abs_self _).trans
      have h := prescribedMoment_abs_le nodes w hNodes (1 + (r : ℕ) + (r : ℕ)) 7 (by have := hr r; omega)
      rw [← Finset.sum_mul, show (10 : ℝ) ^ (7 : ℕ) = 10000000 by norm_num] at h
      simp only [abs_of_nonneg (hw _)] at h
      rwa [hmass, one_mul] at h
    apply (Finset.sum_le_sum (fun r _ ↦ hs r)).trans_lt
    norm_num [supplementDyadic]
  · intro h r
    apply (hrow h r).trans
    have hh := sumAbs_le_of_bounded h ‖h‖ (fun i ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm h i)
    linarith only [hh]
  · intro w w' hnorm r
    have hsub (s : Fin 4) :
        prescribedRawGram nodes w r s - prescribedRawGram nodes w' r s =
          prescribedRawGram nodes (w - w') r s := by
      simp only [prescribedGram_apply, map_sub]
    simp only [hsub]
    apply (hrow (w - w') r).trans_lt
    have hcap : (11110000 : ℝ) * (8 * supplementDyadic (-1000000)) <
        supplementDyadic (-999972) := by
      have hmul : supplementDyadic (-999972) =
          (2 : ℝ) ^ (28 : ℤ) * supplementDyadic (-1000000) := by
        unfold supplementDyadic
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
      rw [hmul, ← mul_assoc]
      apply mul_lt_mul_of_pos_right (by norm_num)
      exact zpow_pos (by norm_num) _
    apply LT.lt.trans_le' hcap
    exact mul_le_mul_of_nonneg_left hnorm (by norm_num)

end ForsytheCG