module

public import RestartedCG.FiniteProbabilityRestrictionStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem finiteProbabilityRestriction : FiniteProbabilityRestriction.{u} := by
  intro ι _ _ S w hw hsum m hm v
  have hParts (f : ι → ℝ) : (∑ i ∈ S, f i) + (∑ i ∈ Sᶜ, f i) = ∑ i, f i :=
    Finset.sum_add_sum_compl S f
  have hOut : (∑ i ∈ Sᶜ, w i) = 1 - m := by
    have h := hParts w
    rw [hsum] at h
    change m + (∑ i ∈ Sᶜ, w i) = 1 at h
    linarith
  have hm1 : m ≤ 1 := sub_nonneg.mp (hOut ▸ Finset.sum_nonneg fun i _ ↦ hw i)
  have hInV : (∑ i ∈ S, v i) = 1 := by
    calc
      (∑ i ∈ S, v i) = ∑ i ∈ S, w i / m :=
        Finset.sum_congr rfl fun i hi ↦ by simp only [v, hi, if_true]
      _ = 1 := by rw [← Finset.sum_div, show (∑ i ∈ S, w i) = m from rfl, div_self hm.ne']
  have hOutV : (∑ i ∈ Sᶜ, v i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [v, Finset.mem_compl.1 hi, if_false]
  refine ⟨fun i ↦ ?_, by rw [← hParts, hInV, hOutV, add_zero], ?_, ?_⟩
  · dsimp [v]
    split
    · exact div_nonneg (hw i) hm.le
    · exact le_rfl
  · intro i hi
    simp only [v, hi, if_true, div_pos_iff_of_pos_right hm]
  have hPos (i : ι) (hi : i ∈ S) : w i ≤ v i := by
    simp only [v, hi, if_true]
    apply (le_div_iff₀ hm).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm1 (hw i)
  have hInDist : (∑ i ∈ S, |w i - v i|) = 1 - m := by
    calc
      (∑ i ∈ S, |w i - v i|) = ∑ i ∈ S, (v i - w i) :=
        Finset.sum_congr rfl fun i hi ↦ abs_sub_comm (w i) (v i) |>.trans
          (abs_of_nonneg (sub_nonneg.2 (hPos i hi)))
      _ = 1 - m := by rw [Finset.sum_sub_distrib, hInV]
  have hOutDist : (∑ i ∈ Sᶜ, |w i - v i|) = 1 - m := by
    calc
      (∑ i ∈ Sᶜ, |w i - v i|) = ∑ i ∈ Sᶜ, w i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [v, Finset.mem_compl.1 hi, abs_of_nonneg (hw i)]
      _ = 1 - m := hOut
  rw [← hParts, hInDist, hOutDist]
  ring

end ForsytheCG
