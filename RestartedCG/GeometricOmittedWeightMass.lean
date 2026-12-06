module

public import RestartedCG.GeometricOmittedWeightMassStatement

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace RestartedCG

theorem geometricOmittedWeightMass.{u} : GeometricOmittedWeightMass.{u} := by
  intro ι _ _ S w a α hw hs hUpd hOmit
  have hLocal (i : ι) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ᶠ n in atTop, i ∉ S → w (n + 1) i ≤ θ * w n i := by
    by_cases hi : i ∈ S
    · exact ⟨1 / 2, by norm_num, by norm_num, Eventually.of_forall (fun _ h ↦ (h hi).elim)⟩
    rcases hOmit i hi with hZero | ⟨hPos, hLim, hA, hNe⟩
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      have hz : ∀ᶠ n in atTop, w (n + 1) i = 0 :=
        (tendsto_add_atTop_nat 1).eventually hZero
      exact hz.mono (fun n h _ ↦ h.symm ▸ mul_nonneg (by norm_num) (hw n i))
    have hBelow : α i < 1 := by
      by_contra! hh
      have hAbove : 1 < α i := lt_of_le_of_ne hh hNe.symm
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hA.eventually_const_lt hAbove)
      have hGrow (j : ℕ) : w k i ≤ w (k + j) i := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.add_succ, hUpd]
          exact ih.trans (le_mul_of_one_le_right (hw _ i) (hk _ (Nat.le_add_right k j)).le)
      have hShift : Tendsto (fun n : ℕ ↦ k + n) atTop atTop := by
        simpa only [Nat.add_comm k] using tendsto_add_atTop_nat k
      have hz : Tendsto (fun j ↦ w (k + j) i) atTop (𝓝 0) := hLim.comp hShift
      exact (hPos k).not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hz hGrow)
    have hMax : max (0 : ℝ) (α i) < 1 := max_lt (by norm_num) hBelow
    obtain ⟨θ, hθ, hθ₁⟩ := exists_between hMax
    refine ⟨θ, (le_max_left 0 (α i)).trans_lt hθ, hθ₁, ?_⟩
    have hθa : α i < θ := (le_max_right 0 (α i)).trans_lt hθ
    filter_upwards [hA.eventually_lt_const hθa] with n hn _
    rw [hUpd, mul_comm θ]
    exact mul_le_mul_of_nonneg_left hn.le (hw n i)
  choose θ hθ hθ₁ hθLocal using hLocal
  let A := insert (1 / 2 : ℝ) (Finset.univ.image θ)
  have hA : A.Nonempty := ⟨1 / 2, Finset.mem_insert_self _ _⟩
  let r := A.max' hA
  have hr₀ : 0 < r :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (Finset.le_max' A _ (Finset.mem_insert_self _ _))
  have hr₁ : r < 1 := by
    change A.max' hA < 1
    have hmem := Finset.max'_mem A hA
    rcases Finset.mem_insert.mp hmem with he | he
    · rw [he]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      rw [← hi]
      exact hθ₁ i
  have hr (i : ι) : θ i ≤ r :=
    Finset.le_max' A _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem θ (Finset.mem_univ i)))
  have hEvt : ∀ᶠ n in atTop, ∀ i, i ∉ S → w (n + 1) i ≤ r * w n i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (hθLocal i).mono (fun n h hi ↦ (h hi).trans (mul_le_mul_of_nonneg_right (hr i) (hw n i)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEvt
  let O := Finset.univ \ S
  let m (n : ℕ) := ∑ i ∈ O, w n i
  have hm₀ (n : ℕ) : 0 ≤ m n := Finset.sum_nonneg fun i _ ↦ hw n i
  have hm_step (n : ℕ) (hn : N ≤ n) : m (n + 1) ≤ r * m n := by
    dsimp only [m]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ hN n hn i (Finset.mem_sdiff.mp hi).2
  have hbound (n : ℕ) : m (N + n) ≤ m N * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ]
      calc
        _ ≤ r * m (N + n) := hm_step _ (Nat.le_add_right N n)
        _ ≤ r * (m N * r ^ n) := mul_le_mul_of_nonneg_left ih hr₀.le
        _ = _ := by rw [pow_succ]; ring
  have hmRest (n : ℕ) : m n = 1 - ∑ i ∈ S, w n i := by
    have h := (Finset.sum_sdiff (Finset.subset_univ S) (f := w n)).trans (hs n)
    exact eq_sub_iff_add_eq.mpr h
  refine ⟨N, m N, r, hm₀ N, hr₀, hr₁, fun n ↦ ?_⟩
  rw [← hmRest]
  exact ⟨hm₀ _, hbound n⟩

end RestartedCG
