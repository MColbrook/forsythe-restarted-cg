module

public import RestartedCG.RestrictionClosenessStatement
public import RestartedCG.FiniteProbabilityRestriction

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace RestartedCG

private theorem retainedMass_tendsto_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (w : ℕ → ι → ℝ) (C θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hw : ∀ n i, 0 ≤ w n i) (hsum : ∀ n, (∑ i, w n i) = 1)
    (hbound : ∀ n, 1 - (∑ i ∈ S, w n i) ≤ C * θ ^ n) :
    Tendsto (fun n ↦ ∑ i ∈ S, w n i) atTop (𝓝 1) := by
  have hm (n : ℕ) : (∑ i ∈ S, w n i) ≤ 1 := by
    rw [← hsum n]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hw n i)
  have hδ : Tendsto (fun n ↦ 1 - (∑ i ∈ S, w n i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ sub_nonneg.mpr (hm n)) hbound
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1)
  simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ

theorem restrictionRetainsRatioOne.{u} : RestrictionRetainsRatioOne.{u} := by
  intro ι _ _ S w C θ _ hθ hθ1 hw hs m hm hwpos hRatio i
  have hMass : Tendsto m atTop (𝓝 1) :=
    retainedMass_tendsto_one S w C θ hθ hθ1 hw hs (fun n ↦ (hm n).2)
  have hmSucc : Tendsto (fun n ↦ m (n + 1)) atTop (𝓝 1) :=
    hMass.comp (tendsto_add_atTop_nat 1)
  have hMassRatio : Tendsto (fun n ↦ m n / m (n + 1)) atTop (𝓝 1) := by
    have h := hMass.div hmSucc one_ne_zero
    change Tendsto (fun n ↦ m n / m (n + 1)) atTop (𝓝 ((1 : ℝ) / 1)) at h
    simpa only [div_one] using h
  have hProd := (hRatio i i.property).mul hMassRatio
  rw [mul_one] at hProd
  apply hProd.congr
  intro n
  field_simp [(hm n).1.ne', (hm (n + 1)).1.ne', (hwpos n i i.property).ne']

theorem restrictionClosenessExtends.{u} : RestrictionClosenessExtends.{u} := by
  intro ι _ _ S w v C θ hC hθ hθ1 hw hs m hm hClose
  let E := extendWeightsByZero S
  let u (n : ℕ) (i : ↥S) := w n i / m n
  have hExt (n : ℕ) : dist (E (v n)) (E (u n)) ≤ dist (v n) (u n) := by
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    by_cases hi : i ∈ S
    · simpa only [E, extendWeightsByZero, dif_pos hi] using
        dist_le_pi_dist (v n) (u n) (⟨i, hi⟩ : ↥S)
    · simp [E, extendWeightsByZero, hi]
  have hδ (n : ℕ) : dist (E (u n)) (w n) ≤ 2 * (1 - m n) := by
    obtain ⟨_, _, _, hRaw⟩ := ForsytheCG.finiteProbabilityRestriction ι S (w n) (hw n) (hs n) (hm n).1
    have hEq (i : ι) : E (u n) i = if i ∈ S then w n i / m n else 0 := by
      by_cases hi : i ∈ S <;> simp [E, u, extendWeightsByZero, hi]
    have hSum : (∑ i, |E (u n) i - w n i|) = 2 * (1 - m n) := by
      calc
        _ = ∑ i, |w n i - (if i ∈ S then w n i / m n else 0)| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hEq, abs_sub_comm]
        _ = _ := hRaw
    rw [← hSum]
    apply (dist_pi_le_iff (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _))).2
    intro i
    rw [Real.dist_eq]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (E (u n) j - w n j)) (Finset.mem_univ i)
  have hUpper : Tendsto (fun n ↦ (2 * C) * θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 2 * C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1)
  apply squeeze_zero (fun _ ↦ dist_nonneg) (g := fun n ↦ dist (v n) (u n) + (2 * C) * θ ^ n)
  · intro n
    exact (dist_triangle _ (E (u n)) _).trans (add_le_add (hExt n)
      ((hδ n).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hm n).2 (by norm_num))))
  · simpa only [zero_add] using hClose.add hUpper

end RestartedCG
