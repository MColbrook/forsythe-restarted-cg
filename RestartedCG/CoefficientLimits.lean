module

public import ProofProject.GeneralParityConvergence
public import RestartedCG.CoefficientLimitsStatement

@[expose] public section


open scoped BigOperators Topology
open Filter Polynomial ProofProject

namespace RestartedCG

private theorem orbitMonicPolynomial_coeff_lt (s : ℕ) (a : Fin s → ℝ)
    (j : ℕ) (hj : j < s) : (orbitMonicPolynomial s a).coeff j = a ⟨j, hj⟩ := by
  rw [orbitMonicPolynomial, coeff_add, coeff_X_pow, if_neg (by omega), zero_add,
    finsetSum_coeff, Finset.sum_eq_single (⟨j, hj⟩ : Fin s)]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro i hi hne
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h ↦ hne (Fin.ext h.symm)), mul_zero]
  · simp

private theorem orbitMonicPolynomial_coeff_ge (s : ℕ) (a : Fin s → ℝ)
    (j : ℕ) (hj : s ≤ j) : (orbitMonicPolynomial s a).coeff j = (if j = s then 1 else 0) := by
  rw [orbitMonicPolynomial, coeff_add, finsetSum_coeff]
  have hsum : (∑ i : Fin s, (C (a i) * X ^ (i : ℕ)).coeff j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_C_mul, coeff_X_pow, if_neg (by have := i.isLt; omega), mul_zero]
  rw [hsum, add_zero, coeff_X_pow]

private theorem orbitMonicPolynomial_monic_natDegree (s : ℕ) (a : Fin s → ℝ) :
    (orbitMonicPolynomial s a).Monic ∧ (orbitMonicPolynomial s a).natDegree = s := by
  have hle : (orbitMonicPolynomial s a).natDegree ≤ s :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [orbitMonicPolynomial_coeff_ge s a j hj.le, if_neg hj.ne']
  have h1 : (orbitMonicPolynomial s a).coeff s = 1 := by
    rw [orbitMonicPolynomial_coeff_ge s a s le_rfl, if_pos rfl]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one s hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩

private theorem orbitMonicPolynomial_coeff_convergence {s : ℕ} {a : ℕ → Fin s → ℝ}
    {b : Fin s → ℝ} (h : Tendsto a atTop (𝓝 b)) (j : ℕ) :
    Tendsto (fun k ↦ (orbitMonicPolynomial s (a k)).coeff j) atTop
      (𝓝 ((orbitMonicPolynomial s b).coeff j)) := by
  by_cases hj : j < s
  · simpa only [orbitMonicPolynomial_coeff_lt s _ j hj] using tendsto_pi_nhds.1 h ⟨j, hj⟩
  · simpa only [orbitMonicPolynomial_coeff_ge s _ j (le_of_not_gt hj)] using
      (tendsto_const_nhds (x := if j = s then (1 : ℝ) else 0))

theorem spectralVarianceStep.{u} : SpectralVarianceStep.{u} := by
  intro ι _ s x w w' a a' H H' hw hwone hH hH' hnorm hnorm' hupdate horth
  let p := fun i ↦ generalMonicEval s a (x i)
  let q := fun i ↦ generalMonicEval s a' (x i)
  have horth' : (∑ i, w i * p i * (q i - p i)) = 0 := by
    calc
      _ = ∑ i, ∑ j : Fin s, (a' j - a j) * (w i * p i * x i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        change w i * p i * (generalMonicEval s a' (x i) - generalMonicEval s a (x i)) = _
        rw [generalMonicEval_sub, lowerPolynomialEval, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Pi.sub_apply]
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, p, horth, mul_zero, Finset.sum_const_zero]
  have hmoment : (∑ i, w i * (p i * q i)) = H := by
    have hzero : (∑ i, w i * p i * q i) - (∑ i, w i * p i ^ 2) = 0 := by
      rw [← Finset.sum_sub_distrib, ← horth']
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hnorm]
    change (∑ i, w i * (p i * q i)) = ∑ i, w i * p i ^ 2
    simpa only [mul_assoc] using sub_eq_zero.mp hzero
  have hsquare : (∑ i, w i * (p i * q i) ^ 2) = H * H' := by
    rw [hnorm', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hupdate i]
    change w i * (p i * q i) ^ 2 = H * (w i * p i ^ 2 / H * q i ^ 2)
    field_simp [hH.ne']
  have hvar : (∑ i, w i * (p i * q i - H') ^ 2) = H' * (H' - H) := by
    calc
      _ = ∑ i, (w i * (p i * q i) ^ 2 -
          (2 * H') * (w i * (p i * q i)) + H' ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hsquare, hmoment, hwone]
        ring
  refine ⟨hvar, ?_⟩
  have hz : 0 ≤ ∑ i, w i * (p i * q i - H') ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  rw [hvar] at hz
  by_contra! hn
  exact (mul_neg_of_pos_of_neg hH' (sub_neg.mpr hn)).not_ge hz

private theorem euclideanCoefficientNorm_le {d : ℕ} {F : ℝ[X]} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ j, |F.coeff j| ≤ D) :
    euclideanCoefficientNorm d F ≤ ((d : ℝ) + 1) * D := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range (d + 1), D ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      nlinarith [abs_nonneg (F.coeff j), sq_abs (F.coeff j), h j,
        mul_nonneg (sub_nonneg.mpr (h j)) (add_nonneg hD (abs_nonneg (F.coeff j)))]
    _ = ((d : ℝ) + 1) * D ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ (((d : ℝ) + 1) * D) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ ((d : ℝ) + 1) * d by positivity) (sq_nonneg D)]

private theorem productCoeffBound {s : ℕ} {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (F G : ℝ[X]) (hFdeg : F.natDegree ≤ s) (hGdeg : G.natDegree ≤ s)
    (hF : ∀ j, |F.coeff j| ≤ B) (hG : ∀ j, |G.coeff j| ≤ D) (j : ℕ) :
    |(F * G).coeff j| ≤ (2 * (s : ℝ) + 1) * B * D := by
  by_cases hj : j ≤ 2 * s
  · rw [coeff_mul]
    calc
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, |F.coeff p.1 * G.coeff p.2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.HasAntidiagonal.antidiagonal j, B * D := by
        apply Finset.sum_le_sum
        intro p hp
        rw [abs_mul]
        exact mul_le_mul (hF _) (hG _) (abs_nonneg _) hB
      _ = (j + 1 : ℝ) * (B * D) := by
        simp [Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      _ ≤ _ := by
        have hj' : (j : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hj
        calc
          _ ≤ (2 * (s : ℝ) + 1) * (B * D) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB hD)
          _ = _ := by ring
  · have hdeg : (F * G).natDegree < j := by
      have hm : (F * G).natDegree ≤ F.natDegree + G.natDegree := natDegree_mul_le
      omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg, abs_zero]
    positivity

private theorem tailBoundOfOneStep {a H : ℕ → ℝ} {C h aInf : ℝ}
    (hstep : ∀ k, |a (k + 1) - a k| ≤ C * (H (k + 1) - H k))
    (hH : Tendsto H atTop (𝓝 h)) (ha : Tendsto a atTop (𝓝 aInf)) (k : ℕ) :
    |a k - aInf| ≤ C * (h - H k) := by
  have ht (m : ℕ) : |a (k + m) - a k| ≤ C * (H (k + m) - H k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        _ ≤ |a (k + m + 1) - a (k + m)| + |a (k + m) - a k| := by
          simpa only [Nat.add_assoc] using abs_sub_le (a (k + m + 1)) (a (k + m)) (a k)
        _ ≤ C * (H (k + m + 1) - H (k + m)) + C * (H (k + m) - H k) :=
          add_le_add (hstep (k + m)) ih
        _ = _ := by rw [Nat.add_assoc]; ring
  have hindex : Tendsto (fun m : ℕ ↦ k + m) atTop atTop :=
    (strictMono_nat_of_lt_succ fun m ↦ Nat.add_lt_add_left (Nat.lt_succ_self m) k).tendsto_atTop
  have hL := ((ha.comp hindex).sub (tendsto_const_nhds (x := a k))).abs
  have hR := (tendsto_const_nhds (x := C)).mul
    ((hH.comp hindex).sub (tendsto_const_nhds (x := H k)))
  simpa only [abs_sub_comm, Function.comp_apply] using le_of_tendsto_of_tendsto' hL hR ht

theorem coefficientLimitsFromMomentBounds.{u} : CoefficientLimitsFromMomentBounds.{u} := by
  intro ι _ s x w a H B G hw hmass hH hBdd hB hG hnorm hupdate horth hEval hcoeffB hGram
  dsimp only
  let P (k : ℕ) := orbitMonicPolynomial s (a k)
  let q (k : ℕ) := P k * P (k + 1)
  let A := G * (B / H 0)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hA : 0 < A := mul_pos hG (div_pos hBpos (hH 0))
  have hv (k : ℕ) :=
    spectralVarianceStep s x (w k) (w (k + 1)) (a k) (a (k + 1)) (H k) (H (k + 1))
      (hw k) (hmass k) (hH k) (hH (k + 1)) (hnorm k) (hnorm (k + 1))
      (hupdate k) (horth k)
  have hm : Monotone H := monotone_nat_of_le_succ fun k ↦ (hv k).2
  let h := ⨆ k, H k
  have hh : 0 < h := (hH 0).trans_le (le_ciSup hBdd 0)
  have hHt : Tendsto H atTop (𝓝 h) := tendsto_atTop_ciSup hm hBdd
  have hinc (k : ℕ) (j : Fin s) : |a (k + 2) j - a k j| ≤ A * (H (k + 1) - H k) := by
    have h := general_coefficient_increment_bound_of_variance (hupdate k)
      (hupdate (k + 1)) (hH k) (hH (k + 1)) (horth k) (horth (k + 1)) (horth (k + 2))
      (hw k) hBpos.le (hEval k) (hv k).1 (hv k).2 (hGram (k + 2)).1 j
    have hratio : B / H k ≤ B / H 0 :=
      div_le_div_of_nonneg_left hBpos.le (hH 0) (hm (Nat.zero_le k))
    let D := H (k + 1) - H k
    have hD : 0 ≤ D := sub_nonneg.mpr ((hv k).2)
    exact h.trans <| calc
      _ ≤ G * (B / H 0 * D) := mul_le_mul (hGram (k + 2)).2
        (mul_le_mul_of_nonneg_right hratio hD)
        (mul_nonneg (div_nonneg hBpos.le (hH k).le) hD) hG.le
      _ = A * D := by dsimp [A]; ring
  have hstepP (k j : ℕ) : |(P (k + 2) - P k).coeff j| ≤ A * (H (k + 1) - H k) := by
    by_cases hj : j < s
    · simpa only [P, coeff_sub, orbitMonicPolynomial_coeff_lt s _ j hj] using hinc k ⟨j, hj⟩
    · rw [coeff_sub, show (P (k + 2)).coeff j = (P k).coeff j by
          simp only [P, orbitMonicPolynomial_coeff_ge s _ j (le_of_not_gt hj)], sub_self, abs_zero]
      exact mul_nonneg hA.le (sub_nonneg.mpr (hv k).2)
  have hpB (k j : ℕ) : |(P k).coeff j| ≤ B := by
    by_cases hj : j < s
    · simpa only [P, orbitMonicPolynomial_coeff_lt s _ j hj] using hcoeffB k ⟨j, hj⟩
    · dsimp only [P]
      rw [orbitMonicPolynomial_coeff_ge s _ j (le_of_not_gt hj)]
      split_ifs <;> norm_num <;> linarith
  let Cq := (2 * (s : ℝ) + 1) * B * A
  have hCq : 0 < Cq := by dsimp [Cq]; positivity
  have hstepq (k j : ℕ) : |(q (k + 1) - q k).coeff j| ≤ Cq * (H (k + 1) - H k) := by
    have hd : (P (k + 2) - P k).natDegree ≤ s :=
      (natDegree_sub_le _ _).trans (max_le
        (orbitMonicPolynomial_monic_natDegree _ _).2.le
        (orbitMonicPolynomial_monic_natDegree _ _).2.le)
    have hfactor : q (k + 1) - q k = P (k + 1) * (P (k + 2) - P k) := by
      dsimp [q]
      ring
    rw [hfactor]
    have hb := productCoeffBound hBpos.le (mul_nonneg hA.le (sub_nonneg.mpr ((hv k).2)))
      (P (k + 1)) (P (k + 2) - P k)
      (orbitMonicPolynomial_monic_natDegree _ _).2.le hd (hpB _) (hstepP _) j
    exact hb.trans_eq (by dsimp [Cq]; ring)
  have hsum : HasSum (fun k ↦ H (k + 1) - H k) (h - H 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ sub_nonneg.mpr ((hv k).2)) _).2
    simpa only [Finset.sum_range_sub] using hHt.sub tendsto_const_nhds
  obtain ⟨ae, ao, he, ho⟩ := finiteVector_tendsto_by_parity_of_summable_twoStep a
    fun j ↦ Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ hinc k j)
      (hsum.summable.mul_left A)
  let Pe := orbitMonicPolynomial s ae
  let Po := orbitMonicPolynomial s ao
  have hPe (j : ℕ) : Tendsto (fun n ↦ (P (2 * n)).coeff j) atTop (𝓝 (Pe.coeff j)) :=
    orbitMonicPolynomial_coeff_convergence he j
  have hPo (j : ℕ) : Tendsto (fun n ↦ (P (2 * n + 1)).coeff j) atTop (𝓝 (Po.coeff j)) :=
    orbitMonicPolynomial_coeff_convergence ho j
  have hPe' (j : ℕ) : Tendsto (fun n ↦ (P (2 * n + 2)).coeff j) atTop (𝓝 (Pe.coeff j)) := by
    simpa only [Function.comp_def, Nat.mul_add, Nat.mul_one] using
      (hPe j).comp (tendsto_add_atTop_nat 1)
  have hqe (j : ℕ) : Tendsto (fun n ↦ (q (2 * n)).coeff j) atTop (𝓝 ((Pe * Po).coeff j)) := by
    simpa only [q, coeff_mul] using
      tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal j) fun p _ ↦ (hPe p.1).mul (hPo p.2)
  have hqo (j : ℕ) : Tendsto (fun n ↦ (q (2 * n + 1)).coeff j) atTop (𝓝 ((Pe * Po).coeff j)) := by
    rw [mul_comm Pe Po]
    simpa only [q, coeff_mul, Nat.add_assoc] using
      tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal j) fun p _ ↦ (hPo p.1).mul (hPe' p.2)
  have hqt (j : ℕ) : Tendsto (fun k ↦ (q k).coeff j) atTop (𝓝 ((Pe * Po).coeff j)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hqe j) ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hqo j) ε hε
    refine ⟨2 * (max N M), fun k hk ↦ ?_⟩
    have hNm : N ≤ k / 2 := by have := le_max_left N M; omega
    have hMm : M ≤ k / 2 := by have := le_max_right N M; omega
    by_cases hrem : k % 2 = 0
    · rw [show k = 2 * (k / 2) by omega]
      exact hN _ hNm
    · rw [show k = 2 * (k / 2) + 1 by omega]
      exact hM _ hMm
  have htail (k j : ℕ) : |(q k - Pe * Po).coeff j| ≤ Cq * (h - H k) := by
    simpa only [coeff_sub] using
      tailBoundOfOneStep (fun k ↦ by simpa only [coeff_sub] using hstepq k j) hHt (hqt j) k
  have heach := orbitMonicPolynomial_monic_natDegree s ae
  have hoach := orbitMonicPolynomial_monic_natDegree s ao
  refine ⟨h, A + Cq, hh, add_pos hA hCq, hm, hHt, Pe, Po, heach.1, hoach.1,
    heach.2, hoach.2, hPe, hPo, ?_, ?_, ?_⟩
  · intro k j
    change |(P (k + 2) - P k).coeff j| + |(q (k + 1) - q k).coeff j| ≤ _
    exact (add_le_add (hstepP k j) (hstepq k j)).trans_eq (by ring)
  · intro k j
    change |(q k - Pe * Po).coeff j| ≤ _
    exact (htail k j).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (le_ciSup hBdd k)))
  · let N : ℝ := ((2 * s : ℕ) : ℝ) + 1
    have hN : 0 < N := by dsimp [N]; positivity
    refine ⟨N * (A + Cq), mul_pos hN (add_pos hA hCq), ?_, ?_⟩
    · intro k
      have hd : 0 ≤ H (k + 1) - H k := sub_nonneg.mpr (hm (Nat.le_succ _))
      change euclideanCoefficientNorm (2 * s) (P (k + 2) - P k) +
        euclideanCoefficientNorm (2 * s) (q (k + 1) - q k) ≤ _
      have hPnorm := euclideanCoefficientNorm_le (d := 2 * s)
        (mul_nonneg hA.le hd) (hstepP k)
      have hqnorm := euclideanCoefficientNorm_le (d := 2 * s)
        (mul_nonneg hCq.le hd) (hstepq k)
      exact (add_le_add hPnorm hqnorm).trans_eq (by dsimp [N]; ring)
    · intro k
      have hd : 0 ≤ h - H k := sub_nonneg.mpr (le_ciSup hBdd k)
      change euclideanCoefficientNorm (2 * s) (q k - Pe * Po) ≤ _
      have hnorm := euclideanCoefficientNorm_le (d := 2 * s) (mul_nonneg hCq.le hd) (htail k)
      exact hnorm.trans (by dsimp [N] at hN ⊢; nlinarith [mul_nonneg hN.le (mul_nonneg hA.le hd)])

theorem uniformGramFromPositiveMinimum.{u} : UniformGramFromPositiveMinimum.{u} := by
  intro ι _ s x w E hx hE hw hmass hmin
  classical
  let K := closure (Set.range w)
  have hcube : K ⊆ Set.Icc (0 : ι → ℝ) 1 := by
    apply closure_minimal _ isClosed_Icc
    rintro W ⟨k, rfl⟩
    refine ⟨fun i ↦ hw k i, fun i ↦ ?_⟩
    change w k i ≤ 1
    rw [← hmass k]
    exact Finset.single_le_sum (fun j _ ↦ hw k j) (Finset.mem_univ i)
  have hcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hcube
  have hnonneg : ∀ W ∈ K, ∀ i, 0 ≤ W i := fun W hW i ↦ (hcube hW).1 i
  have hsub : ∀ W ∈ K, ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < W (e j) := by
    intro W hW
    let J := Finset.univ.filter (fun i ↦ 0 < W i)
    have hj : s < J.card := by
      by_contra! hn
      let F : ℝ[X] := X ^ (s - J.card) * Lagrange.nodal J x
      have hF : F.Monic := (monic_X_pow _).mul Lagrange.nodal_monic
      have hdeg : F.natDegree = s := by
        dsimp only [F]
        rw [natDegree_X_pow_mul (s - J.card) Lagrange.nodal_ne_zero, Lagrange.natDegree_nodal, Nat.add_sub_of_le hn]
      let V : Set (ι → ℝ) := {Z | E ≤ ∑ i, Z i * (F.eval (x i)) ^ 2}
      have hclosed : IsClosed V := by
        apply isClosed_le continuous_const
        exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
      have hsmall : K ⊆ V := by
        apply closure_minimal _ hclosed
        rintro Z ⟨k, rfl⟩
        exact hmin k F hF hdeg
      have htot : (∑ i, W i * (F.eval (x i)) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hWi : 0 < W i
        · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨hi, hWi⟩
          simp only [F, eval_mul, eval_pow, eval_X, Lagrange.eval_nodal_at_node hiJ,
            mul_zero, zero_pow (by decide : 2 ≠ 0)]
        · rw [le_antisymm (le_of_not_gt hWi) (hnonneg W hW i), zero_mul]
      exact hE.not_ge (by simpa only [V, Set.mem_ofPred_eq, htot] using hsmall hW)
    have hc : Fintype.card (Fin (s + 1)) ≤ Fintype.card (↥J) := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using (Nat.succ_le_of_lt hj)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨e.trans (Function.Embedding.subtype (fun i ↦ i ∈ J)), fun j ↦ ?_⟩
    exact (Finset.mem_filter.mp (e j).2).2
  refine ⟨hsub, exists_uniform_finiteMomentGram_inverse_bound_of_pointwise_positive_subsystem
    x hcompact hnonneg ?_⟩
  intro W hW
  obtain ⟨e, he⟩ := hsub W hW
  let f : Fin s ↪ ι := (Fin.castSuccEmb (n := s)).trans e
  exact ⟨f, hx.comp f.injective, fun j ↦ he j.castSucc⟩

theorem positiveWeightLimitLevel.{u} : PositiveWeightLimitLevel.{u} := by
  intro ι _ w H q h Q L φ hw hφ hwlim hH hq hvar i hi
  have hsucc : Tendsto (fun k : ℕ ↦ H (k + 1)) atTop (𝓝 h) :=
    hH.comp (tendsto_add_atTop_nat 1)
  have hHL : Tendsto (fun k : ℕ ↦ H (φ k + 1)) atTop (𝓝 h) :=
    hsucc.comp hφ
  have hrhs : Tendsto (fun k : ℕ ↦ H (φ k + 1) * (H (φ k + 1) - H (φ k))) atTop (𝓝 0) := by
    simpa using hHL.mul (hHL.sub (hH.comp hφ))
  have hwi := tendsto_pi_nhds.1 hwlim i
  have hq' : Tendsto (fun k : ℕ ↦ q (φ k) i - H (φ k + 1)) atTop (𝓝 (Q i - h)) :=
    ((hq i).comp hφ).sub hHL
  have hterm : Tendsto (fun k : ℕ ↦ w (φ k) i * (q (φ k) i - H (φ k + 1)) ^ 2)
      atTop (𝓝 (L i * (Q i - h) ^ 2)) := hwi.mul (hq'.pow 2)
  have hle (k : ℕ) : w (φ k) i * (q (φ k) i - H (φ k + 1)) ^ 2 ≤
      H (φ k + 1) * (H (φ k + 1) - H (φ k)) := by
    rw [← hvar (φ k)]
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hw (φ k) j) (sq_nonneg (q (φ k) j - H (φ k + 1))))
      (Finset.mem_univ i)
  have hz := le_of_tendsto_of_tendsto' hterm hrhs hle
  by_contra hne
  exact (mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).not_ge hz

private theorem eval_orbitMonicPolynomial (s : ℕ) (c : Fin s → ℝ) (t : ℝ) :
    (orbitMonicPolynomial s c).eval t = generalMonicEval s c t := by
  simp only [orbitMonicPolynomial, generalMonicEval, lowerPolynomialEval,
    eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]

private theorem monicNormMinimum
    {ι : Type*} [Fintype ι] (s : ℕ) (x w : ι → ℝ) (c : Fin s → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (horth : ∀ j : Fin s, (∑ i, w i * generalMonicEval s c (x i) * x i ^ (j : ℕ)) = 0)
    (F : ℝ[X]) (hF : F.Monic) (hdeg : F.natDegree = s) :
    (∑ i, w i * generalMonicEval s c (x i) ^ 2) ≤ ∑ i, w i * (F.eval (x i)) ^ 2 := by
  let P := orbitMonicPolynomial s c
  have hP := orbitMonicPolynomial_monic_natDegree s c
  have hpdeg : P.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hP.1.ne_zero, hP.2]
  have hfdeg : F.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hF.ne_zero, hdeg]
  have hZ : (F - P).degree < (s : WithBot ℕ) := by
    rw [← hfdeg]
    exact degree_sub_lt_left (hfdeg.trans hpdeg.symm) hF.ne_zero
      (hF.leadingCoeff.trans hP.1.leadingCoeff.symm)
  have hZorth : (∑ i, w i * generalMonicEval s c (x i) * (F - P).eval (x i)) = 0 := by
    by_cases hZ0 : F - P = 0
    · simp [hZ0]
    have hnd := (natDegree_lt_iff_degree_lt hZ0).mpr hZ
    calc
      _ = ∑ i, ∑ j ∈ Finset.range s, (F - P).coeff j *
          (w i * generalMonicEval s c (x i) * x i ^ j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [eval_eq_sum_range' hnd, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j hj
        rw [← Finset.mul_sum, horth ⟨j, Finset.mem_range.mp hj⟩, mul_zero]
  have hquad :
      (∑ i, w i * (F.eval (x i)) ^ 2) =
      (∑ i, w i * generalMonicEval s c (x i) ^ 2) +
        (∑ i, w i * ((F - P).eval (x i)) ^ 2) := by
    calc
      _ = ∑ i, (w i * generalMonicEval s c (x i) ^ 2 +
          w i * ((F - P).eval (x i)) ^ 2 +
          2 * (w i * generalMonicEval s c (x i) * (F - P).eval (x i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [P, eval_sub, eval_orbitMonicPolynomial]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hZorth, mul_zero, add_zero]
  rw [hquad]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))

theorem spectralOrbitMomentBounds.{u} : SpectralOrbitMomentBounds.{u} := by
  intro ι _ s x w a H hx hw hmass hH hnorm hupdate horth
  have hmono : Monotone H := monotone_nat_of_le_succ fun k ↦
    (spectralVarianceStep s x (w k) (w (k + 1)) (a k) (a (k + 1)) (H k) (H (k + 1))
      (hw k) (hmass k) (hH k) (hH (k + 1)) (hnorm k) (hnorm (k + 1))
      (hupdate k) (horth k)).2
  have hmin (k : ℕ) (F : ℝ[X]) (hF : F.Monic) (hdeg : F.natDegree = s) :
      H k ≤ ∑ i, w k i * (F.eval (x i)) ^ 2 := by
    rw [hnorm]
    exact monicNormMinimum s x (w k) (a k) (hw k) (horth k) F hF hdeg
  obtain ⟨hsub, G, hG, hGi⟩ := uniformGramFromPositiveMinimum s x w (H 0) hx (hH 0)
    hw hmass (fun k F hF hdeg ↦ (hmono (Nat.zero_le k)).trans (hmin k F hF hdeg))
  have hGram (k : ℕ) := hGi (w k) (subset_closure (Set.mem_range_self k))
  let M := 1 + ∑ i : ι, ∑ j ∈ Finset.range (2 * s + 1), |x i| ^ j
  have hM : 0 < M := by dsimp [M]; positivity
  have hpow (i : ι) (j : ℕ) (hj : j ≤ 2 * s) : |x i| ^ j ≤ M := by
    calc
      _ ≤ ∑ l ∈ Finset.range (2 * s + 1), |x i| ^ l :=
        Finset.single_le_sum (fun l _ ↦ pow_nonneg (abs_nonneg _) l)
          (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ k : ι, ∑ l ∈ Finset.range (2 * s + 1), |x k| ^ l :=
        Finset.single_le_sum (f := fun k : ι ↦ ∑ l ∈ Finset.range (2 * s + 1), |x k| ^ l)
          (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ pow_nonneg (abs_nonneg (x k)) l)
          (Finset.mem_univ i)
      _ ≤ M := by dsimp [M]; linarith
  have hweighted (k j : ℕ) (hj : j ≤ 2 * s) :
      (∑ i : ι, w k i * |x i| ^ j) ≤ M := by
    calc
      _ ≤ ∑ i : ι, w k i * M := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hpow i j hj) (hw k i)
      _ = M := by rw [← Finset.sum_mul, hmass, one_mul]
  have hHb : BddAbove (Set.range H) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h := hmin k (X ^ s) (monic_X_pow s) (natDegree_X_pow (R := ℝ) s)
    simp only [eval_pow, eval_X] at h
    refine h.trans ?_
    trans ∑ i : ι, w k i * |x i| ^ (2 * s)
    · apply Finset.sum_le_sum
      intro i hi
      rw [pow_mul, sq_abs]
      ring_nf
      rfl
    · exact hweighted k _ le_rfl
  have hmoment (k : ℕ) :
      (finiteMomentGram s x (w k)).mulVec (a k) =
      (fun j : Fin s ↦ -∑ i : ι, w k i * x i ^ (s + (j : ℕ))) := by
    funext j
    rw [finiteMomentGram_mulVec]
    have hsum := horth k j
    rw [show (∑ i, w k i * generalMonicEval s (a k) (x i) * x i ^ (j : ℕ)) =
      (∑ i, w k i * x i ^ (s + (j : ℕ))) +
        (∑ i, w k i * lowerPolynomialEval (a k) (x i) * x i ^ (j : ℕ)) by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [generalMonicEval, pow_add]
          ring] at hsum
    linarith only [hsum]
  have hvec (k : ℕ) (j : Fin s) : |-(∑ i, w k i * x i ^ (s + (j : ℕ)))| ≤ M := by
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (hw k _), abs_pow]
    have h := hweighted k (s + (j : ℕ)) (by have := j.isLt; omega)
    simpa only [abs_of_nonneg (hw k _)] using h
  have hcoeff (k : ℕ) (j : Fin s) : |a k j| ≤ G * M :=
    (coefficient_abs_le_of_leftInverse (hGram k).1 (hmoment k) hM.le (hvec k) j).trans
      (mul_le_mul_of_nonneg_right (hGram k).2 hM.le)
  let B := max 1 (max (G * M) (M + (s : ℝ) * (G * M * M)))
  have hB₀ : 1 ≤ B := le_max_left _ _
  have hB₁ : G * M ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂ : M + (s : ℝ) * (G * M * M) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hHb, hsub, B, G, hB₀, hG, ?_, fun k j ↦ (hcoeff k j).trans hB₁, hGram⟩
  intro k i j
  refine le_trans ?_ hB₂
  have hpowj : |x i| ^ (s + (j : ℕ)) ≤ M :=
    hpow i _ (by have := j.isLt; omega)
  have hsum : |(∑ l : Fin s, a k l * x i ^ ((l : ℕ) + (j : ℕ)))| ≤
      (s : ℝ) * (G * M * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _l : Fin s, G * M * M := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul, abs_pow]
        exact mul_le_mul (hcoeff k l) (hpow i _ (by have := j.isLt; have := l.isLt; omega))
          (pow_nonneg (abs_nonneg _) _) (mul_nonneg hG.le hM.le)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = |x i ^ (s + (j : ℕ)) + (∑ l : Fin s, a k l * x i ^ ((l : ℕ) + (j : ℕ)))| := by
      congr 1
      simp only [generalMonicEval, lowerPolynomialEval, pow_add, add_mul, Finset.sum_mul, mul_assoc]
    _ ≤ |x i| ^ (s + (j : ℕ)) + |(∑ l : Fin s, a k l * x i ^ ((l : ℕ) + (j : ℕ)))| := by
      simpa only [abs_pow] using abs_add_le (x i ^ (s + (j : ℕ)))
        (∑ l : Fin s, a k l * x i ^ ((l : ℕ) + (j : ℕ)))
    _ ≤ M + (s : ℝ) * (G * M * M) := add_le_add hpowj hsum

private theorem polynomialEval_tendsto_of_natDegree_le
    {d : ℕ} {P : ℕ → ℝ[X]} {Q : ℝ[X]}
    (hP : ∀ k, (P k).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (h : ∀ j, Tendsto (fun k ↦ (P k).coeff j) atTop (𝓝 (Q.coeff j))) (x : ℝ) :
    Tendsto (fun k ↦ (P k).eval x) atTop (𝓝 (Q.eval x)) := by
  have hP' (k : ℕ) := eval_eq_sum_range' (lt_of_le_of_lt (hP k) (Nat.lt_succ_self d)) x
  rw [eval_eq_sum_range' (lt_of_le_of_lt hQ (Nat.lt_succ_self d)) x]
  simp only [hP']
  exact tendsto_finsetSum _ fun j _ ↦ (h j).mul tendsto_const_nhds

theorem finiteSpectralOrbitCoefficientLimits.{u} : FiniteSpectralOrbitCoefficientLimits.{u} := by
  intro ι _ s x w a H hx hw hmass hH hnorm hupdate horth
  dsimp only
  obtain ⟨hBdd, hsub, B, G, hB, hG, hEval, hcoeff, hGram⟩ :=
    spectralOrbitMomentBounds s x w a H hx hw hmass hH hnorm hupdate horth
  have he := coefficientLimitsFromMomentBounds s x w a H B G
    hw hmass hH hBdd hB hG hnorm hupdate horth hEval hcoeff hGram
  obtain ⟨h, C, hh, hC, hm, hHt, Pe, Po, hme, hmo, hde, hdo, hPe, hPo,
    himprove, htail, hn⟩ := he
  let P (k : ℕ) := orbitMonicPolynomial s (a k)
  let q (k : ℕ) := P k * P (k + 1)
  let Q := Pe * Po
  have hq (j : ℕ) : Tendsto (fun k ↦ (q k).coeff j) atTop (𝓝 (Q.coeff j)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have h₀ : Tendsto (fun k ↦ C * (h - H k)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).mul
        ((tendsto_const_nhds (x := h)).sub hHt))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h₀ ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hs : C * (h - H k) < ε :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN k hk)
    exact (by simpa only [q, Q, P, coeff_sub] using htail k j : 
      |(q k).coeff j - Q.coeff j| ≤ C * (h - H k)).trans_lt hs
  refine ⟨hsub, h, C, hh, hC, hm, hHt, Pe, Po, hme, hmo, hde, hdo,
    hPe, hPo, himprove, htail, hn, hq, ?_⟩
  have hqdeg (k : ℕ) : (q k).natDegree ≤ 2 * s := by
    have h : (q k).natDegree ≤ (P k).natDegree + (P (k + 1)).natDegree := natDegree_mul_le
    simpa only [P, (orbitMonicPolynomial_monic_natDegree _ _).2, two_mul] using h
  have hQdeg : Q.natDegree ≤ 2 * s := by
    have h : Q.natDegree ≤ Pe.natDegree + Po.natDegree := natDegree_mul_le
    simpa only [hde, hdo, two_mul] using h
  have hvar (k : ℕ) :
      (∑ i, w k i * ((q k).eval (x i) - H (k + 1)) ^ 2) =
        H (k + 1) * (H (k + 1) - H k) := by
    simpa only [q, P, eval_mul, eval_orbitMonicPolynomial] using
      (spectralVarianceStep s x (w k) (w (k + 1)) (a k) (a (k + 1)) (H k) (H (k + 1))
        (hw k) (hmass k) (hH k) (hH (k + 1)) (hnorm k) (hnorm (k + 1))
        (hupdate k) (horth k)).1
  intro L φ hφ hW
  exact positiveWeightLimitLevel w H (fun k i ↦ (q k).eval (x i)) h
    (fun i ↦ Q.eval (x i)) L φ hw hφ hW hHt
    (fun i ↦ polynomialEval_tendsto_of_natDegree_le hqdeg hQdeg hq (x i)) hvar

end RestartedCG
