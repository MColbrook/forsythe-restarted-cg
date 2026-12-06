module
public import Krylov.HermitianCoefficients
public import RestartedCG.CoefficientLimits
public import ProofProject.GeneralParityConvergence

/-! # Limits of the Hermitian residual polynomials

The finite-dimensional parity theorem and the positive limiting-weight lemma are due to
Colbrook, Stepaniants and Townsend. The coefficient norm, product and telescoping estimates
follow `RestartedCG.CoefficientLimits`.
-/
@[expose] public section
noncomputable section

open scoped BigOperators Topology
open Filter Polynomial ProofProject
open RestartedCG (euclideanCoefficientNorm)

namespace ForsytheKrylov.Hermitian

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

private def polyOf {d : ℕ} (a : Fin d → ℝ) : ℝ[X] := ∑ i : Fin d, C (a i)*X^i.val

private theorem polyOf_coeff {d : ℕ} (a : Fin d → ℝ) (j : ℕ) :
    (polyOf a).coeff j = if h : j < d then a ⟨j,h⟩ else 0 := by
  rw [polyOf, finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j,h⟩ : Fin d)]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro l hl hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (fun h' ↦ hne (Fin.ext h'.symm)), mul_zero]
    · simp
  · apply Finset.sum_eq_zero; intro l _
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by have := l.isLt; omega), mul_zero]

variable {ι : Type*} [Fintype ι]

/-- Parity limits of the residual polynomials and estimates for their coefficient vectors in
Euclidean norm. -/
theorem polynomial_limits {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hm : ∀ k, minimizes s x (w k) (p k)) (hpos : ∀ k, 0 < energy x (w k) (p k))
    (hstep : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2/energy x (w k) (p k)) :
    let H := fun k ↦ energy x (w k) (p k)
    let q := fun k ↦ p k*p (k+1)
    ∃ (h C : ℝ) (Pe Po : ℝ[X]), 0 < h ∧ Monotone H ∧ Tendsto H atTop (𝓝 h) ∧
      0 < C ∧ admissible s Pe ∧ admissible s Po ∧
      (∀ j, Tendsto (fun k ↦ (p (2*k)).coeff j) atTop (𝓝 (Pe.coeff j))) ∧
      (∀ j, Tendsto (fun k ↦ (p (2*k+1)).coeff j) atTop (𝓝 (Po.coeff j))) ∧
      (∀ k, euclideanCoefficientNorm (2*s) (p (k+2)-p k) +
        euclideanCoefficientNorm (2*s) (q (k+1)-q k) ≤ C*(H (k+1)-H k)) ∧
      (∀ k, euclideanCoefficientNorm (2*s) (q k-Pe*Po) ≤ C*(h-H k)) ∧
      (∀ j, Tendsto (fun k ↦ (q k).coeff j) atTop (𝓝 ((Pe*Po).coeff j))) := by
  intro H q
  obtain ⟨hmono,h,hpos',_,hHt⟩ := energy_limit hw hw1 hm hpos hstep
  have hδ k := sub_nonneg.mpr (hmono (Nat.le_succ k))
  have hδ' k : 0 ≤ h - H k := sub_nonneg.mpr
    (le_of_tendsto_of_tendsto tendsto_const_nhds hHt
      ((eventually_ge_atTop k).mono fun l hl ↦ hmono hl))
  obtain ⟨A,hA,hd⟩ := coefficient_increment hx hx0 hw hw1 hm hpos hstep
  obtain ⟨B,hB,hbc,_⟩ := coefficient_bounds hx hx0 hw hw1 hm (hpos 0)
    (fun k ↦ hmono (Nat.zero_le k))
  let U := (2*(s:ℝ)+1)*B*A
  have hU : 0 < U := by dsimp [U]; positivity
  have hqstep (k j : ℕ) : |(q (k+1)-q k).coeff j| ≤ U*(H (k+1)-H k) := by
    have heq : q (k+1)-q k = p (k+1)*(p (k+2)-p k) := by dsimp [q]; ring
    rw [heq]
    have est := productCoeffBound hB.le (mul_nonneg hA.le (hδ k))
      (p (k+1)) (p (k+2)-p k) (hm _).1.2
      ((natDegree_sub_le _ _).trans (max_le (hm _).1.2 (hm _).1.2)) (hbc _) (hd k) j
    exact est.trans_eq (by dsimp [U,H]; ring)
  have hsum : HasSum (fun k ↦ H (k+1)-H k) (h-H 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hδ _).2
    have heq (t : ℕ) : (∑ k ∈ Finset.range t, (H (k+1) - H k)) = H t-H 0 :=
      Finset.sum_range_sub H t
    change Tendsto (fun t ↦ ∑ k ∈ Finset.range t, (H (k+1)-H k)) atTop (𝓝 (h-H 0))
    simp only [heq]
    exact hHt.sub (tendsto_const_nhds (x := H 0))
  let a := fun k (j : Fin (s+1)) ↦ (p k).coeff j
  obtain ⟨ae,ao,hae,hao⟩ := finiteVector_tendsto_by_parity_of_summable_twoStep a
    (fun j ↦ Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦
      by simpa only [a, coeff_sub] using hd k j) (hsum.summable.mul_left A))
  let Pe := polyOf ae
  let Po := polyOf ao
  have hcoeff {ind : ℕ → ℕ} {b : Fin (s+1) → ℝ} (ht : Tendsto (a ∘ ind) atTop (𝓝 b))
      (j : ℕ) : Tendsto (fun k ↦ (p (ind k)).coeff j) atTop (𝓝 ((polyOf b).coeff j)) := by
    rw [polyOf_coeff]; split_ifs with hj
    · exact tendsto_pi_nhds.mp ht ⟨j,hj⟩
    · have hz (k) : (p (ind k)).coeff j = 0 := coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hm _).1.2 (by omega))
      simpa only [hz] using (tendsto_const_nhds (x := (0:ℝ)))
  have he := hcoeff (ind := fun k ↦ 2*k) hae
  have ho := hcoeff (ind := fun k ↦ 2*k+1) hao
  have hadm {ind : ℕ → ℕ} {b : Fin (s+1) → ℝ} (ht : Tendsto (a ∘ ind) atTop (𝓝 b)) :
      admissible s (polyOf b) := by
    constructor
    · rw [← coeff_zero_eq_eval_zero]
      apply tendsto_nhds_unique (hcoeff ht 0)
      simpa only [coeff_zero_eq_eval_zero, (hm _).1.1] using (tendsto_const_nhds (x := (1:ℝ)))
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp [polyOf_coeff, show ¬ j < s+1 by omega]
  have he' (j : ℕ) : Tendsto (fun k ↦ (p (2*k+2)).coeff j) atTop (𝓝 (Pe.coeff j)) := by
    simpa only [Function.comp_def, Nat.mul_add, Nat.mul_one] using
      (he j).comp (tendsto_add_atTop_nat 1)
  have hqe (j : ℕ) : Tendsto (fun k ↦ (q (2*k)).coeff j) atTop (𝓝 ((Pe*Po).coeff j)) := by
    simpa only [q,coeff_mul] using tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal j)
      fun v _ ↦ (he v.1).mul (ho v.2)
  have hqo (j : ℕ) : Tendsto (fun k ↦ (q (2*k+1)).coeff j) atTop (𝓝 ((Pe*Po).coeff j)) := by
    rw [mul_comm Pe Po]
    simpa only [q,coeff_mul,Nat.add_assoc] using tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal j)
      fun v _ ↦ (ho v.1).mul (he' v.2)
  have hqt (j : ℕ) : Tendsto (fun k ↦ (q k).coeff j) atTop (𝓝 ((Pe*Po).coeff j)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨l, hl⟩ := Metric.tendsto_atTop.mp (hqe j) ε hε
    obtain ⟨m, hm'⟩ := Metric.tendsto_atTop.mp (hqo j) ε hε
    refine ⟨2*max l m, fun k hk ↦ ?_⟩
    rcases Nat.even_or_odd' k with ⟨t,rfl|rfl⟩
    · exact hl _ (by have := le_max_left l m; omega)
    · exact hm' _ (by have := le_max_right l m; omega)
  have htail (k j : ℕ) : |(q k-Pe*Po).coeff j| ≤ U*(h-H k) := by
    simpa only [coeff_sub] using tailBoundOfOneStep
      (fun k ↦ by simpa only [coeff_sub] using hqstep k j) hHt (hqt j) k
  let N := ((2*s : ℕ) : ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨h,N*(A+U),Pe,Po,hpos',hmono,hHt,mul_pos hN (add_pos hA hU),
    hadm (ind := fun k ↦ 2*k) hae, hadm (ind := fun k ↦ 2*k+1) hao,he,ho,?_,?_,hqt⟩
  · intro k
    have h1 := euclideanCoefficientNorm_le (d := 2*s) (mul_nonneg hA.le (hδ k)) (hd k)
    have h2 := euclideanCoefficientNorm_le (d := 2*s) (mul_nonneg hU.le (hδ k)) (hqstep k)
    exact (add_le_add h1 h2).trans_eq (by dsimp [N,H]; ring)
  · intro k
    have h1 := euclideanCoefficientNorm_le (d := 2*s) (mul_nonneg hU.le (hδ' k)) (htail k)
    change _ ≤ N*(A+U)*(h-H k)
    exact h1.trans (by change N*(U*(h-H k)) ≤ _; nlinarith [mul_nonneg hN.le (mul_nonneg hA.le (hδ' k))])

/-- Distinct active eigenvalues, counted without multiplicity. -/
def activeValues (x W : ι → ℝ) : Finset ℝ :=
  (Finset.univ.filter (fun i ↦ 0 < W i)).image x

theorem strict_energy_limit {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 2 ≤ s) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hm : ∀ k, minimizes s x (w k) (p k))
    {h : ℝ} (ht : Tendsto (fun k ↦ energy x (w k) (p k)) atTop (𝓝 h)) : h < 1 := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with hi | hi
    · let _ := hi
      have hh := hw1 0
      simp at hh
    · exact hi
  let M := Finset.univ.image (fun i ↦ |x i|)
  have hmem (i) : |x i| ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hne : M.Nonempty := ⟨_,hmem i₀⟩
  let a := M.min' hne
  let b := M.max' hne
  have ha : 0 < a := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (M.min'_mem hne)
    change 0 < M.min' hne
    rw [← hj]
    exact abs_pos.mpr (hx0 j)
  have hbounds (i) : a ≤ |x i| ∧ |x i| ≤ b :=
    ⟨M.min'_le _ (hmem i), M.le_max' _ (hmem i)⟩
  have hbound k := quadratic_contraction hs ha ((hbounds i₀).1.trans (hbounds i₀).2)
    hbounds (hw k) (hw1 k) (hm k)
  exact (le_of_tendsto ht (Eventually.of_forall fun k ↦ (hbound k).1)).trans_lt (hbound 0).2

theorem support_of_limits {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx0 : ∀ i, x i ≠ 0) (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hm : ∀ k, minimizes s x (w k) (p k)) (hpos : ∀ k, 0 < energy x (w k) (p k))
    (hstep : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2/energy x (w k) (p k))
    {h : ℝ} {Q : ℝ[X]} (hQ0 : Q.eval 0 = 1) (hdeg : Q.natDegree ≤ 2*s)
    (ht : Tendsto (fun k ↦ energy x (w k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k ↦ (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (W : ι → ℝ) (seq : ℕ → ℕ) (hseq : Tendsto seq atTop atTop)
    (hW : Tendsto (w ∘ seq) atTop (𝓝 W)) :
    (∀ t ∈ activeValues x W, Q.eval t = h) ∧
      s+1 ≤ (activeValues x W).card ∧ (h < 1 → (activeValues x W).card ≤ 2*s) := by
  classical
  let H := fun k ↦ energy x (w k) (p k)
  have hd k : (p k*p (k+1)).natDegree ≤ 2*s :=
    (natDegree_mul_le.trans (Nat.add_le_add (hm _).1.2 (hm _).1.2)).trans_eq (by omega)
  have heval (i) : Tendsto (fun k ↦ (p k).eval (x i)*(p (k+1)).eval (x i)) atTop
      (𝓝 (Q.eval (x i))) := by
    have hf (k) := (p k*p (k+1)).eval_eq_sum_range' (Nat.lt_succ_of_le (hd k)) (x i)
    rw [Q.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp only [← eval_mul, hf]
    exact tendsto_finsetSum _ (fun j _ ↦ (hQ j).mul_const _)
  have hvar (k : ℕ) := (variance_identity (hw1 k) (hm k) (hm (k+1)).1 (hpos k).ne').2.2
  have hl := RestartedCG.positiveWeightLimitLevel w H
    (fun k i ↦ (p k).eval (x i)*(p (k+1)).eval (x i)) h (fun i ↦ Q.eval (x i)) W seq
    hw hseq hW ht heval (by
      intro k
      have heq : (fun i ↦ w k i * (p k).eval (x i)^2 / energy x (w k) (p k)) = w (k+1) :=
        funext fun i ↦ (hstep k i).symm
      simpa only [heq,H] using hvar k)
  have hon (t) (ht : t ∈ activeValues x W) : Q.eval t = h := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact hl i (Finset.mem_filter.mp hi).2
  refine ⟨hon,?_,?_⟩
  · have mono := (energy_limit hw hw1 hm hpos hstep).1
    apply limiting_grade (hpos 0) (fun k ↦ mono (Nat.zero_le k)) hm
      (fun i ↦ tendsto_pi_nhds.mp hW i)
    · rintro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact hx0 i
    · intro i hi
      have hnonneg : 0 ≤ W i := ge_of_tendsto (tendsto_pi_nhds.mp hW i)
        (Eventually.of_forall (fun k ↦ hw (seq k) i))
      exact Finset.mem_image_of_mem x (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_le_of_ne hnonneg hi.symm⟩)
  · intro hh
    let R := Q-C h
    have hR : R ≠ 0 := by
      intro hz
      have hc := congrArg (Polynomial.eval 0) hz
      simp only [R, eval_sub, hQ0, eval_C, eval_zero] at hc
      linarith
    have hsubset : activeValues x W ⊆ R.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, mem_roots hR]
      simp [IsRoot, R, hon t ht]
    exact (Finset.card_le_card hsubset).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' R).trans ((natDegree_sub_le _ _).trans (max_le hdeg (by simp)))))

end ForsytheKrylov.Hermitian
