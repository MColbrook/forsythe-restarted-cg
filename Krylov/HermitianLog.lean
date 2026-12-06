module
public import Krylov.HermitianOneLimit
public import RestartedCG.LogCancellation

/-! # Logarithmic interpolation for Hermitian minimum residual iterations

The signed two-step and logarithmic estimates below reuse
`RestartedCG.cancellationByInterpolation` from the Forsythe verification.
For polynomials equal to one at the origin, the interpolation conditions
apply to differences vanishing at the origin. The total coefficient mass
is therefore computed separately.
-/
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped BigOperators Topology
open RestartedCG (logWeightSum logWeightSum_eventually_nondec_of_momentCancellation
  logWeightSum_exists_negative_off_support euclideanCoefficientNorm)
namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [DecidableEq ι]

theorem signed_log_test
    (U V J : Finset ι) (nodes a W : ι → ℝ) (w : ℕ → ι → ℝ)
    (q : ℕ → ℝ[X]) (Q : ℝ[X]) (H : ℕ → ℝ) (h K : ℝ)
    (hK : 0 ≤ K) (hh : 0 < h) (hdisj : Disjoint U V)
    (hQpos : ∀ i ∈ U, Q.eval (nodes i) = h)
    (hQneg : ∀ i ∈ V, Q.eval (nodes i) = -h)
    (hHpos : ∀ k, 0 < H k) (hHle : ∀ k, H k ≤ h)
    (hHlim : Tendsto H atTop (𝓝 h))
    (hwpos : ∀ k i, i ∈ U ∪ V → 0 < w k i)
    (hwone : ∀ k i, i ∈ U ∪ V → w k i ≤ 1)
    (hupdate : ∀ k i, i ∈ U ∪ V →
      w (k + 2) i = w k i * ((q k).eval (nodes i) / √(H k * H (k + 1))) ^ 2)
    (herr : ∀ k i, i ∈ U ∪ V → |(q k - Q).eval (nodes i)| ≤ K * (h - H k))
    (hmoment : ∀ k, (∑ i ∈ U, a i * (q k-Q).eval (nodes i)) =
      ∑ i ∈ V, a i * (q k-Q).eval (nodes i))
    (hB : 0 < ∑ i ∈ U ∪ V, a i)
    (φ : ℕ → ℕ) (p : ℕ) (hφ : StrictMono φ)
    (hsub : ∀ i ∈ U ∪ V, Tendsto (fun m ↦ w (2 * φ m + p) i) atTop (𝓝 (W i)))
    (hJpos : ∀ i ∈ J, 0 < W i)
    (hvan : ∃ i ∈ U ∪ V, 0 < a i ∧ W i = 0) :
    ∃ i ∈ U ∪ V, i ∉ J ∧ a i < 0 := by
  let δ (k : ℕ) : ℝ := h - H k
  let c (k : ℕ) : ℝ := √(H k * H (k + 1))
  let x (k : ℕ) (i : ι) : ℝ :=
    if i ∈ U then (q k - Q).eval (nodes i) / h else - (q k - Q).eval (nodes i) / h
  have hδ : ∀ k, 0 ≤ δ k := fun k ↦ sub_nonneg.mpr (hHle k)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := h)).sub hHlim
  have hc (k : ℕ) : 0 < c k := Real.sqrt_pos.2 (mul_pos (hHpos k) (hHpos _))
  have hgap (k : ℕ) : c k ≤ h - δ k / 2 := by
    have hsq : c k ^ 2 = H k * H (k + 1) := Real.sq_sqrt (mul_nonneg (hHpos k).le (hHpos (k + 1)).le)
    have hp := mul_le_mul_of_nonneg_left (hHle (k + 1)) (hHpos k).le
    have ha : 0 < (H k + h) / 2 := div_pos (add_pos (hHpos k) hh) zero_lt_two
    change c k ≤ h - (h - H k) / 2
    by_contra! ht
    have hmul := mul_pos (show 0 < c k - (H k + h) / 2 by linarith)
      (add_pos (hc k) ha)
    nlinarith [sq_nonneg (H k - h)]
  have hx (k : ℕ) (i : ι) (hi : i ∈ U ∪ V) :
      |x k i| ≤ (K / h) * δ k := by
    unfold x
    split_ifs <;> rw [abs_div, abs_of_pos hh] <;>
      try simp only [abs_neg]
    all_goals
      rw [div_le_iff₀ hh]
      calc
        _ ≤ K * δ k := herr k i hi
        _ = K / h * δ k * h := by field_simp
  have hnew (k : ℕ) (i : ι) (hi : i ∈ U ∪ V) :
      w (k + 2) i = w k i * ((h / c k) * (1 + x k i)) ^ 2 := by
    rw [hupdate k i hi]
    change w k i * ((q k).eval (nodes i) / c k) ^ 2 = _
    by_cases hu : i ∈ U
    · simp only [x, if_pos hu, Polynomial.eval_sub, hQpos i hu]
      have heq : (h / c k) * (1 + ((q k).eval (nodes i) - h) / h) =
          (q k).eval (nodes i) / c k := by
        field_simp [hh.ne', (hc k).ne']
        ring
      rw [heq]
    · have hv : i ∈ V := (Finset.mem_union.mp hi).resolve_left hu
      simp only [x, if_neg hu, Polynomial.eval_sub, hQneg i hv]
      have heq : (h / c k) * (1 + -((q k).eval (nodes i) - -h) / h) =
          -((q k).eval (nodes i) / c k) := by
        field_simp [hh.ne', (hc k).ne']
        ring
      rw [heq]
      ring
  have hcancel (k : ℕ) : (∑ i ∈ U ∪ V, a i * x k i) = 0 := by
    have hu (i : ι) (hi : i ∈ U) :
        a i * x k i = (a i * (q k - Q).eval (nodes i)) / h := by
      dsimp [x]
      rw [if_pos hi]
      ring
    have hv (i : ι) (hi : i ∈ V) :
        a i * x k i = - ((a i * (q k - Q).eval (nodes i)) / h) := by
      have hi' : i ∉ U := fun hui ↦ Finset.disjoint_left.mp hdisj hui hi
      dsimp [x]
      rw [if_neg hi']
      ring
    rw [Finset.sum_union hdisj,
      Finset.sum_congr rfl hu, Finset.sum_congr rfl hv,
      Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div, hmoment k]
    ring
  let B := (∑ i ∈ U ∪ V, a i)/2
  have hmon := logWeightSum_eventually_nondec_of_momentCancellation (U ∪ V)
    a w x δ c (K / h) h B (div_nonneg hK hh.le) hh (half_pos hB)
    hδ hδlim hc hgap hwpos hnew hx (by dsimp [B]; ring) hcancel
  exact logWeightSum_exists_negative_off_support (U ∪ V) J a W w φ p
    hφ hwpos hwone hJpos hsub hvan hmon

/-- Interpolating the quotient by the independent variable reproduces all
degree-`card S` polynomials with zero constant coefficient. -/
theorem interpolate_zero (S : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x S)
    (hx0 : ∀ i ∈ S, x i ≠ 0) (g : ℝ) (F : ℝ[X]) (hF0 : F.eval 0 = 0)
    (hd : F.natDegree ≤ S.card) :
    (∑ i ∈ S, (g/x i)*(Lagrange.basis S x i).eval g * F.eval (x i)) = F.eval g := by
  by_cases hz : F = 0
  · simp [hz]
  obtain ⟨R,hR⟩ := (X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using hF0))
  have hr0 : R ≠ 0 := fun h => hz (by simp [hR,h])
  have hrdeg : R.degree < (S.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hr0]
    have h1 := natDegree_mul (X_ne_zero (R:=ℝ)) hr0
    rw [← hR, natDegree_X] at h1
    exact_mod_cast (show R.natDegree < S.card by omega)
  have hI := Lagrange.eq_interpolate_of_eval_eq _ hx hrdeg (fun _ _ => rfl)
  have hev : R.eval g = ∑ i ∈ S, R.eval (x i) * (Lagrange.basis S x i).eval g := by
    conv_lhs => rw [hI]
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [hR, eval_mul,eval_X,hev,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul,eval_X]
  field_simp [hx0 i hi]


/-- A negative-level node is incompatible with a limit charging the maximum
number of positive-level nodes. The coefficients on the charged nodes need
not have a common sign. -/
theorem full_support_log_exclusion
    (S : Finset ι) (g : ι) (hg : g ∉ S) (x W : ι → ℝ) (hx : Set.InjOn x S)
    (hx0 : ∀ i ∈ S, x i ≠ 0) (w : ℕ → ι → ℝ) (q : ℕ → ℝ[X]) (Q : ℝ[X])
    (H : ℕ → ℝ) (h K : ℝ) (hK : 0 ≤ K) (hh : 0 < h) (hh1 : h < 1)
    (hpos : ∀ i ∈ S, Q.eval (x i) = h) (hneg : Q.eval (x g) = -h)
    (hQ0 : Q.eval 0 = 1) (hQd : Q.natDegree ≤ S.card)
    (hq0 : ∀ k, (q k).eval 0 = 1) (hqd : ∀ k, (q k).natDegree ≤ S.card)
    (hHpos : ∀ k, 0 < H k) (hHle : ∀ k, H k ≤ h) (hHt : Tendsto H atTop (𝓝 h))
    (hwpos : ∀ k i, i ∈ S ∪ {g} → 0 < w k i)
    (hwone : ∀ k i, i ∈ S ∪ {g} → w k i ≤ 1)
    (hupdate : ∀ k i, i ∈ S ∪ {g} →
      w (k + 2) i = w k i * ((q k).eval (x i) / √(H k * H (k + 1))) ^ 2)
    (herr : ∀ k i, i ∈ S ∪ {g} → |(q k - Q).eval (x i)| ≤ K * (h - H k))
    (φ : ℕ → ℕ) (p : ℕ) (hφ : StrictMono φ)
    (hsub : ∀ i ∈ S ∪ {g}, Tendsto (fun m ↦ w (2*φ m+p) i) atTop (𝓝 (W i)))
    (hWpos : ∀ i ∈ S, 0 < W i) (hWg : W g = 0) : False := by
  let a := fun i => if i = g then 1 else (x g/x i)*(Lagrange.basis S x i).eval (x g)
  have hg1 : a g = 1 := by simp [a]
  have hint (F : ℝ[X]) (h0 : F.eval 0 = 0) (hd : F.natDegree ≤ S.card) :
      (∑ i ∈ S, a i * F.eval (x i)) = F.eval (x g) := by
    refine (Finset.sum_congr rfl (fun i hi => ?_)).trans (interpolate_zero S x hx hx0 (x g) F h0 hd)
    simp only [a,if_neg (show i ≠ g from fun heq => hg (heq ▸ hi))]
  have iden := hint (Q-1) (by simp [hQ0]) ((natDegree_sub_le _ _).trans (by simpa))
  simp only [eval_sub,eval_one,hneg] at iden
  have hsum : (∑ i ∈ S, a i)*(h-1) = -h-1 := by
    rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl (fun i hi => by rw [hpos i hi])).symm.trans iden
  have hd : Disjoint S {g} := by simpa
  have hB : 0 < ∑ i ∈ S ∪ {g}, a i := by
    rw [Finset.sum_union hd, Finset.sum_singleton,hg1]
    by_contra! hbad
    have hn := mul_nonneg_of_nonpos_of_nonpos hbad (sub_nonpos.mpr hh1.le)
    linarith
  obtain ⟨i,hi,hiS,hneg'⟩ := signed_log_test S {g} S x a W w q Q H h K hK hh hd
    hpos (by simpa) hHpos hHle hHt hwpos hwone hupdate herr (fun k => by
      rw [Finset.sum_singleton,hg1,one_mul]
      exact hint _ (by simp [hq0,hQ0]) ((natDegree_sub_le _ _).trans (max_le (hqd k) hQd)))
    hB φ p hφ hsub hWpos ⟨g,Finset.mem_union_right _ (by simp),by simp [hg1],hWg⟩
  obtain rfl : i = g := Finset.mem_singleton.mp ((Finset.mem_union.mp hi).resolve_left hiS)
  linarith [hg1]

variable [Fintype ι]

/-- Evaluation on a finite spectrum is uniformly bounded by the Euclidean
coefficient norm. -/
theorem finite_evaluation_bound (d : ℕ) (x : ι → ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : ℝ[X]), p.natDegree ≤ d →
      ∀ i, |p.eval (x i)| ≤ A * euclideanCoefficientNorm d p := by
  let A := fun i => ∑ j ∈ Finset.range (d+1), |x i|^j
  have hA i : 0 ≤ A i := Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) j)
  refine ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => hA i),?_⟩
  intro p hp i
  have htot : 0 ≤ ∑ j ∈ Finset.range (d+1), p.coeff j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : 0 ≤ euclideanCoefficientNorm d p := Real.sqrt_nonneg _
  have hc j (hj : j ∈ Finset.range (d+1)) : |p.coeff j| ≤ euclideanCoefficientNorm d p := by
    have hsmall := Finset.single_le_sum (f:=fun n => p.coeff n ^ 2) (fun _ _ => sq_nonneg _) hj
    have hs := Real.sq_sqrt htot
    change |p.coeff j| ≤ Real.sqrt _ 
    nlinarith [sq_abs (p.coeff j),abs_nonneg (p.coeff j),Real.sqrt_nonneg (∑ k ∈ Finset.range (d+1), p.coeff k^2)]
  rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  calc
    _ ≤ ∑ j ∈ Finset.range (d+1), |p.coeff j * x i ^j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (d+1), |x i|^j * euclideanCoefficientNorm d p := by
      apply Finset.sum_le_sum; intro j hj
      rw [abs_mul,abs_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left (hc j hj) (pow_nonneg (abs_nonneg _) _)
    _ = A i * euclideanCoefficientNorm d p := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)) hn

/-- A node charged by a subsequential limit has positive weight at each
finite restart. -/
theorem positive_at_every_step {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (r : SignedRun s x y p) {seq : ℕ → ℕ} (hs : Tendsto seq atTop atTop)
    {W : ι → ℝ} (hW : Tendsto (weights y ∘ seq) atTop (𝓝 W)) (i : ι) (hi : 0 < W i)
    (k : ℕ) : 0 < weights y k i := by
  by_contra! hn
  have hz : weights y k i = 0 := le_antisymm hn (sq_nonneg _)
  have hz' (l : ℕ) : weights y (k+l) i = 0 := by
    induction l with
    | zero => simpa using hz
    | succ l ih => rw [show k+(l+1) = (k+l)+1 by omega,r.weight_step,ih]; simp
  have hzero : ∀ᶠ l in atTop, weights y (seq l) i = 0 := (hs.eventually_ge_atTop k).mono
    fun l hl => by simpa [Nat.add_sub_of_le hl] using hz' (seq l-k)
  exact hi.ne' (tendsto_nhds_unique (tendsto_pi_nhds.mp hW i)
    (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)))

/-- Lemma on full limiting support for an actual minimum-residual iteration.
A subsequence of a given parity charging `2*s` nodes excludes every
persistent node on the opposite limiting level. -/
theorem full_support_no_negative {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ}
    {p : ℕ → ℝ[X]} (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (r : SignedRun s x y p) {h : ℝ} {Q : ℝ[X]} (hh1 : h < 1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k * p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {b : ℕ} {W : ι → ℝ}
    (hW : Tendsto (fun k => weights y (2*φ k+b)) atTop (𝓝 W))
    (hmax : (activeValues x W).card = 2*s) :
    ∀ g, (∀ k, 0 < weights y k g) → Q.eval (x g) ≠ -h := by
  classical
  let H := fun k => energy x (weights y k) (p k)
  let q := fun k => p k * p (k+1)
  have hweights k i : 0 ≤ weights y k i := sq_nonneg _
  obtain ⟨h',C,Pe,Po,hh,hmono,hHt,hC,hPe,hPo,_,_,_,hbound,hQt⟩ :=
    polynomial_limits hx hx0 hweights r.unit r.minimum r.positive r.weight_step
  have he : h' = h := tendsto_nhds_unique hHt hH
  subst h'
  have heq : Pe*Po=Q := Polynomial.ext fun j => tendsto_nhds_unique (hQt j) (hQ j)
  rw [heq] at hbound
  have qd k : (q k).natDegree ≤ 2*s := natDegree_mul_le.trans
    ((Nat.add_le_add (r.minimum k).1.2 (r.minimum _).1.2).trans_eq (by omega))
  have Qd : Q.natDegree ≤ 2*s := heq ▸ (natDegree_mul_le.trans
    ((Nat.add_le_add hPe.2 hPo.2).trans_eq (by omega)))
  have Q0 : Q.eval 0 = 1 := by rw [← heq,eval_mul,hPe.1,hPo.1,one_mul]
  let S := Finset.univ.filter (fun i => 0 < W i)
  have hcard : S.card=2*s := by simpa [activeValues,S,Finset.card_image_of_injective _ hx] using hmax
  let seq := fun k => 2*φ k+b
  have hind : Tendsto seq atTop atTop := tendsto_atTop.mpr fun n =>
    (hφ.tendsto_atTop.eventually_ge_atTop n).mono fun k hk => (show n ≤ 2*φ k+b by omega)
  have ha := (support_of_limits hx0 hweights r.unit r.minimum r.positive r.weight_step Q0 Qd
    hH hQ W seq hind hW).1
  have hS (i : ι) (hi : i ∈ S) : Q.eval (x i) = h :=
    ha (x i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have hWpos i (hi : i ∈ S) : 0 < W i := (Finset.mem_filter.mp hi).2
  obtain ⟨A,hA,hAe⟩ := finite_evaluation_bound (2*s) x
  have hHl k : H k ≤ h := le_of_tendsto_of_tendsto tendsto_const_nhds hH
    ((eventually_ge_atTop k).mono fun l hl => hmono hl)
  intro g hgp hg
  have hgS : g ∉ S := fun hhg => by linarith [hS g hhg]
  have hWg : W g = 0 := le_antisymm (le_of_not_gt (fun h => hgS (Finset.mem_filter.mpr ⟨by simp,h⟩)))
    (ge_of_tendsto' (tendsto_pi_nhds.mp hW g) (fun k => hweights (2*φ k+b) g))
  apply full_support_log_exclusion S g hgS x W hx.injOn (fun i _ => hx0 i) (weights y) q Q
    H h (A*C) (mul_nonneg hA hC.le) hh hh1 hS hg Q0 (hcard.symm ▸ Qd)
    (fun k => by simp [q, (r.minimum _).1.1]) (fun k => hcard.symm ▸ qd k)
    r.positive hHl hH ?_ ?_ ?_ ?_ φ b hφ
    (fun i _ => tendsto_pi_nhds.mp hW i) hWpos hWg
  · intro k i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact positive_at_every_step r hind hW i (hWpos i hi) k
    · obtain rfl := Finset.mem_singleton.mp hi; exact hgp k
  · intro k i _
    rw [← r.unit k]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (y k j)) (Finset.mem_univ i)
  · intro k i _
    rw [show k+2 = (k+1)+1 by omega,r.weight_step,r.weight_step k]
    dsimp [q,H]
    rw [div_pow,Real.sq_sqrt (mul_nonneg (r.positive k).le (r.positive _).le),eval_mul]
    ring
  · intro k i _
    have hi := hAe (q k-Q) ((natDegree_sub_le _ _).trans (max_le (qd k) Qd)) i
    exact hi.trans ((mul_le_mul_of_nonneg_left (hbound k) hA).trans_eq (by dsimp [H]; ring))
end ForsytheKrylov.Hermitian
