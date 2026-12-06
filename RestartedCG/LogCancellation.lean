module

public import RestartedCG.LogCancellationStatement

@[expose] public section


/-! # Cancellation by interpolation

The normalised error is \(\sigma_i(q_k(\lambda_i)-Q(\lambda_i))/h\). The uniform coefficient
estimate bounds this error on the fixed finite set of nodes.
-/

namespace RestartedCG

open scoped BigOperators Topology
open Filter

private theorem log_one_add_error (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hhalf : 1 / 2 ≤ 1 + x := by
    linarith [(abs_le.mp hx).1]
  have hpos : 0 < 1 + x := by linarith
  have hup := Real.log_le_sub_one_of_pos hpos
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hsq := sq_nonneg x
  have hfrac : (1 + x)⁻¹ - 1 ≤ -x + 2 * x ^ 2 := by
    have hr : (1 + x)⁻¹ * (1 + x) = 1 := inv_mul_cancel₀ hpos.ne'
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h hpos
    nlinarith [mul_nonneg (show 0 ≤ x + 1 / 2 by linarith) hsq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The quadratic bound for the log increment after linear cancellation. -/
theorem logIncrement_nonneg_of_momentCancellation {ι : Type*} (S : Finset ι)
    (a x : ι → ℝ) (δ K h B c : ℝ)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hh : 0 < h) (hB : 0 < B) (hc : 0 < c)
    (hgap : c ≤ h - δ / 2)
    (hsmall : K * δ ≤ 1 / 2)
    (hx : ∀ i ∈ S, |x i| ≤ K * δ)
    (hsum : (∑ i ∈ S, a i) = 2 * B)
    (hcancel : (∑ i ∈ S, a i * x i) = 0)
    (hquad : (∑ i ∈ S, |a i|) * (2 * K ^ 2 * δ) ≤ B / h) :
    0 ≤ ∑ i ∈ S, a i * (Real.log (h / c) + Real.log (1 + x i)) := by
  have hlog : δ / (2 * h) ≤ Real.log (h / c) := by
    have hb := Real.log_le_sub_one_of_pos (div_pos hc hh)
    rw [Real.log_div hc.ne' hh.ne'] at hb
    rw [Real.log_div hh.ne' hc.ne']
    have hratio : c / h ≤ 1 - δ / (2 * h) := by
      calc
        c / h ≤ (h - δ / 2) / h := div_le_div_of_nonneg_right hgap hh.le
        _ = 1 - δ / (2 * h) := by field_simp [hh.ne']
    linarith
  have hterm : ∀ i ∈ S,
      -(2 * (K * δ) ^ 2 * |a i|) ≤ a i * (Real.log (1 + x i) - x i) := by
    intro i hi
    have hbd := log_one_add_error (x i) ((hx i hi).trans hsmall)
    have hs : (x i) ^ 2 ≤ (K * δ) ^ 2 := by
      have hhx := abs_nonneg (x i)
      nlinarith [(hx i hi), sq_abs (x i),
        mul_nonneg (sub_nonneg.mpr (hx i hi))
          (add_nonneg (mul_nonneg hK hδ) hhx)]
    have hab : |a i * (Real.log (1 + x i) - x i)| ≤ 2 * (K * δ) ^ 2 * |a i| := by
      rw [abs_mul, mul_comm (2 * (K * δ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hbd.trans (by linarith)) (abs_nonneg _)
    linarith [(abs_le.mp hab).1]
  have hsumerr := Finset.sum_le_sum hterm
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsumerr
  have hquad' := mul_le_mul_of_nonneg_right hquad hδ
  have hlinear := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * B by positivity)
  have hdiveq : 2 * B * (δ / (2 * h)) = B / h * δ := by ring
  rw [hdiveq] at hlinear
  have hrew :
      (∑ i ∈ S, a i * (Real.log (h / c) + Real.log (1 + x i))) =
        2 * B * Real.log (h / c) +
          (∑ i ∈ S, a i * (Real.log (1 + x i) - x i)) := by
    calc
      _ = ∑ i ∈ S, (a i * Real.log (h / c) + a i * x i +
          a i * (Real.log (1 + x i) - x i)) := Finset.sum_congr rfl (by
        intro i _; ring)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                      ← Finset.sum_mul, hsum, hcancel, add_zero]
  rw [hrew]
  nlinarith only [hsumerr, hquad', hlinear]

/-- The two-step logarithmic increment. Taking the square of the signed
multiplier accounts for the factor two in this identity. -/
theorem logWeightSum_increment {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (w : ℕ → ι → ℝ) (x : ι → ℝ) (k : ℕ) (h c : ℝ)
    (hh : 0 < h) (hc : 0 < c)
    (hw : ∀ i ∈ S, 0 < w k i) (hx : ∀ i ∈ S, 0 < 1 + x i)
    (hupdate : ∀ i ∈ S, w (k + 2) i = w k i * ((h / c) * (1 + x i)) ^ 2) :
    logWeightSum S a w (k + 2) - logWeightSum S a w k =
      2 * ∑ i ∈ S, a i * (Real.log (h / c) + Real.log (1 + x i)) := by
  unfold logWeightSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc' := div_pos hh hc
  have hm : 0 < (h / c) * (1 + x i) := mul_pos hc' (hx i hi)
  rw [hupdate i hi, Real.log_mul (hw i hi).ne' (pow_ne_zero 2 hm.ne'),
    Real.log_pow, Real.log_mul hc'.ne' (hx i hi).ne']
  push_cast
  ring

/-- An eventual monotonicity threshold follows from the uniform polynomial error bound. The finite
set indexes the persistent nodes in \(E_+ \cup E_-\). The moment identity cancels the signed
first-order errors. -/
theorem logWeightSum_eventually_nondec_of_momentCancellation {ι : Type*}
    (S : Finset ι) (a : ι → ℝ) (w x : ℕ → ι → ℝ) (δ c : ℕ → ℝ)
    (K h B : ℝ) (hK : 0 ≤ K) (hh : 0 < h) (hB : 0 < B)
    (hδ : ∀ k, 0 ≤ δ k) (hlim : Tendsto δ atTop (𝓝 0))
    (hc : ∀ k, 0 < c k) (hgap : ∀ k, c k ≤ h - δ k / 2)
    (hw : ∀ k i, i ∈ S → 0 < w k i)
    (hupdate : ∀ k i, i ∈ S →
      w (k + 2) i = w k i * ((h / c k) * (1 + x k i)) ^ 2)
    (hx : ∀ k i, i ∈ S → |x k i| ≤ K * δ k)
    (hsum : (∑ i ∈ S, a i) = 2 * B)
    (hcancel : ∀ k, (∑ i ∈ S, a i * x k i) = 0) :
    ∃ k₀, ∀ k ≥ k₀, logWeightSum S a w k ≤ logWeightSum S a w (k + 2) := by
  let C : ℝ := (∑ i ∈ S, |a i|) * (2 * K ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε₁ : ℝ := 1 / (2 * (K + 1))
  let ε₂ : ℝ := B / h / (C + 1)
  have he₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have he₂ : 0 < ε₂ := by dsimp [ε₂]; positivity
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hlim) (min ε₁ ε₂) (lt_min he₁ he₂)
  refine ⟨k₀, ?_⟩
  intro k hk
  have hs := hk₀ k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ k)] at hs
  have hs₁ := (le_of_lt hs).trans (min_le_left ε₁ ε₂)
  have hs₂ := (le_of_lt hs).trans (min_le_right ε₁ ε₂)
  have hsmall : K * δ k ≤ 1 / 2 := by
    change δ k ≤ 1 / (2 * (K + 1)) at hs₁
    have hp := (le_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).mp hs₁
    linarith only [hp, hδ k]
  have hquad : (∑ i ∈ S, |a i|) * (2 * K ^ 2 * δ k) ≤ B / h := by
    rw [← mul_assoc]
    change C * δ k ≤ B / h
    change δ k ≤ B / h / (C + 1) at hs₂
    have hp := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp hs₂
    linarith only [hp, hδ k]
  have hxpos : ∀ i ∈ S, 0 < 1 + x k i := by
    intro i hi
    linarith [(abs_le.mp ((hx k i hi).trans hsmall)).1]
  have hi := logWeightSum_increment S a w (x k) k h (c k)
    hh (hc k) (hw k) hxpos (hupdate k)
  have hj := logIncrement_nonneg_of_momentCancellation S a (x k)
    (δ k) K h B (c k) (hδ k) hK hh hB (hc k) (hgap k)
    hsmall (hx k) hsum (hcancel k) hquad
  linarith only [hi, hj]


/-- A zero limiting weight with positive coefficient cannot occur in an
eventually nondecreasing log sum if every coefficient off the support of the
limiting measure is nonnegative. Here \(\phi\) selects a subsequence of parity
\(p=0\) or \(p=1\); the proof works for any fixed offset. -/
theorem logWeightSum_exists_negative_off_support {ι : Type*} [DecidableEq ι]
    (S J : Finset ι) (a W : ι → ℝ) (w : ℕ → ι → ℝ)
    (φ : ℕ → ℕ) (p : ℕ) (hφ : StrictMono φ)
    (hwpos : ∀ k i, i ∈ S → 0 < w k i)
    (hwone : ∀ k i, i ∈ S → w k i ≤ 1)
    (hJpos : ∀ i ∈ J, 0 < W i)
    (hlim : ∀ i ∈ S, Tendsto (fun m ↦ w (2 * φ m + p) i) atTop (𝓝 (W i)))
    (hvan : ∃ i ∈ S, 0 < a i ∧ W i = 0)
    (hmon : ∃ k₀, ∀ k ≥ k₀, logWeightSum S a w k ≤ logWeightSum S a w (k + 2)) :
    ∃ i ∈ S, i ∉ J ∧ a i < 0 := by
  obtain ⟨r, hrS, hrpos, hrzero⟩ := hvan
  classical
  by_contra! hnonneg
  let C : ι → ℝ := fun i ↦ if i ∈ J ∧ a i < 0 then a i * Real.log (W i / 2) else 0
  have hterms : ∀ i ∈ S, ∀ᶠ m in atTop,
      a i * Real.log (w (2 * φ m + p) i) ≤ C i := by
    intro i hi
    by_cases ht : i ∈ J ∧ a i < 0
    · have hlower : ∀ᶠ m in atTop, W i / 2 < w (2 * φ m + p) i :=
        (tendsto_order.1 (hlim i hi)).1 _ (by linarith [hJpos i ht.1])
      filter_upwards [hlower] with m hm
      dsimp [C]
      rw [if_pos ht]
      exact mul_le_mul_of_nonpos_left (Real.log_le_log (by linarith [hJpos i ht.1]) hm.le)
        ht.2.le
    · have ha : 0 ≤ a i := by
        by_cases hmem : i ∈ J
        · exact le_of_not_gt (fun hneg ↦ ht ⟨hmem, hneg⟩)
        · exact hnonneg i hi hmem
      filter_upwards [] with m
      dsimp [C]
      rw [if_neg ht]
      exact mul_nonpos_of_nonneg_of_nonpos ha
        (Real.log_nonpos (hwpos _ i hi).le (hwone _ i hi))
  have hsum : ∀ᶠ m in atTop,
      (∑ i ∈ S.erase r, a i * Real.log (w (2 * φ m + p) i)) ≤ ∑ i ∈ S.erase r, C i := by
    have he := (eventually_all_finset (S.erase r)).mpr (fun i hi ↦
      hterms i (Finset.mem_of_mem_erase hi))
    filter_upwards [he] with m hm
    exact Finset.sum_le_sum hm
  obtain ⟨k₀, hk₀⟩ := hmon
  let L₀ := logWeightSum S a w (2 * k₀ + p)
  have hlower : ∀ n ≥ k₀, L₀ ≤ logWeightSum S a w (2 * n + p) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hstep := hk₀ (2 * n + p) (by omega)
      rw [show 2 * n + p + 2 = 2 * (n + 1) + p by omega] at hstep
      exact ih.trans hstep
  let τ := (L₀ - 1 - ∑ i ∈ S.erase r, C i) / a r
  have hrsmall : ∀ᶠ m in atTop, w (2 * φ m + p) r < Real.exp τ := by
    have h := hlim r hrS
    rw [hrzero] at h
    exact (tendsto_order.1 h).2 _ (Real.exp_pos _)
  have hnlarge : ∀ᶠ m in atTop, k₀ ≤ φ m :=
    eventually_atTop.2 ⟨k₀, fun m hm ↦ hm.trans (hφ.id_le m)⟩
  have hfalse : ∀ᶠ _m : ℕ in atTop, False := by
    filter_upwards [hsum, hrsmall, hnlarge] with m hms hmr hml
    have hrlog := Real.log_lt_log (hwpos _ r hrS) hmr
    rw [Real.log_exp] at hrlog
    have hrt := mul_lt_mul_of_pos_left hrlog hrpos
    have htau : a r * τ = L₀ - 1 - ∑ i ∈ S.erase r, C i := by
      dsimp [τ]
      field_simp
    rw [htau] at hrt
    have hsplit := Finset.sum_erase_add S
      (fun i ↦ a i * Real.log (w (2 * φ m + p) i)) hrS
    have hmlow := hlower (φ m) hml
    unfold logWeightSum at hmlow
    linarith only [hms, hrt, hmlow, hsplit]
  exact hfalse.exists.choose_spec


open Polynomial in
/-- Cancellation on the persistent nodes \(U,V\), where \(Q=+h,-h\), respectively. The estimates
use the positive limit \(h\), the degree of \(q_k-Q\) and its uniform bound on these nodes. -/
theorem cancellationByInterpolation {ι : Type*} [DecidableEq ι]
    (U V J : Finset ι) (nodes a W : ι → ℝ) (w : ℕ → ι → ℝ)
    (q : ℕ → ℝ[X]) (Q : ℝ[X]) (H : ℕ → ℝ) (h K : ℝ) (s : ℕ)
    (hs : 0 < s) (hK : 0 ≤ K) (hh : 0 < h) (hdisj : Disjoint U V)
    (hQpos : ∀ i ∈ U, Q.eval (nodes i) = h)
    (hQneg : ∀ i ∈ V, Q.eval (nodes i) = -h)
    (hHpos : ∀ k, 0 < H k) (hHle : ∀ k, H k ≤ h)
    (hHlim : Tendsto H atTop (𝓝 h))
    (hwpos : ∀ k i, i ∈ U ∪ V → 0 < w k i)
    (hwone : ∀ k i, i ∈ U ∪ V → w k i ≤ 1)
    (hupdate : ∀ k i, i ∈ U ∪ V →
      w (k + 2) i = w k i * ((q k).eval (nodes i) / √(H k * H (k + 1))) ^ 2)
    (hdeg : ∀ k, (q k - Q).natDegree < 2 * s)
    (herr : ∀ k i, i ∈ U ∪ V →
      |(q k - Q).eval (nodes i)| ≤ K * (h - H k))
    (hmoment : ∀ p : ℝ[X], p.natDegree < 2 * s →
      (∑ i ∈ U, a i * p.eval (nodes i)) = ∑ i ∈ V, a i * p.eval (nodes i))
    (hB : 0 < ∑ i ∈ V, a i)
    (φ : ℕ → ℕ) (p : ℕ) (hφ : StrictMono φ)
    (hsub : ∀ i ∈ U ∪ V,
      Tendsto (fun m ↦ w (2 * φ m + p) i) atTop (𝓝 (W i)))
    (hJpos : ∀ i ∈ J, 0 < W i) (hVvan : ∀ i ∈ V, W i = 0) :
    (∃ k₀, ∀ k ≥ k₀,
      logWeightSum (U ∪ V) a w k ≤ logWeightSum (U ∪ V) a w (k + 2)) ∧
    (∃ i ∈ U ∪ V, i ∉ J ∧ a i < 0) := by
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
  have hconst := hmoment 1 (by simpa using (show 0 < 2 * s by omega))
  simp only [Polynomial.eval_one, mul_one] at hconst
  have hsum : (∑ i ∈ U ∪ V, a i) = 2 * ∑ i ∈ V, a i := by
    rw [Finset.sum_union hdisj, hconst]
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
      Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div, hmoment _ (hdeg k)]
    ring
  have hm := logWeightSum_eventually_nondec_of_momentCancellation (U ∪ V)
    a w x δ c (K / h) h (∑ i ∈ V, a i) (div_nonneg hK hh.le) hh hB
    hδ hδlim hc hgap hwpos hnew hx hsum hcancel
  have hsome : ∃ i ∈ V, 0 < a i := by
    by_contra! hn
    exact hB.not_ge (Finset.sum_nonpos (fun i hi ↦ hn i hi))
  obtain ⟨i, hi, hia⟩ := hsome
  exact ⟨hm, logWeightSum_exists_negative_off_support (U ∪ V) J a W w φ p
    hφ hwpos hwone hJpos hsub ⟨i, Finset.mem_union_right U hi, hia, hVvan i hi⟩ hm⟩

open Polynomial in
/-- Lagrange interpolation gives the signed moment coefficients. If a positive combination of the
external nodes annihilates \(D_J R\) for every permitted quotient \(R\), the resulting signed
moment functional is zero. Here \(D_J\) is `Lagrange.nodal J nodes`. -/
theorem interpolationCancellation_witness {ι : Type*} [DecidableEq ι]
    (U V J : Finset ι) (nodes b : ι → ℝ) (n : ℕ)
    (hinj : Set.InjOn nodes J) (hJ : J ⊆ U) (hdisj : Disjoint U V)
    (hcard : J.card ≤ n)
    (hb : ∀ g ∈ V, 0 ≤ b g) (hb₁ : (∑ g ∈ V, b g) = 1)
    (hvan : ∀ R : ℝ[X], R.degree < (n - J.card : ℕ) →
      (∑ g ∈ V, b g * (Lagrange.nodal J nodes).eval (nodes g) *
        R.eval (nodes g)) = 0) :
    ∃ a : ι → ℝ,
      (∀ i ∈ U ∪ V, i ∉ J → 0 ≤ a i) ∧
      (∑ g ∈ V, a g) = 1 ∧
      ∀ p : ℝ[X], p.natDegree < n →
        (∑ i ∈ U, a i * p.eval (nodes i)) = ∑ i ∈ V, a i * p.eval (nodes i) := by
  let a : ι → ℝ := fun i ↦ if i ∈ J then
    (∑ g ∈ V, b g * (Lagrange.basis J nodes i).eval (nodes g))
    else if i ∈ V then b i else 0
  have hV (i : ι) (hi : i ∈ V) : a i = b i := by
    have hn : i ∉ J := fun hj ↦ Finset.disjoint_left.mp hdisj (hJ hj) hi
    simp [a, hn, hi]
  have hU (i : ι) (hi : i ∈ U) (hni : i ∉ J) : a i = 0 := by
    have hv : i ∉ V := fun hv ↦ Finset.disjoint_left.mp hdisj hi hv
    simp [a, hni, hv]
  refine ⟨a, ?_, (Finset.sum_congr rfl hV).trans hb₁, ?_⟩
  · intro i hi hni
    rcases Finset.mem_union.mp hi with hiU | hiV
    · rw [hU i hiU hni]
    · exact (hV i hiV).symm ▸ hb i hiV
  intro p hp
  let D := Lagrange.nodal J nodes
  let R := p /ₘ D
  let T := p %ₘ D
  have hD : D.Monic := Lagrange.nodal_monic
  have hDdeg : D.natDegree = J.card := Lagrange.natDegree_nodal
  have hTdeg : T.degree < (J.card : WithBot ℕ) := by
    rw [← Lagrange.degree_nodal (s := J) (v := nodes)]
    exact Polynomial.degree_modByMonic_lt p hD
  have hRdeg : R.degree < (n - J.card : ℕ) := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hpd : ¬ p.degree < D.degree := by
        intro hlt
        exact hR0 ((Polynomial.divByMonic_eq_zero_iff hD).2 hlt)
      have hnd : J.card ≤ p.natDegree := by
        apply Polynomial.le_natDegree_of_coe_le_degree
        simpa [D, Lagrange.degree_nodal] using (le_of_not_gt hpd : D.degree ≤ p.degree)
      have hndR : R.natDegree = p.natDegree - J.card := by
        simp [R, Polynomial.natDegree_divByMonic _ hD, hDdeg]
      rw [Polynomial.degree_eq_natDegree hR0, hndR]
      exact_mod_cast (show p.natDegree - J.card < n - J.card by omega)
  have hpT (i : ι) :
      p.eval (nodes i) = T.eval (nodes i) + D.eval (nodes i) * R.eval (nodes i) := by
    rw [← Polynomial.eval_mul, ← Polynomial.eval_add]
    congr 1
    exact (Polynomial.modByMonic_add_div p D).symm
  have hJp (i : ι) (hi : i ∈ J) : p.eval (nodes i) = T.eval (nodes i) := by
    rw [hpT, Lagrange.eval_nodal_at_node (v := nodes) hi, zero_mul, add_zero]
  have hTform (g : ι) :
      T.eval (nodes g) =
        ∑ i ∈ J, p.eval (nodes i) * (Lagrange.basis J nodes i).eval (nodes g) := by
    have hI := Lagrange.eq_interpolate_of_eval_eq _ hinj hTdeg (fun i hi ↦ (hJp i hi).symm)
    rw [hI, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hVsum :
      (∑ g ∈ V, b g * p.eval (nodes g)) = ∑ g ∈ V, b g * T.eval (nodes g) := by
    have h := Finset.sum_congr rfl (fun g (_ : g ∈ V) ↦
      show b g * p.eval (nodes g) =
        b g * T.eval (nodes g) + b g * D.eval (nodes g) * R.eval (nodes g) by
        rw [hpT]; ring)
    rw [h, Finset.sum_add_distrib, hvan R hRdeg, add_zero]
  calc
    (∑ i ∈ U, a i * p.eval (nodes i)) = ∑ i ∈ J, a i * p.eval (nodes i) :=
      (Finset.sum_subset hJ (fun i hi hin ↦ by rw [hU i hi hin, zero_mul])).symm
    _ = ∑ i ∈ J, ∑ g ∈ V,
        b g * (p.eval (nodes i) * (Lagrange.basis J nodes i).eval (nodes g)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [a, if_pos hi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    _ = ∑ g ∈ V, b g * T.eval (nodes g) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g hg
      rw [hTform, Finset.mul_sum]
    _ = ∑ g ∈ V, a g * p.eval (nodes g) := by
      rw [← hVsum]
      exact Finset.sum_congr rfl (fun g hg ↦ by rw [hV g hg])



open Polynomial in
/-- The location of the persistent nodes with negative multiplier follows from cancellation at a
fixed subsequential support. The convex hull is taken in the real space of moment coordinates. -/
theorem locationOfPersistentNegativeNodes {ι : Type*} [DecidableEq ι]
    (U V J : Finset ι) (nodes : ι → ℝ) (n : ℕ)
    (hinj : Set.InjOn nodes J) (hJ : J ⊆ U) (hdisj : Disjoint U V)
    (hcard : J.card ≤ n)
    (hforces : ∀ a : ι → ℝ,
      (∀ p : ℝ[X], p.natDegree < n →
        (∑ i ∈ U, a i * p.eval (nodes i)) = ∑ i ∈ V, a i * p.eval (nodes i)) →
      0 < (∑ i ∈ V, a i) → ∃ i ∈ U ∪ V, i ∉ J ∧ a i < 0) :
    (J.card = n → V = ∅) ∧
      (J.card < n → V.Nonempty →
        (0 : Fin (n - J.card) → ℝ) ∉ convexHull ℝ
          ((fun i (j : Fin (n - J.card)) ↦
            (Lagrange.nodal J nodes).eval (nodes i) * nodes i ^ (j : ℕ)) '' (V : Set ι))) := by
  classical
  let D := Lagrange.nodal J nodes
  have hno (b : ι → ℝ) (hb : ∀ i ∈ V, 0 ≤ b i) (hb₁ : (∑ i ∈ V, b i) = 1)
      (hvan : ∀ R : ℝ[X], R.degree < (n - J.card : ℕ) →
        (∑ g ∈ V, b g * D.eval (nodes g) * R.eval (nodes g)) = 0) : False := by
    obtain ⟨a, hanonneg, haone, hamoment⟩ :=
      interpolationCancellation_witness U V J nodes b n hinj hJ hdisj hcard hb hb₁ hvan
    obtain ⟨i, hi, hinj, hneg⟩ := hforces a hamoment (by rw [haone]; exact zero_lt_one)
    exact (not_lt_of_ge (hanonneg i hi hinj)) hneg
  constructor
  · intro hm
    by_contra hv
    obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hv
    let b : ι → ℝ := fun i ↦ if i = g then 1 else 0
    apply hno b (fun i _ ↦ by dsimp [b]; split_ifs <;> norm_num)
    · classical
      simp [b, hg]
    · intro R hR
      have hR0 : R = 0 := by
        by_contra hne
        rw [Polynomial.degree_eq_natDegree hne, hm, Nat.sub_self] at hR
        exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp hR)
      simp [hR0]
  · intro _ _ hmem
    let moments : ι → Fin (n - J.card) → ℝ := fun i j ↦
      D.eval (nodes i) * nodes i ^ (j : ℕ)
    change (0 : Fin (n - J.card) → ℝ) ∈ convexHull ℝ
      (moments '' (V : Set ι)) at hmem
    obtain ⟨I, hI, w, z, hw, hwone, hz, hsum⟩ :=
      mem_convexHull_iff_exists_fintype.mp hmem
    let _ : Fintype I := hI
    have hchoose (i : I) : ∃ g ∈ V, moments g = z i := hz i
    choose g hg using hchoose
    let b (j : ι) : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), w i
    have hmaps : ∀ i ∈ (Finset.univ : Finset I), g i ∈ V := fun i _ ↦ (hg i).1
    have hb (j : ι) (_ : j ∈ V) : 0 ≤ b j :=
      Finset.sum_nonneg (fun i _ ↦ hw i)
    have hb₁ : (∑ j ∈ V, b j) = 1 := by
      dsimp [b]
      rw [Finset.sum_fiberwise_of_maps_to hmaps, hwone]
    apply hno b hb hb₁
    have hmonomial (k : Fin (n - J.card)) :
        (∑ j ∈ V, b j * D.eval (nodes j) * nodes j ^ (k : ℕ)) = 0 := by
      calc
        _ = ∑ j ∈ V, ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            w i * moments (g i) k := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [b, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
          unfold moments
          ring
        _ = ∑ i : I, w i * z i k := by
          rw [Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(hg i).2]
        _ = 0 := by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            using congrFun hsum k
    intro R hR
    by_cases hR0 : R = 0
    · simp [hR0]
    have hr : R.natDegree < n - J.card := by
      rw [Polynomial.degree_eq_natDegree hR0] at hR
      exact WithBot.coe_lt_coe.mp hR
    calc
      _ = ∑ j ∈ V, ∑ k ∈ Finset.range (n - J.card),
          R.coeff k * (b j * D.eval (nodes j) * nodes j ^ k) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Polynomial.eval_eq_sum_range' hr, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro k hk
        rw [← Finset.mul_sum, hmonomial ⟨k, Finset.mem_range.mp hk⟩, mul_zero]


/-- The spectral data imply the moment obstruction used by the convex-hull
argument. -/
theorem spectralLocationOfPersistentNegativeNodes :
    SpectralLocationOfPersistentNegativeNodes := by
  intro ι _ U V J nodes W w q Q H h K s hs hK hh hdisj hQpos hQneg
    hHpos hHle hHlim hwpos hwone hupdate hdeg herr φ p hφ hsub hJpos hVvan
    hinj hJ hcard
  apply locationOfPersistentNegativeNodes U V J nodes (2 * s) hinj hJ hdisj hcard
  intro a hmoment hB
  exact (cancellationByInterpolation U V J nodes a W w q Q H h K s hs hK hh
    hdisj hQpos hQneg hHpos hHle hHlim hwpos hwone hupdate hdeg herr hmoment hB
    φ p hφ hsub hJpos hVvan).2

end RestartedCG
