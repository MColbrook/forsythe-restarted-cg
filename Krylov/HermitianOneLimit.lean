module

public import Krylov.HermitianLimits
public import Krylov.HermitianOne
public import Krylov.HermitianMinimal

/-! # Identification of the two limiting spectral nodes at one restart

The product of the two limiting affine factors is bounded by the limiting energy at
every spectral node whose weight stays positive. Its level polynomial has two roots.
-/
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Topology BigOperators

namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι]

private theorem limit_multiplier_le_one {v a : ℕ → ℝ} {c : ℝ} (hv : ∀ n, 0 < v n)
    (hb : ∀ n, v n ≤ 1) (hstep : ∀ n, v (n+1) = a n * v n)
    (hlim : Tendsto a atTop (𝓝 c)) : c ≤ 1 := by
  by_contra! hc
  obtain ⟨d,hd,hdc⟩ := exists_between hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim (Ioi_mem_nhds hdc))
  have hg (n : ℕ) : d^n * v N ≤ v (N+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show N+(n+1) = (N+n)+1 by omega, hstep, pow_succ']
      calc
        d * d^n * v N = d * (d^n * v N) := mul_assoc _ _ _
        _ ≤ d * v (N+n) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ a (N+n) * v (N+n) := mul_le_mul_of_nonneg_right
          (show d < a (N+n) from hN (N+n) (by omega)).le (hv _).le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/v N) hd
  have hstrict : 1 < d^n * v N := (div_lt_iff₀ (hv N)).mp hn
  exact (not_lt_of_ge (hb (N+n))) (hstrict.trans_le (hg n))

/-- The product of the two limiting restart polynomials at any node that remains active. -/
theorem persistent_product_bound {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ}
    {p : ℕ → ℝ[X]} {Q : ℝ[X]} {h : ℝ}
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hm : ∀ k, minimizes s x (w k) (p k))
    (hp : ∀ k, 0 < energy x (w k) (p k))
    (hstep : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2/energy x (w k) (p k))
    (hh : 0 < h) (hH : Tendsto (fun k => energy x (w k) (p k)) atTop (𝓝 h))
    (hdeg : Q.natDegree ≤ 2*s)
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (i : ι) (hi : ∀ n, 0 < w n i) : |Q.eval (x i)| ≤ h := by
  let H := fun k => energy x (w k) (p k)
  let q := fun k => p k * p (k+1)
  have heval : Tendsto (fun k => (q k).eval (x i)) atTop (𝓝 (Q.eval (x i))) := by
    have hd k : (q k).natDegree ≤ 2*s := natDegree_mul_le.trans
      ((Nat.add_le_add (hm _).1.2 (hm _).1.2).trans_eq (by omega))
    simp_rw [(q _).eval_eq_sum_range' (Nat.lt_succ_of_le (hd _)) (x i),
      Q.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (x i)]
    exact tendsto_finsetSum _ (fun j _ => (hQ j).mul_const _)
  have hk : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  have hkp : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  let a := fun n => ((q (2*n)).eval (x i))^2 / (H (2*n) * H (2*n+1))
  have ha : Tendsto a atTop (𝓝 ((Q.eval (x i))^2/(h*h))) :=
    ((heval.comp hk).pow 2).div ((hH.comp hk).mul (hH.comp hkp)) (mul_ne_zero hh.ne' hh.ne')
  have hbound (n : ℕ) : w (2*n) i ≤ 1 := by
    rw [← hw1 (2*n)]
    exact Finset.single_le_sum (fun j _ => hw (2*n) j) (Finset.mem_univ i)
  have hma := limit_multiplier_le_one (v:=fun n => w (2*n) i) (a:=a) (fun n => hi _)
    hbound (fun n => ?_) ha
  · have hsq := (div_le_iff₀ (mul_pos hh hh)).mp hma
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Q.eval (x i) - h), sq_nonneg (Q.eval (x i) + h)]
  · rw [show 2*(n+1) = (2*n+1)+1 by omega, hstep, hstep (2*n)]
    dsimp [a,q,H]
    rw [eval_mul]
    ring

/-- Geometric consequence of the two limiting nodes and the persistent-node bound.
    In a mixed-sign eventual support the limiting pair straddles its gap around zero. -/
theorem nearest_signed_pair {x z c h : ℝ} {Q : ℝ → ℝ} {S : Set ℝ}
    (hxz : x < z) (hx : x ≠ 0) (hz : z ≠ 0) (hh : h < 1) (hzero : Q 0 = 1)
    (hQ : ∀ t, Q t - h = c*(t-x)*(t-z))
    (hS : ∀ t ∈ S, |Q t| ≤ h)
    (hmix : (∃ t ∈ S, t < 0) ∧ (∃ u ∈ S, 0 < u)) :
    x < 0 ∧ 0 < z ∧ (∀ t ∈ S, t < 0 → t ≤ x) ∧ (∀ t ∈ S, 0 < t → z ≤ t) := by
  have hc0 := hQ 0
  rw [hzero] at hc0
  have hp : 0 < c * x * z := by nlinarith
  have hub (t : ℝ) (ht : t ∈ S) : c*(t-x)*(t-z) ≤ 0 :=
    (hQ t).symm ▸ sub_nonpos.mpr (le_trans (le_abs_self _) (hS t ht))
  have hsame (hc : 0 < c) (t : ℝ) (ht : t ∈ S) : x ≤ t ∧ t ≤ z := by
    constructor
    · by_contra! h
      exact (not_lt_of_ge (hub t ht)) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc (sub_neg.mpr h))
        (sub_neg.mpr (h.trans hxz)))
    · by_contra! h
      exact (not_lt_of_ge (hub t ht)) (mul_pos (mul_pos hc (sub_pos.mpr (hxz.trans h))) (sub_pos.mpr h))
  obtain ⟨⟨t,ht,htn⟩,⟨u,hu,hup⟩⟩ := hmix
  have hcn : c < 0 := by
    by_contra! hc
    have hcp : 0 < c := lt_of_le_of_ne hc (by intro h; rw [← h] at hp; linarith)
    have hxn := (hsame hcp t ht).1.trans_lt htn
    have hzp := hup.trans_le (hsame hcp u hu).2
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc hxn.le) hzp.le)) hp
  have hxn : x < 0 := by
    by_contra! hx'
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hcn.le hx') (hx'.trans hxz.le))) hp
  have hzp : 0 < z := by
    by_contra! hz'
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos hcn.le hxn.le) hz')) hp
  have hgap (a : ℝ) (ha : a ∈ S) (hax : x < a) (haz : a < z) : False :=
    (not_lt_of_ge (hub a ha)) (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hcn (sub_pos.mpr hax))
      (sub_neg.mpr haz))
  exact ⟨hxn,hzp,fun a ha han => le_of_not_gt fun h => hgap a ha h (han.trans hzp),
    fun a ha hap => le_of_not_gt fun h => hgap a ha (hxn.trans hap) h⟩

/-- The eventual spectral support: a zero weight remains zero in exact arithmetic. -/
def permanent (x : ι → ℝ) (w : ℕ → ι → ℝ) : Set ℝ :=
  {t | ∃ i, x i = t ∧ ∀ k, 0 < w k i}

private theorem positive_limit_permanent {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hw : ∀ k i, 0 ≤ w k i)
    (hstep : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2/energy x (w k) (p k))
    {W : ι → ℝ} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (hW : Tendsto (w ∘ f) atTop (𝓝 W))
    {t : ℝ} (ht : t ∈ activeValues x W) : t ∈ permanent x w := by
  classical
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨i,rfl,fun n => ?_⟩
  have hlim : 0 < W i := (Finset.mem_filter.mp hi).2
  by_contra! hnonpos
  have hz0 := le_antisymm hnonpos (hw n i)
  have hz (k : ℕ) : w (n+k) i = 0 := by
    induction k with
    | zero => simpa using hz0
    | succ k ih => rw [show n+(k+1) = (n+k)+1 by omega,hstep,ih]; simp
  have hev : ∀ᶠ k in atTop, w (f k) i = 0 := (hf.eventually_ge_atTop n).mono fun k hk =>
    (show w (f k) i = 0 by simpa [Nat.add_sub_of_le hk] using hz (f k-n))
  have hfix : W i = 0 := tendsto_nhds_unique (tendsto_pi_nhds.mp hW i)
    (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  linarith

theorem one_subcritical_pair {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hm : ∀ k, minimizes 1 x (w k) (p k))
    (hpos : ∀ k, 0 < energy x (w k) (p k))
    (hstep : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2/energy x (w k) (p k))
    {h : ℝ} (hH : Tendsto (fun k => energy x (w k) (p k)) atTop (𝓝 h)) (hlt : h < 1) :
    ∃ a b : ℝ, a < b ∧ a ∈ permanent x w ∧ b ∈ permanent x w ∧
      (∀ (W : ι → ℝ) (f : ℕ → ℕ), Tendsto f atTop atTop → Tendsto (w ∘ f) atTop (𝓝 W) →
        activeValues x W = {a,b}) ∧
      (((∃ t ∈ permanent x w, t < 0) ∧ (∃ u ∈ permanent x w, 0 < u)) →
        a < 0 ∧ 0 < b ∧ (∀ t ∈ permanent x w, t < 0 → t ≤ a) ∧
          (∀ t ∈ permanent x w, 0 < t → b ≤ t)) := by
  classical
  obtain ⟨h',C,Pe,Po,hh',_,hH',_,hPe,hPo,_,_,_,_,hq⟩ :=
    polynomial_limits hx hx0 hw hw1 hm hpos hstep
  have heq := tendsto_nhds_unique hH' hH
  subst h'
  let Q := Pe*Po
  have hdeg : Q.natDegree ≤ 2*1 := natDegree_mul_le.trans (by linarith [hPe.2,hPo.2])
  have hzero : Q.eval 0 = 1 := by simp [Q,hPe.1,hPo.1]
  have hsupp := support_of_limits hx0 hw hw1 hm hpos hstep hzero hdeg hH hq
  have hin (k : ℕ) : w k ∈ Set.Icc (0 : ι → ℝ) 1 := by
    refine ⟨hw k,fun i => ?_⟩
    change w k i ≤ 1
    rw [← hw1 k]
    exact Finset.single_le_sum (fun j _ => hw k j) (Finset.mem_univ i)
  obtain ⟨W,_,f,hf,hW⟩ := isCompact_Icc.isSeqCompact hin
  obtain ⟨hvalues,hlo,hup⟩ := hsupp W f hf.tendsto_atTop hW
  have hcard : (activeValues x W).card = 2 := by have := hup hlt; omega
  have ep : ∃ a b : ℝ, a < b ∧ activeValues x W = {a,b} := by
    obtain ⟨a,b,hab,hh⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,h,hh⟩
    · exact ⟨b,a,h,by simpa [Finset.pair_comm] using hh⟩
  obtain ⟨a,b,hab,hs⟩ := ep
  have ha : a ∈ activeValues x W := by simp [hs]
  have hb : b ∈ activeValues x W := by simp [hs]
  have haP := positive_limit_permanent hw hstep hf.tendsto_atTop hW ha
  have hbP := positive_limit_permanent hw hstep hf.tendsto_atTop hW hb
  let c := Pe.coeff 1 * Po.coeff 1
  have hformula (t : ℝ) : Q.eval t - h = c*(t-a)*(t-b) := by
    have h1 := hvalues a ha
    have h2 := hvalues b hb
    simp only [Q, eval_mul, affine_eval hPe, affine_eval hPo] at h1 h2 ⊢
    have hsum : (a-b)*(Pe.coeff 1 + Po.coeff 1 + c*(a+b)) = 0 := by
      dsimp [c]
      linear_combination h1-h2
    have hh := (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hab.ne)
    dsimp [c] at hh ⊢
    linear_combination h1+(t-a)*hh
  have hc : c ≠ 0 := by
    intro hz
    have h := hformula 0
    rw [hzero,hz] at h
    linarith
  refine ⟨a,b,hab,haP,hbP,?_,?_⟩
  · intro v g hg hv
    obtain ⟨hh,hhc,_⟩ := hsupp v g hg hv
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      have h := hformula t
      rw [hh t ht, sub_self] at h
      rcases (mul_eq_zero.mp h.symm) with hu | hu
      · have := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hc)
        simp [this]
      · simp [sub_eq_zero.mp hu]
    · simpa [hab.ne] using hhc
  · apply nearest_signed_pair hab _ _ hlt hzero hformula
    · rintro t ⟨i,rfl,hi⟩
      exact persistent_product_bound hw hw1 hm hpos hstep hh' hH hdeg hq i hi
    · obtain ⟨i,hi,_⟩ := haP; exact hi ▸ hx0 i
    · obtain ⟨i,hi,_⟩ := hbP; exact hi ▸ hx0 i

/-- At s=1 a nonterminating signed minimum-residual run converges on both
parities. Apart from finite stationarity, the norm ratio tends to a value strictly
between zero and one; both limits have the same two active eigenvalues. -/
theorem one_parity_and_pair {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun 1 x y p) :
    ∃ ye yo, Tendsto (fun k => y (2*k)) atTop (𝓝 ye) ∧
      Tendsto (fun k => y (2*k+1)) atTop (𝓝 yo) ∧
      ((∃ K, ∀ k ≥ K, y k = y K ∧ p k = 1) ∨
      ∃ ρ a b : ℝ, 0 < ρ ∧ ρ < 1 ∧
        Tendsto (fun k => Real.sqrt (energy x (weights y k) (p k))) atTop (𝓝 ρ) ∧
        a < b ∧ a ∈ permanent x (weights y) ∧ b ∈ permanent x (weights y) ∧
        activeValues x (fun i => ye i^2) = {a,b} ∧ activeValues x (fun i => yo i^2) = {a,b} ∧
        (((∃ t ∈ permanent x (weights y), t < 0) ∧ (∃ u ∈ permanent x (weights y), 0 < u)) →
          a < 0 ∧ 0 < b ∧ (∀ t ∈ permanent x (weights y), t < 0 → t ≤ a) ∧
            (∀ t ∈ permanent x (weights y), 0 < t → b ≤ t))) := by
  classical
  have hw (k i) : 0 ≤ weights y k i := sq_nonneg _
  obtain ⟨_,h,hh,hle,hH⟩ := energy_limit hw r.unit r.minimum r.positive r.weight_step
  rcases lt_or_eq_of_le hle with hlt | h1
  · obtain ⟨a,b,hab,ha,hb,hsupp,hmixed⟩ :=
      one_subcritical_pair hx hx0 hw r.unit r.minimum r.positive r.weight_step hH hlt
    have hW {f : ℕ → ℕ} {u : ι → ℝ} (hu : Tendsto (y ∘ f) atTop (𝓝 u)) :
        Tendsto ((weights y) ∘ f) atTop (𝓝 (fun i => u i^2)) :=
      tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hu i).pow 2
    have hmin (f : ℕ → ℕ) (u : ι → ℝ) (hf : StrictMono f) (hu : Tendsto (y ∘ f) atTop (𝓝 u)) :
        (activeValues x (fun i => u i^2)).card ≤ 1+1 := by
      rw [hsupp _ _ hf.tendsto_atTop (hW hu)]
      simp [hab.ne]
    obtain ⟨ye,yo,he,ho⟩ := minimal_support_parity hx hx0 r hmin
    have hmon (j : ℕ) : StrictMono (fun k : ℕ => 2*k+j) := strictMono_nat_of_lt_succ (by intro n; omega)
    refine ⟨ye,yo,he,ho,Or.inr ⟨Real.sqrt h,a,b,Real.sqrt_pos.mpr hh,?_,
      Real.continuous_sqrt.continuousAt.tendsto.comp hH,hab,ha,hb,?_,?_,hmixed⟩⟩
    · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hh.le hlt
    · exact hsupp _ _ (by simpa using (hmon 0).tendsto_atTop) (hW he)
    · exact hsupp _ _ (hmon 1).tendsto_atTop (hW ho)
  · subst h
    obtain ⟨K,hK⟩ := stationary_when_limit_one hx hx0 hw r.unit r.minimum r.positive r.weight_step hH
    have hstable (n : ℕ) : y (K+n) = y K := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hp := (hK (K+n) (by omega)).1
        have henergy : energy x (weights y (K+n)) (p (K+n)) = 1 := by
          simpa [hp,energy,weights] using r.unit (K+n)
        funext i
        rw [show K+(n+1) = (K+n)+1 by omega, r.step, henergy, hp]
        simpa using congrFun ih i
    have heq (k : ℕ) (hk : K ≤ k) : y k = y K := by
      simpa [Nat.add_sub_of_le hk] using hstable (k-K)
    have ht (j : ℕ) : Tendsto (fun k => y (2*k+j)) atTop (𝓝 (y K)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun k hk => (heq _ (by omega)).symm)
    exact ⟨y K,y K,by simpa using ht 0,ht 1,Or.inl ⟨K,fun k hk => ⟨heq k hk,(hK k hk).1⟩⟩⟩

end ForsytheKrylov.Hermitian
