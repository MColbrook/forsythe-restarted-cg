module
public import RestartedCG.SmallDualOrbit

/-! # Convergence of an extreme root without an endpoint ratio

The limit may equal an endpoint. The Rayleigh inequality and reflection argument follow
Colbrook, Stepaniants and Townsend in `RestartedCG.RayleighOrbit`. The finite-factor argument
follows `RestartedCG.SmallDualOrbit`. Convergence uses log-concavity of a bounded positive sequence.
-/
@[expose] public section
noncomputable section
open Polynomial Filter ForsytheCG
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian

theorem log_concave_limit (u : ℕ → ℝ) (hu : ∀ k, 0 < u k)
    (hb : BddAbove (Set.range u))
    (hr : ∀ k, u (k+2)/u (k+1) ≤ u (k+1)/u k) :
    ∃ l : ℝ, Tendsto u atTop (𝓝 l) := by
  by_cases hm : ∀ k, u k ≤ u (k+1)
  · exact ⟨_,tendsto_atTop_ciSup (monotone_nat_of_le_succ hm) hb⟩
  push Not at hm
  obtain ⟨m,hm⟩ := hm
  have hratio : Antitone (fun k ↦ u (k+1)/u k) := antitone_nat_of_succ_le hr
  have hstep (k) : u ((k+1)+m) ≤ u (k+m) := by
    have h := hratio (show m ≤ k+m by omega)
    have hlt : u (m+1)/u m < 1 := (div_lt_one (hu m)).mpr hm
    have hd : u ((k+m)+1)/u (k+m) < 1 := h.trans_lt hlt
    simpa only [Nat.add_right_comm k 1 m] using ((div_lt_one (hu (k+m))).mp hd).le
  have hh : Antitone (fun k ↦ u (k+m)) := antitone_nat_of_succ_le hstep
  have hbound : BddBelow (Set.range (fun k ↦ u (k+m))) := ⟨0,by
    rintro _ ⟨k,rfl⟩; exact (hu _).le⟩
  exact ⟨_,(tendsto_add_atTop_iff_nat m).mp (tendsto_atTop_ciInf hh hbound)⟩

theorem right_root_limit
    (X : Finset ℝ) (S : ℕ → Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ)
    (a C : ℕ → ℝ) (d : ℕ) (left α : ℝ)
    (hgap : ∀ x ∈ X, x ≤ left ∨ α ≤ x) (hα : α ∈ X)
    (hinside : ∀ n, left < a n ∧ a n < α)
    (hmax : ∀ n, a n ∈ S n ∧ ∀ x ∈ S n, x ≤ a n)
    (hroots : ∀ n x, x ∈ S n → (K n).eval x = 0)
    (hcard : ∀ n, (S n).card = d)
    (hmonic : ∀ n, (K n).Monic) (hdegree : ∀ n, (K n).natDegree = d)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval x ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2)) : ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  classical
  let distance : ℕ → ℝ := fun n ↦ α - a n
  have hd (n : ℕ) : 0 < distance n := sub_pos.mpr (hinside n).2
  have hbound : BddAbove (Set.range distance) := by
    refine ⟨α-left,?_⟩
    rintro x ⟨n,rfl⟩
    exact sub_le_sub_left (hinside n).1.le α
  have hratio (n : ℕ) :
      distance (n + 2) / distance (n + 1) ≤ distance (n + 1) / distance n := by
    have hS (k : ℕ) : (S k).Nonempty := ⟨a k, (hmax k).1⟩
    have hdpos : 0 < d := hcard n ▸ (hS n).card_pos
    exact transportedPolynomialGapRatio X (S (n + 2)) (ν n) (ν (n + 2))
      (K n) (K (n + 1)) (K (n + 2)) (a n) (a (n + 1)) (a (n + 2)) left α (C n)
      hgap (hinside n) (hinside (n + 1)) (hν n) (fun x hx ↦ (hν (n + 2) x hx).le)
      (by simpa [hdegree] using hdpos) (by rw [hdegree, hcard])
      (hroots n (a n) (hmax n).1) (hroots (n + 1) (a (n + 1)) (hmax (n + 1)).1)
      (hS (n + 2)) (hmonic (n + 2)) (by rw [hdegree, hcard]) (hroots (n + 2))
      (hmax (n + 2)).2 (fun q hq ↦ hortho n q (by simpa [hdegree] using hq))
      (fun q hq ↦ hortho (n + 2) q (by simpa [hcard] using hq)) (hC n) (htransport n)
      ⟨α, hα, hnonzero n α hα⟩
  obtain ⟨l,ht⟩ := log_concave_limit distance hd hbound hratio
  exact ⟨α-l,by simpa only [distance,sub_sub_cancel] using
    (tendsto_const_nhds (x := α) (f := (atTop : Filter ℕ))).sub ht⟩

theorem left_root_limit
    (X : Finset ℝ) (S : ℕ → Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ)
    (a C : ℕ → ℝ) (d : ℕ) (α right : ℝ)
    (hgap : ∀ x ∈ X, x ≤ α ∨ right ≤ x) (hα : α ∈ X)
    (hinside : ∀ n, α < a n ∧ a n < right)
    (hmin : ∀ n, a n ∈ S n ∧ ∀ x ∈ S n, a n ≤ x)
    (hroots : ∀ n x, x ∈ S n → (K n).eval x = 0)
    (hcard : ∀ n, (S n).card = d)
    (hFactor : ∀ n, K n = ∏ x ∈ S n, (Polynomial.X - Polynomial.C x))
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval x ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2)) : ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  classical
  let reflect : ℝ ↪ ℝ := ⟨fun x ↦ -x, neg_injective⟩
  let S' := fun n ↦ (S n).map reflect
  let K' : ℕ → ℝ[X] := fun n ↦ ∏ x ∈ S' n, (Polynomial.X - Polynomial.C x)
  let ν' : ℕ → ℝ → ℝ := fun n x ↦ ν n (-x)
  let sign : ℝ := (-1) ^ d
  have hsign : sign ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmem (T : Finset ℝ) (x : ℝ) : x ∈ T.map reflect ↔ -x ∈ T := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [reflect] using hy
    · intro hx
      exact ⟨-x, hx, by simp [reflect]⟩
  have hE (n : ℕ) (x : ℝ) : (K' n).eval x = sign * (K n).eval (-x) := by
    have htimes (t : ℝ) : x - -t = (-1) * (-x - t) := by ring
    simp only [K', S', Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_map, reflect, Function.Embedding.coeFn_mk]
    simp_rw [htimes]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard n]
    congr 1
    rw [hFactor n]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hgap' (x : ℝ) (hx : x ∈ X.map reflect) : x ≤ -right ∨ -α ≤ x := by
    rcases hgap (-x) ((hmem X x).mp hx) with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hinside' (n : ℕ) : -right < -a n ∧ -a n < -α :=
    ⟨neg_lt_neg (hinside n).2, neg_lt_neg (hinside n).1⟩
  have hmax' (n : ℕ) : -a n ∈ S' n ∧ ∀ x ∈ S' n, x ≤ -a n := by
    refine ⟨(hmem (S n) (-a n)).mpr (by simpa using (hmin n).1), ?_⟩
    intro x hx
    have h := (hmin n).2 (-x) ((hmem (S n) x).mp hx)
    linarith
  have hroots' (n : ℕ) (x : ℝ) (hx : x ∈ S' n) : (K' n).eval x = 0 := by
    rw [hE, hroots n (-x) ((hmem (S n) x).mp hx), mul_zero]
  have hcard' (n : ℕ) : (S' n).card = d := by simp [S', hcard n]
  have hmonic' (n : ℕ) : (K' n).Monic :=
    monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x
  have hdegree' (n : ℕ) : (K' n).natDegree = d := by
    dsimp only [K']
    rw [natDegree_prod_of_monic (S' n) (fun x ↦ Polynomial.X - Polynomial.C x)
      (fun x _ ↦ monic_X_sub_C x)]
    simp [hcard' n]
  have hν' (n : ℕ) (x : ℝ) (hx : x ∈ X.map reflect) : 0 < ν' n x :=
    hν n (-x) ((hmem X x).mp hx)
  have hnonzero' (n : ℕ) (x : ℝ) (hx : x ∈ X.map reflect) : (K' n).eval x ≠ 0 := by
    rw [hE]
    exact mul_ne_zero hsign (hnonzero n (-x) ((hmem X x).mp hx))
  have hortho' (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < d) :
      finiteMoment (X.map reflect) (ν' n) (K' n * q) = 0 := by
    let p := q.comp (-Polynomial.X)
    have hp : p.natDegree < d := by
      apply Polynomial.natDegree_comp_le.trans_lt
      simpa only [natDegree_neg, natDegree_X, mul_one] using hq
    have hpEval (x : ℝ) : p.eval x = q.eval (-x) := by
      simp [p, Polynomial.eval_comp]
    unfold finiteMoment
    rw [Finset.sum_map]
    change (∑ x ∈ X, ν n (-(-x)) * (K' n * q).eval (-x)) = 0
    simp only [Polynomial.eval_mul, hE, neg_neg, ← hpEval]
    calc
      _ = sign * finiteMoment X (ν n) (K n * p) := by
        rw [finiteMoment, Finset.mul_sum]
        simp only [Polynomial.eval_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 0 := by rw [hortho n p hp, mul_zero]
  have htransport' (n : ℕ) (x : ℝ) (hx : x ∈ X.map reflect) :
      ν' (n + 2) x * ((K' (n + 1)).eval x) ^ 2 =
        C n * (ν' n x * ((K' n).eval x) ^ 2) := by
    have h := htransport n (-x) ((hmem X x).mp hx)
    simp only [ν', hE, mul_pow]
    calc
      _ = sign ^ 2 * (ν (n + 2) (-x) * ((K (n + 1)).eval (-x)) ^ 2) := by ring
      _ = _ := by rw [h]; ring
  obtain ⟨l,ht⟩ := right_root_limit (X.map reflect) S' K' ν' (fun n ↦ -a n) C d
    (-right) (-α) hgap' ((hmem X (-α)).mpr (by simpa using hα)) hinside' hmax' hroots' hcard'
    hmonic' hdegree' hν' hnonzero' hortho' hC htransport'
  exact ⟨-l,by simpa only [neg_neg] using ht.neg⟩

/-- The roots of one polynomial in an ordered list of sign-changing gaps. -/
theorem factor_in_gaps (P : ℝ[X]) {d : ℕ} (l r : Fin d → ℝ)
    (hlr : ∀ i, l i < r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (hm : P.Monic) (hd : P.natDegree = d) (hcross : ∀ i, P.eval (l i) * P.eval (r i) < 0) :
    ∃ a : Fin d → ℝ, (∀ i, l i < a i ∧ a i < r i ∧ P.eval (a i) = 0) ∧
      StrictMono a ∧ P = ∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)) := by
  have hn i := (mul_ne_zero_iff.mp (hcross i).ne)
  obtain ⟨a,ha,ho,hf⟩ := factorInStableSignGaps (fun _ ↦ P) d l r hlr hsep
    (fun _ ↦ hm) (fun _ ↦ hd) hcross (fun _ i ↦
      ⟨mul_self_pos.mpr (hn i).1,mul_self_pos.mpr (hn i).2⟩)
  exact ⟨a 0,ha 0,ho 0,hf 0⟩

theorem small_dual_limits
    (X : Finset ℝ) (ν : ℕ → ℝ → ℝ) (K : ℕ → ℝ[X]) (C : ℕ → ℝ)
    (d : ℕ) (hd : d ≤ 2) (l r : Fin d → ℝ)
    (hlr : ∀ i, l i < r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (hgap : ∀ i, l i ∈ X ∧ r i ∈ X ∧ ∀ x ∈ X, x ≤ l i ∨ r i ≤ x)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = d)
    (hcross : ∀ k i, (K k).eval (l i) * (K k).eval (r i) < 0)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval (x : ℝ) ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval (x : ℝ)) ^ 2 = C n * (ν n x * ((K n).eval (x : ℝ)) ^ 2)) :
    ∃ KLim : ℝ → ℝ, ∀ x, Tendsto (fun n ↦ (K n).eval (x : ℝ)) atTop (𝓝 (KLim x)) := by
  classical
  choose a ha hmono hfactor using fun k ↦ factor_in_gaps (K k) l r hlr hsep
    (hmonic k) (hdeg k) (hcross k)
  let S : ℕ → Finset ℝ := fun n ↦ Finset.univ.image (a n)
  have hcard (n : ℕ) : (S n).card = d := by
    simp only [S, Finset.card_image_of_injective _ (hmono n).injective, Finset.card_univ,
      Fintype.card_fin]
  have hinS (n : ℕ) (i : Fin d) : a n i ∈ S n :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hroots (n : ℕ) (x : ℝ) (hx : x ∈ S n) : (K n).eval (x : ℝ) = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (ha n i).2.2
  have hFactor (n : ℕ) : K n = ∏ x ∈ S n, (Polynomial.X - Polynomial.C x) := by
    rw [hfactor n]
    symm
    exact Finset.prod_image (fun i _ j _ hij ↦ (hmono n).injective hij)
  have hsingle (i : Fin d) : ∃ t : ℝ, Tendsto (fun n ↦ a n i) atTop (𝓝 t) := by
    by_cases hfirst : i.val = 0
    · have hmin (n : ℕ) : a n i ∈ S n ∧ ∀ x ∈ S n, a n i ≤ x := by
        refine ⟨hinS n i, ?_⟩
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        apply (hmono n).monotone
        change i.val ≤ j.val
        omega
      obtain ⟨t, ht⟩ := left_root_limit X S K ν
        (fun n ↦ a n i) C d (l i) (r i) (hgap i).2.2 (hgap i).1
        (fun n ↦ ⟨(ha n i).1, (ha n i).2.1⟩) hmin hroots hcard hFactor
        hν hnonzero hortho hC htransport
      exact ⟨t, ht⟩
    · have hmax (n : ℕ) : a n i ∈ S n ∧ ∀ x ∈ S n, x ≤ a n i := by
        refine ⟨hinS n i, ?_⟩
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        apply (hmono n).monotone
        change j.val ≤ i.val
        have hj := j.isLt
        omega
      obtain ⟨t, ht⟩ := right_root_limit X S K ν
        (fun n ↦ a n i) C d (l i) (r i) (hgap i).2.2 (hgap i).2.1
        (fun n ↦ ⟨(ha n i).1, (ha n i).2.1⟩) hmax hroots hcard hmonic hdeg
        hν hnonzero hortho hC htransport
      exact ⟨t, ht⟩
  choose aLim haLim using hsingle
  refine ⟨fun x ↦ ∏ i : Fin d, (x - aLim i), ?_⟩
  intro x
  have hEval (n : ℕ) : (K n).eval (x : ℝ) = ∏ i : Fin d, (x - a n i) := by
    rw [hfactor n]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  simp_rw [hEval]
  apply tendsto_finsetProd
  intro i _
  exact (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))).sub (haLim i)

end ForsytheKrylov.Hermitian

