module

public import RestartedCG.Rayleigh
public import RestartedCG.RootLimit
public import RestartedCG.RayleighOrbitStatement

@[expose] public section


open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheCG

/-- The largest-root limit on the eventual dual-weight orbit. Index zero here is any index after
the gap has become fixed. The factorisation and root bound are the usual real-root properties
of the finite orthogonal polynomials. The final hypothesis is the endpoint consequence of the
signed multiplier tending to one on E₊. -/
theorem rightExtremeRootLimitForDualOrbit
    (X : Finset ℝ) (S : ℕ → Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ)
    (a C : ℕ → ℝ) (d : ℕ) (left α R : ℝ)
    (hgap : ∀ x ∈ X, x ≤ left ∨ α ≤ x) (hα : α ∈ X)
    (hinside : ∀ n, left < a n ∧ a n < α)
    (hmax : ∀ n, a n ∈ S n ∧ ∀ x ∈ S n, x ≤ a n)
    (hroots : ∀ n x, x ∈ S n → (K n).eval x = 0)
    (hcard : ∀ n, (S n).card = d)
    (hmonic : ∀ n, (K n).Monic) (hdegree : ∀ n, (K n).natDegree = d)
    (hFactor : ∀ n, K n = ∏ x ∈ S n, (Polynomial.X - Polynomial.C x))
    (hboundedRoots : ∀ n x, x ∈ S n → |x| ≤ R)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval x ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2))
    (hlimit : Tendsto (fun n ↦ (K (n + 1)).eval α / (K n).eval α) atTop (𝓝 1)) :
    Antitone a ∧ ∃ l : ℝ, l < α ∧ Tendsto a atTop (𝓝 l) := by
  classical
  let distance : ℕ → ℝ := fun n ↦ α - a n
  let u : ℕ → ℝ := fun n ↦ |(K n).eval α|
  let M : ℝ := max 1 (|α| + R)
  have hM : 0 < M := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left ..)
  have hd (n : ℕ) : 0 < distance n := sub_pos.mpr (hinside n).2
  have hbound : BddAbove (Set.range distance) := by
    refine ⟨α - left, ?_⟩
    rintro x ⟨n, rfl⟩
    exact sub_le_sub_left (hinside n).1.le α
  have hu (n : ℕ) : 0 < u n := abs_pos.mpr (hnonzero n α hα)
  have hmajor (n : ℕ) : u n ≤ M ^ (d - 1) * distance n := by
    have hprod :
        ∏ x ∈ (S n).erase (a n), |α - x| ≤ ∏ _x ∈ (S n).erase (a n), M := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      intro x hx
      have hR := hboundedRoots n x (Finset.mem_of_mem_erase hx)
      calc
        |α - x| ≤ |α| + |x| := abs_sub _ _
        _ ≤ |α| + R := add_le_add_right hR _
        _ ≤ M := le_max_right _ _
    rw [Finset.prod_const, Finset.card_erase_of_mem (hmax n).1, hcard n] at hprod
    have hEval : (K n).eval α = ∏ x ∈ S n, (α - x) := by
      rw [hFactor n]
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    dsimp only [u, distance]
    rw [hEval, ← Finset.mul_prod_erase (S n) (fun x ↦ α - x) (hmax n).1,
      abs_mul, abs_of_pos (hd n), Finset.abs_prod]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hprod (hd n).le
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
  have huRatio : Tendsto (fun n ↦ u (n + 1) / u n) atTop (𝓝 1) := by
    simpa only [u, abs_div, abs_one] using hlimit.abs
  have hstep (ρ : ℝ) (hρ : ρ < 1) : ∀ᶠ n in atTop, ρ * u n ≤ u (n + 1) := by
    filter_upwards [huRatio.eventually_const_lt hρ] with n hn
    exact ((lt_div_iff₀ (hu n)).mp hn).le
  obtain ⟨hmono, l, hl, ht⟩ := extremeRootDistanceLimit distance u (M ^ (d - 1))
    hd hbound hu (pow_pos hM _) hmajor hratio hstep
  refine ⟨?_, α - l, by linarith, ?_⟩
  · intro i j hij
    have h := hmono hij
    dsimp [distance] at h
    linarith
  · simpa only [distance, sub_sub_cancel] using
      (tendsto_const_nhds (x := α) (f := (atTop : Filter ℕ))).sub ht


/-- The smallest-root limit, obtained by reflecting the nodes and the roots and applying the
right-endpoint result. -/
theorem leftExtremeRootLimitForDualOrbit
    (X : Finset ℝ) (S : ℕ → Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ)
    (a C : ℕ → ℝ) (d : ℕ) (α right R : ℝ)
    (hgap : ∀ x ∈ X, x ≤ α ∨ right ≤ x) (hα : α ∈ X)
    (hinside : ∀ n, α < a n ∧ a n < right)
    (hmin : ∀ n, a n ∈ S n ∧ ∀ x ∈ S n, a n ≤ x)
    (hroots : ∀ n x, x ∈ S n → (K n).eval x = 0)
    (hcard : ∀ n, (S n).card = d)
    (hFactor : ∀ n, K n = ∏ x ∈ S n, (Polynomial.X - Polynomial.C x))
    (hboundedRoots : ∀ n x, x ∈ S n → |x| ≤ R)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval x ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2))
    (hlimit : Tendsto (fun n ↦ (K (n + 1)).eval α / (K n).eval α) atTop (𝓝 1)) :
    Monotone a ∧ ∃ l : ℝ, α < l ∧ Tendsto a atTop (𝓝 l) := by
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
    simp [natDegree_X_sub_C, hcard' n]
  have hbound' (n : ℕ) (x : ℝ) (hx : x ∈ S' n) : |x| ≤ R := by
    simpa only [abs_neg] using hboundedRoots n (-x) ((hmem (S n) x).mp hx)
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
  have hlimit' : Tendsto (fun n ↦ (K' (n + 1)).eval (-α) / (K' n).eval (-α)) atTop (𝓝 1) := by
    simp only [hE, neg_neg, mul_div_mul_left _ _ hsign]
    exact hlimit
  obtain ⟨hanti, l, hl, ht⟩ := rightExtremeRootLimitForDualOrbit
    (X.map reflect) S' K' ν' (fun n ↦ -a n) C d (-right) (-α) R hgap'
    ((hmem X (-α)).mpr (by simpa using hα)) hinside' hmax' hroots' hcard'
    hmonic' hdegree' (fun _ ↦ rfl) hbound' hν' hnonzero' hortho' hC htransport' hlimit'
  refine ⟨?_, -l, by linarith, ?_⟩
  · intro i j hij
    have hij' := hanti hij
    dsimp only at hij'
    linarith
  · simpa only [neg_neg] using ht.neg

end ForsytheCG
