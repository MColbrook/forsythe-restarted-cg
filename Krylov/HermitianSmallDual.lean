module
public import Krylov.HermitianGaps
public import Krylov.HermitianRayleigh

/-! # Dual degrees zero, one and two on the reciprocal spectrum

All but one spectral node may have stable signs. At a possible exceptional
node the dual values tend to zero. Both roots of a quadratic still converge.
-/
@[expose] public section
noncomputable section
open Polynomial ForsytheCG Filter
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian

structure DualData {n : ℕ} (x : Fin (n+1) → ℝ) (K : ℕ → ℝ[X]) (d : ℕ) where
  ν : ℕ → ℝ → ℝ
  C : ℕ → ℝ
  monotoneNodes : StrictMono x
  monic : ∀ k, (K k).Monic
  degree : ∀ k, (K k).natDegree = d
  weights : ∀ k t, t ∈ Finset.univ.image x → 0 < ν k t
  nonzero : ∀ k t, t ∈ Finset.univ.image x → (K k).eval t ≠ 0
  moment : ∀ k (p : ℝ[X]), p.natDegree < d →
    finiteMoment (Finset.univ.image x) (ν k) (K k*p) = 0
  positive : ∀ k, 0 < C k
  transport : ∀ k t, t ∈ Finset.univ.image x →
    ν (k+2) t*((K (k+1)).eval t)^2 = C k*(ν k t*((K k).eval t)^2)

variable {n d : ℕ} {x : Fin (n+1) → ℝ} {K : ℕ → ℝ[X]}

theorem DualData.cross_count (D : DualData x K d) (k) :
    (crossingGaps x (K k)).card = d := by
  have hi i := Finset.mem_image_of_mem x (Finset.mem_univ i)
  have lower := sign_changes_lower x D.monotoneNodes (fun i ↦ D.ν k (x i))
    (fun i ↦ D.weights k _ (hi i)) (K k) (fun i ↦ D.nonzero k _ (hi i)) (d := d) (by
      intro p hp
      by_cases h0 : p = 0
      · simp [h0]
      have hz := D.moment k p ((natDegree_lt_iff_degree_lt h0).mpr hp)
      rw [finiteMoment,Finset.sum_image (fun i _ j _ h ↦ D.monotoneNodes.injective h)] at hz
      simpa [mul_assoc] using hz)
  exact le_antisymm ((sign_changes_upper x D.monotoneNodes _ (D.monic k).ne_zero).trans_eq
    (D.degree k)) lower

theorem DualData.consecutive (D : DualData x K d) (j : Fin n) :
    x j.castSucc ∈ Finset.univ.image x ∧ x j.succ ∈ Finset.univ.image x ∧
      ∀ t ∈ Finset.univ.image x, t ≤ x j.castSucc ∨ x j.succ ≤ t := by
  refine ⟨Finset.mem_image_of_mem x (Finset.mem_univ _),
    Finset.mem_image_of_mem x (Finset.mem_univ _),?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  rcases le_or_gt i.val j.val with h | h
  · exact Or.inl (D.monotoneNodes.monotone h)
  · exact Or.inr (D.monotoneNodes.monotone (show j.succ ≤ i from h))

theorem DualData.fixed_gaps (D : DualData x K d) (hd : d ≤ 2)
    (hg : ∀ k, crossingGaps x (K k) = crossingGaps x (K 0)) :
    ∃ L : ℝ → ℝ, ∀ t, Tendsto (fun k ↦ (K k).eval t) atTop (𝓝 (L t)) := by
  obtain ⟨G,_,hc,hsep,_⟩ := ordered_crossings x D.monotoneNodes (K 0) (D.cross_count 0).ge
  have hall (k i) : (K k).eval (x (G i).castSucc)*(K k).eval (x (G i).succ) < 0 := by
    have hm : G i ∈ crossingGaps x (K 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc i⟩
    have hmk : G i ∈ crossingGaps x (K k) := (hg k).symm ▸ hm
    exact (Finset.mem_filter.mp hmk).2
  exact small_dual_limits _ D.ν K D.C d hd (fun i ↦ x (G i).castSucc) (fun i ↦ x (G i).succ)
    (fun i ↦ D.monotoneNodes Fin.castSucc_lt_succ) hsep (fun i ↦ D.consecutive (G i))
    D.monic D.degree hall D.weights D.nonzero D.moment D.positive D.transport

/-- With two ordered roots, a fixed gap for the root of a fixed rank gives
its convergence. The second root tends to the exceptional node, since the
two factors evaluated there have product tending to zero. -/
theorem DualData.quadratic_limit (D : DualData x K 2)
    (j : Fin n) (g : Fin (n+1)) (h0 : j.castSucc ≠ g) (h1 : j.succ ≠ g)
    (a : ℕ → Fin 2 → ℝ) (hm : ∀ k, StrictMono (a k))
    (hf : ∀ k, K k = ∏ i, (Polynomial.X - Polynomial.C (a k i)))
    (b : Fin 2) (hb : ∀ k, x j.castSucc < a k b ∧ a k b < x j.succ)
    (hg : Tendsto (fun k ↦ (K k).eval (x g)) atTop (𝓝 0)) :
    ∃ L : ℝ → ℝ, ∀ t, Tendsto (fun k ↦ (K k).eval t) atTop (𝓝 (L t)) := by
  classical
  let S := fun k ↦ Finset.univ.image (a k)
  have hs k : (S k).card = 2 := by simp [S,Finset.card_image_of_injective _ (hm k).injective]
  have hi k i : a k i ∈ S k := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hf' k : K k = ∏ t ∈ S k, (Polynomial.X-Polynomial.C t) := by
    rw [hf]; symm
    exact Finset.prod_image (fun i _ z _ h ↦ (hm k).injective h)
  have hz k t (ht : t ∈ S k) : (K k).eval t = 0 := by
    rw [hf',Polynomial.eval_prod]
    apply Finset.prod_eq_zero ht; simp
  have hlim : ∃ l, Tendsto (fun k ↦ a k b) atTop (𝓝 l) := by
    by_cases he : b = 0
    · apply left_root_limit _ S K D.ν _ D.C 2 (x j.castSucc) (x j.succ)
        (D.consecutive j).2.2 (D.consecutive j).1 hb _ hz hs hf' D.weights D.nonzero
        D.moment D.positive D.transport
      intro k; refine ⟨hi _ _,?_⟩
      rintro t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact (hm k).monotone (by rw [he]; exact Fin.zero_le _)
    · apply right_root_limit _ S K D.ν _ D.C 2 (x j.castSucc) (x j.succ)
        (D.consecutive j).2.2 (D.consecutive j).2.1 hb _ hz hs D.monic D.degree
        D.weights D.nonzero D.moment D.positive D.transport
      intro k; refine ⟨hi _ _,?_⟩
      rintro t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      apply (hm k).monotone; omega
  obtain ⟨l,hl⟩ := hlim
  have hlo := ge_of_tendsto hl (Eventually.of_forall (fun k ↦ (hb k).1.le))
  have hhi := le_of_tendsto hl (Eventually.of_forall (fun k ↦ (hb k).2.le))
  have hne : x g-l ≠ 0 := by
    have hv : j.val ≠ g.val := fun h ↦ h0 (Fin.ext h)
    have hv' : j.val+1 ≠ g.val := fun h ↦ h1 (Fin.ext h)
    by_cases hs : g.val < j.val
    · exact (sub_neg.mpr ((D.monotoneNodes (show g < j.castSucc from hs)).trans_le hlo)).ne
    · exact (sub_pos.mpr (hhi.trans_lt (D.monotoneNodes
        (show j.succ < g from (show j.val+1 < g.val by omega))))).ne'
  let c : Fin 2 := if b = 0 then 1 else 0
  have heval (k t) : (K k).eval t = (t-a k b)*(t-a k c) := by
    rw [hf,Fin.prod_univ_two]
    fin_cases b <;> simp [c,mul_comm]
  have hg' := hg.div (tendsto_const_nhds.sub hl) hne
  have hup : Tendsto (fun k ↦ x g-a k c) atTop (𝓝 0) := by
    rw [zero_div] at hg'
    apply hg'.congr'
    filter_upwards [(tendsto_const_nhds.sub hl).eventually_ne hne] with k hk
    exact (div_eq_iff hk).mpr ((heval k (x g)).trans (mul_comm _ _))
  have hc : Tendsto (fun k ↦ a k c) atTop (𝓝 (x g)) := by
    simpa using (tendsto_const_nhds (x := x g)).sub hup
  refine ⟨fun t ↦ (t-l)*(t-x g),fun t ↦ ?_⟩
  simpa only [heval] using ((tendsto_const_nhds (x := t)).sub hl).mul
    ((tendsto_const_nhds (x := t)).sub hc)

/-- The signs at the other nodes fix all non-adjacent crossings. A single
exceptional node suffices even when its dual sign changes infinitely often. -/
theorem DualData.one_exception (D : DualData x K d) (hd : d ≤ 2) (g : Fin (n+1))
    (hstable : ∀ k i, i ≠ g → 0 < (K k).eval (x i)*(K 0).eval (x i))
    (hg : Tendsto (fun k ↦ (K k).eval (x g)) atTop (𝓝 0)) :
    ∃ L : ℝ → ℝ, ∀ t, Tendsto (fun k ↦ (K k).eval t) atTop (𝓝 (L t)) := by
  classical
  let G := fun k ↦ crossingGaps x (K k)
  by_cases fixed : ∀ k, G k = G 0
  · exact D.fixed_gaps hd fixed
  interval_cases d
  · exfalso; apply fixed; intro k
    have h k := Finset.card_eq_zero.mp (D.cross_count k)
    exact (h k).trans (h 0).symm
  · have he k t : (K k).eval t = (K k).coeff 0+t := by
      rw [(K k).eval_eq_sum_range' (show (K k).natDegree < 2 by rw [D.degree]; decide)]
      have h1 : (K k).coeff 1 = 1 := by rw [← D.degree k]; exact (D.monic k).coeff_natDegree
      simp [Finset.sum_range_succ,h1]
    have hc : Tendsto (fun k ↦ (K k).coeff 0) atTop (𝓝 (-x g)) := by
      simpa [he] using hg.sub_const (x g)
    exact ⟨fun t ↦ -x g+t,fun t ↦ by simpa [he] using hc.add_const t⟩
  · have hreg k (j : Fin n) (h0 : j.castSucc ≠ g) (h1 : j.succ ≠ g) :
        j ∈ G k ↔ j ∈ G 0 := by
      let a := (K k).eval (x j.castSucc)*(K k).eval (x j.succ)
      let b := (K 0).eval (x j.castSucc)*(K 0).eval (x j.succ)
      have hp : 0 < a*b := by
        convert mul_pos (hstable k _ h0) (hstable k _ h1) using 1; dsimp [a,b]; ring
      have hsg : a < 0 ↔ b < 0 := by
        rcases mul_pos_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb,ha.not_gt,hb.not_gt]
      simpa [G,crossingGaps,a,b] using hsg
    obtain ⟨j,h0,h1,hmem,_,hside⟩ := varying_pair g G D.cross_count hreg fixed
    let ord (k) (i : Fin 2) := (((G k).orderIsoOfFin (D.cross_count k)) i).val
    have hord k : StrictMono (ord k) := ((G k).orderIsoOfFin (D.cross_count k)).strictMono
    have ho k i : ord k i ∈ G k := (((G k).orderIsoOfFin (D.cross_count k)) i).property
    have hsur k : ∃ i, ord k i = j := by
      refine ⟨((G k).orderIsoOfFin (D.cross_count k)).symm ⟨j,hmem k⟩,?_⟩
      exact congrArg Subtype.val (((G k).orderIsoOfFin _).apply_symm_apply _)
    have hb : ∃ b : Fin 2, ∀ k, ord k b = j := by
      rcases hside with hleft | hright
      · refine ⟨0,fun k ↦ ?_⟩
        obtain ⟨i,hi⟩ := hsur k
        exact by_contra fun hn ↦ (hleft k _ (ho k 0) hn).not_ge
          (hi ▸ (hord k).monotone (Fin.zero_le i))
      · refine ⟨1,fun k ↦ ?_⟩
        obtain ⟨i,hi⟩ := hsur k
        exact by_contra fun hn ↦ (hright k _ (ho k 1) hn).not_ge
          (hi ▸ (hord k).monotone (show i ≤ 1 by omega))
    let l k i := x (ord k i).castSucc
    let r k i := x (ord k i).succ
    have hneg k i : (K k).eval (l k i)*(K k).eval (r k i) < 0 := (Finset.mem_filter.mp (ho k i)).2
    choose a ha hm hf using fun k ↦ factor_in_gaps (K k) (l k) (r k)
      (fun i ↦ D.monotoneNodes Fin.castSucc_lt_succ)
      (fun i j hij ↦ D.monotoneNodes.monotone (show (ord k i).succ ≤ (ord k j).castSucc from hord k hij))
      (D.monic k) (D.degree k) (hneg k)
    obtain ⟨b,hb⟩ := hb
    apply D.quadratic_limit j g h0 h1 a hm hf b _ hg
    intro k
    simpa [l,r,hb] using And.intro (ha k b).1 (ha k b).2.1

def DualData.shift (D : DualData x K d) (N : ℕ) : DualData x (fun k ↦ K (k+N)) d where
  ν := fun k ↦ D.ν (k+N)
  C := fun k ↦ D.C (k+N)
  monotoneNodes := D.monotoneNodes
  monic := fun k ↦ D.monic _
  degree := fun k ↦ D.degree _
  weights := fun k ↦ D.weights _
  nonzero := fun k ↦ D.nonzero _
  moment := fun k ↦ D.moment _
  positive := fun k ↦ D.positive _
  transport := fun k t ht ↦ by
    simpa only [Nat.add_right_comm k 1 N,Nat.add_right_comm k 2 N] using D.transport (k+N) t ht

/-- Nodes of the limiting positive level have eventually constant dual
sign. The exceptional set has size at most one. -/
theorem DualData.eventual_signs (D : DualData x K d) (hd : d ≤ 2)
    (E : Finset (Fin (n+1))) (hcard : E.card ≤ 1)
    (hs : ∀ i, i ∉ E → ∀ᶠ k in atTop, 0 < (K (k+1)).eval (x i)/(K k).eval (x i))
    (hz : ∀ i ∈ E, Tendsto (fun k ↦ (K k).eval (x i)) atTop (𝓝 0)) :
    ∃ L : ℝ → ℝ, ∀ t, Tendsto (fun k ↦ (K k).eval t) atTop (𝓝 (L t)) := by
  classical
  have he : ∀ᶠ k in atTop, ∀ i, i ∉ E → 0 < (K (k+1)).eval (x i)/(K k).eval (x i) :=
    (eventually_all).mpr fun i ↦ by by_cases h : i ∈ E <;> simp [h,hs]
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let P := fun k ↦ K (k+N)
  let D' : DualData x P d := D.shift N
  have hnon k i := D.nonzero k (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hstable k i (hi : i ∉ E) : 0 < (P k).eval (x i)*(P 0).eval (x i) := by
    induction k with
    | zero => exact mul_self_pos.mpr (hnon _ _)
    | succ k ih =>
      have hr := hN (k+N) (by omega) i hi
      have h := mul_pos hr ih
      have ht : (K (k+N+1)).eval (x i)/(K (k+N)).eval (x i)*
          ((K (k+N)).eval (x i)*(P 0).eval (x i)) =
          (P (k+1)).eval (x i)*(P 0).eval (x i) := by
        dsimp only [P]; rw [Nat.add_right_comm k 1 N,←mul_assoc,div_mul_cancel₀ _ (hnon _ _)]
      exact ht ▸ h
  suffices htail : ∃ L : ℝ → ℝ, ∀ t, Tendsto (fun k ↦ (P k).eval t) atTop (𝓝 (L t)) by
    obtain ⟨L,hL⟩ := htail
    exact ⟨L,fun t ↦ (tendsto_add_atTop_iff_nat (f := fun k ↦ (K k).eval t) N).mp (hL t)⟩
  by_cases hE : E.Nonempty
  · obtain ⟨g,hg⟩ := hE
    have hsub : E ⊆ {g} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hg) (by simpa using hcard)).ge
    exact D'.one_exception hd g (fun k i hi ↦ hstable k i
      (fun h ↦ hi (Finset.mem_singleton.mp (hsub h)))) ((hz g hg).comp (tendsto_add_atTop_nat N))
  · have none := Finset.not_nonempty_iff_eq_empty.mp hE
    apply D'.fixed_gaps hd
    intro k
    ext j
    let a := (P k).eval (x j.castSucc)*(P k).eval (x j.succ)
    let b := (P 0).eval (x j.castSucc)*(P 0).eval (x j.succ)
    have hp : 0 < a*b := by
      convert mul_pos (hstable k j.castSucc (by simp [none])) (hstable k j.succ (by simp [none])) using 1
      dsimp [a,b]; ring
    have hsg : a < 0 ↔ b < 0 := by
      rcases mul_pos_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb,ha.not_gt,hb.not_gt]
    simpa [crossingGaps,a,b] using hsg

end ForsytheKrylov.Hermitian
