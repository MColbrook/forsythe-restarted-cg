module
public import RestartedCG.SmallDualOrbit

/-! # Sign changes of an orthogonal polynomial on a finite real support -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian

def crossingGaps {n : ℕ} (x : Fin (n+1) → ℝ) (P : ℝ[X]) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ P.eval (x i.castSucc)*P.eval (x i.succ) < 0

/-- Orthogonality forces at least one sign reversal per polynomial degree
among consecutive nodes. The polynomial may have any nonzero leading
coefficient. The nonvanishing evaluations hold on the eventual support of
a nonterminating residual polynomial orbit. -/
theorem sign_changes_lower {n d : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (P : ℝ[X])
    (hne : ∀ i, P.eval (x i) ≠ 0)
    (ho : ∀ F : ℝ[X], F.degree < d → (∑ i, w i * P.eval (x i) * F.eval (x i)) = 0) :
    d ≤ (crossingGaps x P).card := by
  classical
  by_contra! hd
  let J := crossingGaps x P
  let mid := fun j : Fin n ↦ (x j.castSucc + x j.succ)/2
  let F := Lagrange.nodal J mid
  have gap j : x j.castSucc < mid j ∧ mid j < x j.succ := by
    have lt := hx (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    dsimp [mid]; constructor <;> linarith
  have hside (i : Fin (n+1)) (j : Fin n) : x i ≠ mid j := by
    by_cases h : i.val ≤ j.val
    · exact ne_of_lt ((hx.monotone (show i ≤ j.castSucc from h)).trans_lt (gap j).1)
    · exact ne_of_gt ((gap j).2.trans_le (hx.monotone (show j.succ ≤ i by change j.val + 1 ≤ i.val; omega)))
  let b (i : Fin (n+1)) := P.eval (x i)*F.eval (x i)
  have hFn (i) : F.eval (x i) ≠ 0 := by
    rw [show F = Lagrange.nodal J mid from rfl,Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ sub_ne_zero.mpr (hside i j))
  have hbn (i) : b i ≠ 0 := mul_ne_zero (hne i) (hFn i)
  have hnext (i : Fin n) : 0 < b i.castSucc*b i.succ := by
    let t (j : Fin n) := (x i.castSucc-mid j)*(x i.succ-mid j)
    have hgood (j : Fin n) (hj : j ≠ i) : 0 < t j := by
      rcases lt_or_gt_of_ne hj with h | h
      · have hz : mid j < x i.castSucc :=
          (gap j).2.trans_le (hx.monotone (show j.succ ≤ i.castSucc from h))
        exact mul_pos (sub_pos.mpr hz) (sub_pos.mpr (hz.trans (hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ))))
      · have hz : x i.succ < mid j :=
          (hx.monotone (show i.succ ≤ j.castSucc from h)).trans_lt (gap j).1
        exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).trans hz)) (sub_neg.mpr hz)
    have hf : F.eval (x i.castSucc)*F.eval (x i.succ) = ∏ j ∈ J,t j := by
      simp only [F,Lagrange.eval_nodal,t,Finset.prod_mul_distrib]
    rw [show b i.castSucc*b i.succ =
      (P.eval (x i.castSucc)*P.eval (x i.succ))*(F.eval (x i.castSucc)*F.eval (x i.succ)) by
        dsimp [b]; ring,hf]
    by_cases hi : i ∈ J
    · apply mul_pos_of_neg_of_neg (Finset.mem_filter.mp hi).2
      rw [← Finset.mul_prod_erase J t hi]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (gap i).1)
        (sub_pos.mpr (gap i).2)) (Finset.prod_pos (fun j hj ↦ hgood j (Finset.mem_erase.mp hj).1))
    · have hnon : ¬ P.eval (x i.castSucc)*P.eval (x i.succ) < 0 := by
        simpa [J,crossingGaps] using hi
      have hp := mul_ne_zero (hne i.castSucc) (hne i.succ)
      exact mul_pos (lt_of_le_of_ne (le_of_not_gt hnon) hp.symm)
        (Finset.prod_pos (fun j hj ↦ hgood j (fun h ↦ hi (h ▸ hj))))
  have hsamesign (i : Fin (n+1)) : 0 < b 0*b i := by
    induction i using Fin.induction with
    | zero => exact mul_self_pos.mpr (hbn 0)
    | succ i h =>
      have hm := mul_pos h (hnext i)
      have hsq := sq_pos_of_ne_zero (hbn i.castSucc)
      have hpos : 0 < (b 0*b i.succ)*(b i.castSucc)^2 := by
        convert hm using 1; ring
      exact pos_of_mul_pos_left hpos hsq.le
  have hsum := ho F (by
    rw [show F = Lagrange.nodal J mid from rfl, Lagrange.degree_nodal]
    exact_mod_cast hd)
  have hpositive : 0 < ∑ i, w i*(b 0*b i) := Finset.sum_pos
    (fun i _ ↦ mul_pos (hw i) (hsamesign i)) Finset.univ_nonempty
  have hzero : ∑ i, w i*(b 0*b i) = b 0*∑ i, w i*P.eval (x i)*F.eval (x i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [b]; ring
  rw [hzero,hsum,mul_zero] at hpositive
  exact lt_irrefl _ hpositive

/-- The distinct sign-changing gaps contain distinct real zeros. -/
theorem sign_changes_upper {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (P : ℝ[X]) (hp : P ≠ 0) : (crossingGaps x P).card ≤ P.natDegree := by
  classical
  let G := crossingGaps x P
  let gap := fun (i : Fin G.card) ↦ (G.orderIsoOfFin rfl i).val
  have hg : StrictMono gap := (G.orderIsoOfFin rfl).strictMono
  have hgap i : P.eval (x (gap i).castSucc)*P.eval (x (gap i).succ) < 0 :=
    (Finset.mem_filter.mp (G.orderIsoOfFin rfl i).property).2
  have hroot i : ∃ a, x (gap i).castSucc < a ∧ a < x (gap i).succ ∧ P.eval a = 0 := by
    let l := x (gap i).castSucc
    let r := x (gap i).succ
    have hlr : l < r := hx Fin.castSucc_lt_succ
    have hprod : P.eval l * P.eval r < 0 := hgap i
    have hclosed : ∃ a ∈ Set.Icc l r, P.eval a = 0 := by
      rcases mul_neg_iff.mp hprod with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact (intermediate_value_Icc' hlr.le P.continuous.continuousOn) ⟨hr.le,hl.le⟩
      · exact (intermediate_value_Icc hlr.le P.continuous.continuousOn) ⟨hl.le,hr.le⟩
    obtain ⟨a,ha,hez⟩ := hclosed
    refine ⟨a,lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_,hez⟩
    · rintro rfl; rw [hez,zero_mul] at hprod; exact lt_irrefl _ hprod
    · rintro rfl; rw [hez,mul_zero] at hprod; exact lt_irrefl _ hprod
  choose a ha using hroot
  have hm : StrictMono a := fun i j hij ↦ (ha i).2.1.trans_le
    (hx.monotone (show (gap i).succ ≤ (gap j).castSucc from hg hij)) |>.trans (ha j).1
  have hsub : Finset.univ.image a ⊆ P.roots.toFinset := by
    rintro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (ha i).2.2)
  have h := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  simpa [Finset.card_image_of_injective _ hm.injective] using h

theorem ordered_crossings {n d : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (P : ℝ[X]) (hd : d ≤ (crossingGaps x P).card) :
    ∃ G : Fin d → Fin n, StrictMono G ∧
      (∀ i, P.eval (x (G i).castSucc)*P.eval (x (G i).succ) < 0) ∧
      (∀ i j, i < j → x (G i).succ ≤ x (G j).castSucc) ∧
      ∀ i j, x j ≤ x (G i).castSucc ∨ x (G i).succ ≤ x j := by
  classical
  let J := crossingGaps x P
  let G (i : Fin d) : Fin n := (J.orderIsoOfFin rfl (i.castLE hd)).val
  have hm : StrictMono G := fun _ _ hij ↦ (J.orderIsoOfFin rfl).strictMono hij
  refine ⟨G,hm,fun i ↦ (Finset.mem_filter.mp (J.orderIsoOfFin rfl (i.castLE hd)).property).2,
    fun i j hij ↦ hx.monotone (show (G i).succ ≤ (G j).castSucc from hm hij),?_⟩
  intro i j
  rcases le_or_gt j.val (G i).val with h | h
  · exact Or.inl (hx.monotone h)
  · exact Or.inr (hx.monotone (show (G i).succ ≤ j from h))

/-- If only one nodal sign varies, crossings outside its two adjacent
gaps are fixed. If a pair of crossings varies at all, one member of the
pair is fixed and always on the same side of the other. -/
theorem varying_pair {n : ℕ} (g : Fin (n+1)) (G : ℕ → Finset (Fin n))
    (hcard : ∀ k, (G k).card = 2)
    (hstable : ∀ k (j : Fin n), j.castSucc ≠ g → j.succ ≠ g → (j ∈ G k ↔ j ∈ G 0))
    (hvar : ¬ ∀ k, G k = G 0) :
    ∃ j : Fin n, j.castSucc ≠ g ∧ j.succ ≠ g ∧ (∀ k, j ∈ G k) ∧
      (∀ k t, t ∈ G k → t ≠ j → t.castSucc = g ∨ t.succ = g) ∧
      ((∀ k t, t ∈ G k → t ≠ j → j < t) ∨ (∀ k t, t ∈ G k → t ≠ j → t < j)) := by
  classical
  let I := Finset.univ.filter (fun t : Fin n ↦ t.castSucc = g ∨ t.succ = g)
  have hI : I.card ≤ 2 := by
    have inj : Function.Injective (fun t : ↥I ↦ decide (t.val.castSucc = g)) := by
      intro a b he
      have ha := (Finset.mem_filter.mp a.property).2
      have hb := (Finset.mem_filter.mp b.property).2
      apply Subtype.ext
      by_cases h : a.val.castSucc = g
      · have h' : b.val.castSucc = g := by simpa [h, eq_comm] using he
        exact Fin.castSucc_injective _ (h.trans h'.symm)
      · have h' : b.val.castSucc ≠ g := by simpa [h, eq_comm] using he
        exact Fin.succ_injective _ ((ha.resolve_left h).trans (hb.resolve_left h').symm)
    simpa using Fintype.card_le_of_injective _ inj
  have hi (j : Fin n) : j ∉ I ↔ j.castSucc ≠ g ∧ j.succ ≠ g := by simp [I]
  have hj (k) : (G k) \ I = (G 0) \ I := by
    ext j
    simp only [Finset.mem_sdiff]
    by_cases h : j ∈ I
    · simp [h]
    · simp [h,hstable k j (hi j |>.mp h).1 (hi j |>.mp h).2]
  have hn : ((G 0) \ I).Nonempty := by
    by_contra hx
    have hz := Finset.not_nonempty_iff_eq_empty.mp hx
    have he (k) : G k = I := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.sdiff_eq_empty_iff_subset.mp ((hj k).trans hz)
      · rw [hcard]; exact hI
    exact hvar (fun k ↦ (he k).trans (he 0).symm)
  obtain ⟨j,hj0⟩ := hn
  have hmem k : j ∈ G k := (Finset.mem_sdiff.mp ((hj k).symm ▸ hj0)).1
  have hnot := (hi j).mp (Finset.mem_sdiff.mp hj0).2
  have hother (k t) (ht : t ∈ G k) (htj : t ≠ j) : t.castSucc = g ∨ t.succ = g := by
    by_contra hc
    have htI : t ∉ I := by simpa [I] using hc
    have ht0 : t ∈ G 0 := (hstable k t ((hi t).mp htI).1 ((hi t).mp htI).2).mp ht
    have htall l : t ∈ G l := (hstable l t ((hi t).mp htI).1 ((hi t).mp htI).2).mpr ht0
    have he l : {t,j} = G l := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (htall l) (Finset.singleton_subset_iff.mpr (hmem l))
      · simp [htj,hcard]
    exact hvar (fun l ↦ (he l).symm.trans (he 0))
  refine ⟨j,hnot.1,hnot.2,hmem,hother,?_⟩
  have h0 : j.val ≠ g.val := fun e ↦ hnot.1 (Fin.ext e)
  have h1 : j.val+1 ≠ g.val := fun e ↦ hnot.2 (Fin.ext e)
  rcases lt_or_gt_of_ne h0 with h | h
  · left
    intro k t ht htj
    rcases hother k t ht htj with e | e <;> have he := congrArg Fin.val e <;>
      change j.val < t.val <;> simp only [Fin.val_castSucc,Fin.val_succ] at he <;> omega
  · right
    intro k t ht htj
    rcases hother k t ht htj with e | e <;> have he := congrArg Fin.val e <;>
      change t.val < j.val <;> simp only [Fin.val_castSucc,Fin.val_succ] at he <;> omega

end ForsytheKrylov.Hermitian
