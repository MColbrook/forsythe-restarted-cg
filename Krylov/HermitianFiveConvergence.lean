module
public import Krylov.HermitianFiveGood
public import Krylov.HermitianFiveBad

/-! Choice of the extreme-root estimate or the logarithmic test for a
charged five-node reciprocal face. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial RestartedCG
open scoped Topology BigOperators Classical
namespace ForsytheKrylov.Hermitian.FiveData

theorem converges {J A : Finset ℝ} (d : FiveData J A) :
    ∃ G : ℝ[X], ∀ t, Tendsto (fun k => (d.K k).eval t) atTop (𝓝 (G.eval t)) := by
  classical
  let f := J.orderIsoOfFin d.card
  let e := fun i : Fin 5 => (f i : ℝ)
  have he : StrictMono e := fun i j hij => f.strictMono hij
  have hJ (i) : e i ∈ J := (f i).property
  have enum : Finset.univ.image e = J := by
    ext t
    constructor
    · intro ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; exact hJ i
    · intro ht; obtain ⟨i,hi⟩ := f.surjective ⟨t,ht⟩
      exact Finset.mem_image.mpr ⟨i,by simp,congrArg Subtype.val hi⟩
  let D := Lagrange.nodal J id
  have hD (t : ℝ) : D.eval t = (t-e 0)*((t-e 1)*((t-e 2)*((t-e 3)*(t-e 4)))) := by
    dsimp only [D]; rw [← enum,Lagrange.eval_nodal,Finset.prod_image he.injective.injOn]
    simp [Fin.prod_univ_succ,Fin.succ]
  let M := d.Pe*d.Po
  obtain ⟨α,hfactor⟩ := reciprocal_five_factor J M d.h d.card (d.de.mul d.do') d.hlt d.poslevel
  obtain ⟨E,ue,hE,hcE,heE,hoE⟩ := d.phase_orth d.Pe (Or.inl rfl)
  obtain ⟨O,uo,hO,hcO,heO,hoO⟩ := d.phase_orth d.Po (Or.inr rfl)
  have geo := reciprocal_five_geometry e d.Pe d.Po E O ue uo α d.h he
    (fun i => d.nodes_ne _ (Finset.mem_union_left A (hJ i))) d.hpos d.hlt d.de d.do'
  rw [enum] at geo
  obtain ⟨re,ro,j,hj,hgap,hPe,hPo,hj0,hj2,hcases⟩ := geo hE hO hcE hcO heE heO hoE hoO hfactor
  have cross (g) (hg : g∈A) : D.eval g*(g-α)<0 := by
    have h := congrArg (eval g) hfactor
    simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_X] at h
    have hm := d.neglevel g hg
    simp only [eval_mul] at hm
    have hp : 0 < g^6 := Even.pow_pos (by decide : Even 6) (d.nodes_ne g (Finset.mem_union_right J hg))
    apply neg_of_mul_neg_right (a:=1-d.h) _ (sub_pos.mpr d.hlt).le
    change (1-d.h)*((Lagrange.nodal J id).eval g*(g-α)) < 0
    simp only [M,eval_mul] at h
    rw [hm] at h
    nlinarith [mul_pos d.hpos hp]
  have leftα (t) (ht : t∈A) (hd : 0<D.eval t) : t<α :=
    sub_neg.mp (neg_of_mul_neg_right (cross t ht) hd.le)
  have rightα (t) (ht : t∈A) (hd : D.eval t<0) : α<t :=
    sub_pos.mp (pos_of_mul_neg_right (cross t ht) hd.le)
  have h01 := he (show (0:Fin 5)<1 by decide)
  have h12 := he (show (1:Fin 5)<2 by decide)
  have h23 := he (show (2:Fin 5)<3 by decide)
  have h34 := he (show (3:Fin 5)<4 by decide)
  have Dleft (z : ℝ) (h₀ : e 0<z) (h₁ : z<e 1) : 0<D.eval z := by
    rw [hD]
    exact mul_pos (sub_pos.mpr h₀) (mul_pos_of_neg_of_neg (sub_neg.mpr h₁)
      (mul_neg_of_neg_of_pos (sub_neg.mpr (h₁.trans h12))
      (mul_pos_of_neg_of_neg (sub_neg.mpr (h₁.trans (h12.trans h23)))
        (sub_neg.mpr (h₁.trans (h12.trans (h23.trans h34)))))))
  have Dright (z : ℝ) (h₃ : e 3<z) (h₄ : z<e 4) : D.eval z<0 := by
    rw [hD]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ((h01.trans (h12.trans h23)).trans h₃))
      (mul_neg_of_pos_of_neg (sub_pos.mpr ((h12.trans h23).trans h₃))
      (mul_neg_of_pos_of_neg (sub_pos.mpr (h23.trans h₃))
      (mul_neg_of_pos_of_neg (sub_pos.mpr h₃) (sub_neg.mpr h₄))))
  have r0e := (hgap 0).1; have r0o := (hgap 0).2
  have r2e := (hgap 2).1; have r2o := (hgap 2).2
  rw [hj0] at r0e r0o; rw [hj2] at r2e r2o
  change e 0<re 0 ∧ re 0<e 1 at r0e; change e 0<ro 0 ∧ ro 0<e 1 at r0o
  change e 3<re 2 ∧ re 2<e 4 at r2e; change e 3<ro 2 ∧ ro 2<e 4 at r2o
  have ev (F : ℝ[X]) (r : Fin 3 → ℝ) (h : F=∏ i, (X-C (r i))) (t : ℝ) :
      F.eval t=(t-r 0)*((t-r 1)*(t-r 2)) := by simp [h,Fin.prod_univ_succ,Fin.succ]
  have gap (i : Fin 4) (t : ℝ) (ht : t∈J) : t≤e i.castSucc ∨ e i.succ≤t := by
    rw [← enum] at ht; obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
    rcases le_or_gt b i.castSucc with hb|hb
    · exact Or.inl (he.monotone hb)
    · exact Or.inr (he.monotone (show i.val+1 ≤ b.val from hb))
  rcases hcases with ⟨hj1,ha,hb,sign⟩ | ⟨hj1,ha,hb,sign⟩
  · by_cases hall : ∀ g ∈ A, e 2<g
    · exact d.good (e 1) (e 2) true (hJ _) (hJ _) h12 (gap 1) hall sign
    push Not at hall
    obtain ⟨g,hg,hg₂⟩ := hall
    have hdg : 0<D.eval g := pos_of_mul_neg_left (cross g hg) (sub_neg.mpr (hg₂.trans_lt ha)).le
    have alld (t) (ht : t∈A) : 0<D.eval t := by
      rcases lt_trichotomy (D.eval t) 0 with h|h|h
      · exact (d.one_side ⟨t,ht,g,hg,h,hdg⟩).elim
      · have := cross t ht; simp [h] at this
      · exact h
    have allβ (t) (ht : t∈A) : t≤e 3 := by
      by_contra! gt
      exact (Dright t gt ((leftα t ht (alld t ht)).trans hb)).not_gt (alld t ht)
    obtain ⟨z,hzmin,hzmax⟩ := exists_between (lt_min r2e.1 r2o.1)
    have dz := Dright z hzmin ((lt_min_iff.mp hzmax).1.trans r2e.2)
    have znot : z∉J∪A := by
      intro h; rcases Finset.mem_union.mp h with h|h
      · exact dz.ne (Lagrange.eval_nodal_at_node (v:=id) h)
      · exact hzmin.not_ge (allβ _ h)
    have r1e := (hgap 1).1; have r1o := (hgap 1).2
    rw [hj1] at r1e r1o
    change e 2<re 1 ∧ re 1<e 3 at r1e; change e 2<ro 1 ∧ ro 1<e 3 at r1o
    apply False.elim (d.bad_right (e 1) (e 2) (e 3) z g (hJ _) (hJ _) hg znot hzmin h23.le allβ dz hdg _ _ sign)
    · rw [ev _ _ hPe]; exact mul_neg_of_pos_of_neg (sub_pos.mpr (r0e.2.trans ((h12.trans h23).trans hzmin)))
        (mul_neg_of_pos_of_neg (sub_pos.mpr (r1e.2.trans hzmin)) (sub_neg.mpr (lt_min_iff.mp hzmax).1))
    · rw [ev _ _ hPo]; exact mul_neg_of_pos_of_neg (sub_pos.mpr (r0o.2.trans ((h12.trans h23).trans hzmin)))
        (mul_neg_of_pos_of_neg (sub_pos.mpr (r1o.2.trans hzmin)) (sub_neg.mpr (lt_min_iff.mp hzmax).2))
  · by_cases hall : ∀ g ∈ A, g<e 2
    · exact d.good (e 2) (e 3) false (hJ _) (hJ _) h23 (gap 2) hall sign
    push Not at hall
    obtain ⟨g,hg,hg₂⟩ := hall
    have hdg : D.eval g<0 := neg_of_mul_neg_left (cross g hg) (sub_pos.mpr (hb.trans_le hg₂)).le
    have alld (t) (ht : t∈A) : D.eval t<0 := by
      rcases lt_trichotomy (D.eval t) 0 with h|h|h
      · exact h
      · have := cross t ht; simp [h] at this
      · exact (d.one_side ⟨g,hg,t,ht,hdg,h⟩).elim
    have allβ (t) (ht : t∈A) : e 1≤t := by
      by_contra! lt
      exact (Dleft t (ha.trans (rightα t ht (alld t ht))) lt).not_gt (alld t ht)
    obtain ⟨z,hzmin,hzmax⟩ := exists_between (max_lt r0e.2 r0o.2)
    have dz := Dleft z (r0e.1.trans (max_lt_iff.mp hzmin).1) hzmax
    have znot : z∉J∪A := by
      intro h; rcases Finset.mem_union.mp h with h|h
      · exact dz.ne' (Lagrange.eval_nodal_at_node (v:=id) h)
      · exact hzmax.not_ge (allβ _ h)
    have r1e := (hgap 1).1; have r1o := (hgap 1).2
    rw [hj1] at r1e r1o
    change e 1<re 1 ∧ re 1<e 2 at r1e; change e 1<ro 1 ∧ ro 1<e 2 at r1o
    apply False.elim (d.bad_left (e 2) (e 3) (e 1) z g (hJ _) (hJ _) hg znot hzmax h12.le allβ dz hdg _ _ sign)
    · rw [ev _ _ hPe]; exact mul_pos (sub_pos.mpr (max_lt_iff.mp hzmin).1)
        (mul_pos_of_neg_of_neg (sub_neg.mpr (hzmax.trans r1e.1)) (sub_neg.mpr (hzmax.trans ((h12.trans h23).trans r2e.1))))
    · rw [ev _ _ hPo]; exact mul_pos (sub_pos.mpr (max_lt_iff.mp hzmin).2)
        (mul_pos_of_neg_of_neg (sub_neg.mpr (hzmax.trans r1o.1)) (sub_neg.mpr (hzmax.trans ((h12.trans h23).trans r2o.1))))

end ForsytheKrylov.Hermitian.FiveData
