module
public import Krylov.Adaptive
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Adaptive
open Finset Polynomial Filter
open scoped Topology BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem candidate_proportional (L w v : ι → ℝ) (hL : ∀ i,L i≠0)
    (hw : ∀ i,0<w i) (hv : ∀ i,0<v i) :
    candidate L w=candidate L v ↔ ∃ c : ℝ,0<c ∧ ∀ i,v i=c*w i := by
  have dw := den_pos L w hL hw
  have dv := den_pos L v hL hv
  constructor
  · intro eq
    refine ⟨denominator L w/denominator L v,div_pos dw dv,fun i => ?_⟩
    have id := congrFun eq i
    unfold candidate at id
    have hh := (div_eq_div_iff (mul_pos dw (hw i)).ne' (mul_pos dv (hv i)).ne').mp id
    have hvw := mul_left_cancel₀ (hL i) hh
    rw [div_mul_eq_mul_div,eq_div_iff dv.ne']
    linarith only [hvw]
  · rintro ⟨c,hc,eq⟩
    have h : denominator L v=denominator L w/c := by
      unfold denominator
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [eq i]
      ring
    funext i
    unfold candidate
    rw [h,eq i]
    field_simp [hc.ne']

theorem extrema (x : ι → ℝ) (hx : Function.Injective x) (hx0 : ∀ i,x i≠0)
    (α : ℝ) (hα : 0<α) (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) (h0 : ∀ i,r 0 i≠0)
    (hr : Run x α r p) (a b : ι)
    (hab : logState α (cardinal x) (r 0) a<logState α (cardinal x) (r 0) b) :
    ∃ lo hi : ℕ → ι, (∀ k i,|r k (lo k)|≤|r k i| ∧ |r k i|≤|r k (hi k)|) ∧
      Tendsto (fun k => |r k (lo k)|/|r k (hi k)|) atTop (𝓝 0) ∧
      ∃ C : ℝ,0<C ∧ ∀ k, |r (k+1) (hi (k+1))|≤C*|r k (lo k)| := by
  classical
  have exlo k := Finset.exists_min_image Finset.univ (fun i : ι => |r k i|) Finset.univ_nonempty
  have exhi k := Finset.exists_max_image Finset.univ (fun i : ι => |r k i|) Finset.univ_nonempty
  choose lo _ hl using exlo
  choose hi _ hh using exhi
  have F := exactFormula x hx hx0 α r p h0 hr
  have hpos (k : ℕ) (i : ι) : 0 < |r k i| := abs_pos.mpr ((F k).1 i)
  refine ⟨lo,hi,fun k i => ⟨hl k i (mem_univ _),hh k i (mem_univ _)⟩,?_,?_⟩
  · have branch (e f : ι) (j : ℕ) (hlim : Tendsto (fun k => |r (2*k+j) e|/|r (2*k+j) f|) atTop (𝓝 0)) :
        Tendsto (fun k => |r (2*k+j) (lo (2*k+j))|/|r (2*k+j) (hi (2*k+j))|) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => div_nonneg (abs_nonneg _) (abs_nonneg _)) _ hlim
      intro k
      exact (div_le_div_of_nonneg_right (hl _ e (mem_univ _)) (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (hpos _ f) (hh _ f (mem_univ _)))
    have he := branch a b 0 (by simpa using (relativeLimits x hx hx0 α hα r p h0 hr a b).2.1 hab)
    have ho := branch b a 1 ((relativeLimits x hx hx0 α hα r p h0 hr b a).2.2 hab)
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨K,hK⟩ := Metric.tendsto_atTop.1 he ε hε
    obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.1 ho ε hε
    refine ⟨2*max K J,fun n hn => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · simpa only [show 2*(n/2)+0=n by omega] using hK (n/2) (by omega)
    · simpa only [show 2*(n/2)+1=n by omega] using hJ (n/2) (by omega)
  · let L := cardinal x
    let c := fun ij : ι×ι => max (1/|L ij.1|) (|L ij.1|/(L ij.2)^2)
    obtain ⟨ij,_,hij⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
    have cp : 0<c ij := (one_div_pos.mpr (abs_pos.mpr (cardinal_ne_zero x hx hx0 ij.1))).trans_le (le_max_left _ _)
    refine ⟨c ij,cp,fun k => ?_⟩
    rw [(hr k).2.2.2,(F k).2]
    exact (updateBound _ _ _ α hα.le (cardinal_ne_zero x hx hx0) (F k).1 (fun _ => rfl) (hi (k+1)) (lo k)).trans
      (mul_le_mul_of_nonneg_right (hij (hi (k+1),lo k) (mem_univ _)) (abs_nonneg _))

theorem denominator_lower (L r : ι → ℝ) (α : ℝ) (hL : ∀ i,L i≠0) (hr : ∀ i,r i≠0)
    (j b : ι) (hb : ∀ i,(L b)^2≤(L i)^2) :
    (L b)^2/|r j|^(2+α)≤denominator L (powerWeight α r) := by
  have pw (i) : 0<powerWeight α r i := Real.rpow_pos_of_pos (abs_pos.mpr (hr i)) _
  exact (div_le_div_of_nonneg_right (hb j) (pw j).le).trans
    (single_le_sum (f := fun i => (L i)^2/powerWeight α r i)
      (fun i _ => div_nonneg (sq_nonneg _) (pw i).le) (mem_univ j))

end KrylovAnalysis.Adaptive
