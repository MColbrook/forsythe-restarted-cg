module
public import Krylov.HermitianFaceOrbit
public import Krylov.HermitianFaceRealization
public import Krylov.HermitianGrade
public import Krylov.HermitianRestriction

/-! # Unrestricted two-step Hermitian GMRES and MINRES

Every limiting measure charges at least three nodes. A four-node limiting
measure excludes all persistent negative-level nodes and leaves at most four
nodes on the retained face. The exact retained orbit then satisfies the
grade bound, and its weight limits determine the original signed directions.
-/
@[expose] public section
noncomputable section
open Filter Set Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type} [Fintype ι]

theorem signed_from_even_weights {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 0 < s) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    {W : ι → ℝ} (he : Tendsto (fun k => weights y (2*k)) atTop (𝓝 W)) :
    ∃ ye yo, Tendsto (fun k => y (2*k)) atTop (𝓝 ye) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 yo) := by
  have hmem : W ∈ closure (range (weights y)) := isClosed_closure.mem_of_tendsto he
    (Eventually.of_forall fun k => subset_closure (mem_range_self (2*k)))
  obtain ⟨hd,hh,_⟩ := (Map.return_regular hs hx hx0 r).2 W hmem
  have ho : Tendsto (fun k => weights y (2*k+1)) atTop (𝓝 (Map.T s x W)) :=
    ((Map.T_analytic hd hh.ne').continuousAt.tendsto.comp he).congr (fun k => (Map.actual hs hx hx0 r (2*k)).2.2)
  have hreg (b : ℕ) : Tendsto (fun k => dist (y (2*(k+1)+b)) (y (2*k+b))) atTop (𝓝 0) := by
    have hi : StrictMono (fun k : ℕ => 2*k+b) := strictMono_nat_of_lt_succ (by intro k; omega)
    apply (r.two_step_dist.comp hi.tendsto_atTop).congr
    intro k; dsimp; congr 2; omega
  obtain ⟨ye,hye⟩ := signed_of_squared (y:=fun k => y (2*k)) (fun k => r.unit _) (by simpa using hreg 0) W
    (fun i => tendsto_pi_nhds.mp he i)
  obtain ⟨yo,hyo⟩ := signed_of_squared (y:=fun k => y (2*k+1)) (fun k => r.unit _) (hreg 1) _
    (fun i => tendsto_pi_nhds.mp ho i)
  exact ⟨ye,yo,hye,hyo⟩

theorem small_retained_parity {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 0 < s) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    {Q : ℝ[X]} {h : ℝ} (hh : 0 < h) (hdeg : Q.natDegree ≤ 2*s) (hQ0 : Q.eval 0=1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j))) :
    let S := Map.retained x (weights y) Q h
    s+1 ≤ S.card → S.card ≤ s+3 →
    ∃ ye yo, Tendsto (fun k => y (2*k)) atTop (𝓝 ye) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 yo) := by
  classical
  intro S hc1 hc2
  obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  let b' : S := ⟨b,hb⟩
  have hn : Nonempty {i : ↥S // i≠b'} := ⟨⟨⟨c,hc⟩,fun hh => hbc (congrArg Subtype.val hh).symm⟩⟩
  obtain ⟨v,N,hv,hp,htrack⟩ := Map.retained_orbit hs hx hx0 r hh hdeg hQ0 hH hQ b' hn
  let mu := fun i : S => x i
  have hm : Function.Injective mu := hx.comp Subtype.val_injective
  have hm0 (i : S) : mu i ≠ 0 := hx0 i
  obtain ⟨u,a,run,hw⟩ := Map.realize_even hs hm hm0 (by simpa using (Nat.le_succ s).trans hc1) v hv hp
  obtain ⟨ue,_,hue,_⟩ := remove_lost_and_sort hm hm0 (by simpa using hc2) run
    (fun horder ht0 hcard' rr hpos => sorted_grade_parity horder ht0 hcard' rr hpos)
  let W := fun i : S => ue i^2
  have hW : Tendsto v atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr; intro i
    exact ((tendsto_pi_nhds.mp hue i).pow 2).congr fun n => congrFun (hw n) i
  let E := extendWeightsByZero S
  have hE : Continuous E := by
    apply continuous_pi; intro i
    by_cases hi : i∈S
    · simpa only [E,extendWeightsByZero,dif_pos hi] using (continuous_apply (⟨i,hi⟩ : S) : Continuous fun v : S → ℝ => v ⟨i,hi⟩)
    · simp [E,extendWeightsByZero,hi,continuous_const]
  have he' := hE.continuousAt.tendsto.comp hW
  apply signed_from_even_weights hs hx hx0 r (W:=E W)
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbnd := htrack.add (tendsto_iff_dist_tendsto_zero.mp he')
  rw [zero_add] at hbnd
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hbnd
  change dist (weights y (2*(n+N))) (E W) ≤ dist (E (v n)) (weights y (2*(N+n))) + dist (E (v n)) (E W)
  rw [Nat.add_comm n N,dist_comm (E (v n)) (weights y (2*(N+n)))]
  exact dist_triangle _ _ _

private theorem parity_subsequence (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ (t g : ℕ → ℕ) (b : ℕ), StrictMono t ∧ StrictMono g ∧ ∀ n, f (t n)=2*g n+b := by
  suffices h : ∃ (t : ℕ → ℕ) (b : ℕ), StrictMono t ∧ ∀ n, f (t n)%2=b by
    obtain ⟨t,b,ht,hb⟩ := h
    let g := fun n => f (t n)/2
    have hg (n) : f (t n)=2*g n+b := by dsimp [g]; specialize hb n; omega
    exact ⟨t,g,b,ht,fun i j hij => by have := hf (ht hij); rw [hg i,hg j] at this; omega,hg⟩
  by_cases he : ∃ᶠ n in atTop, f n%2=0
  · obtain ⟨t,ht,hpar⟩ := extraction_of_frequently_atTop he
    exact ⟨t,0,ht,hpar⟩
  · have ho : ∃ᶠ n in atTop, f n%2=1 := ((not_frequently.mp he).mono (fun n hn => by omega)).frequently
    obtain ⟨t,ht,hpar⟩ := extraction_of_frequently_atTop ho
    exact ⟨t,1,ht,hpar⟩

/-- Nonsingular Hermitian systems of every finite dimension at restart length two. -/
theorem two_parity {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun 2 x y p) :
    ∃ ye yo, Tendsto (fun k => y (2*k)) atTop (𝓝 ye) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 yo) := by
  classical
  by_cases hmin : ∀ (seq : ℕ → ℕ) (u : ι → ℝ), StrictMono seq → Tendsto (y ∘ seq) atTop (𝓝 u) →
      (activeValues x (fun i => u i^2)).card ≤ 2+1
  · exact minimal_support_parity hx hx0 r hmin
  push_neg at hmin
  obtain ⟨seq,u,hs,hu,hu3⟩ := hmin
  obtain ⟨t,φ,b,ht,hφ,hind⟩ := parity_subsequence seq hs
  let W : ι → ℝ := fun i => u i^2
  have hpar : Tendsto (fun k => weights y (2*φ k+b)) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr; intro i
    exact (((tendsto_pi_nhds.mp hu i).comp ht.tendsto_atTop).pow 2).congr
      (fun n => by simp only [Function.comp_apply,hind,weights])
  obtain ⟨h,C,Pe,Po,hh,_,hH,_,he,ho,_,_,_,_,hQ⟩ := polynomial_limits hx hx0
    (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive r.weight_step
  let Q := Pe*Po
  have hd : Q.natDegree ≤ 2*2 := natDegree_mul_le.trans ((Nat.add_le_add he.2 ho.2).trans_eq (by omega))
  have h0 : Q.eval 0=1 := by simp [Q,he.1,ho.1]
  have h1 := strict_energy_limit (s:=2) le_rfl hx0 (fun k i => sq_nonneg (y k i)) r.unit r.minimum hH
  have hind' : Tendsto (fun k => 2*φ k+b) atTop atTop :=
    tendsto_atTop.mpr fun l => (hφ.tendsto_atTop.eventually_ge_atTop l).mono (fun n h => (show l ≤ 2*φ n+b by omega))
  have hsupport := support_of_limits hx0 (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive
    r.weight_step h0 hd hH hQ W _ hind' hpar
  have hfour : (activeValues x W).card = 2*2 := by have := hsupport.2.2 h1; change 3 < (activeValues x W).card at hu3; omega
  have hno := full_support_no_negative hx hx0 r h1 hH hQ hφ hpar hfour
  let S := Map.retained x (weights y) Q h
  have hon (i : ι) (hi : i∈S) : Q.eval (x i)=h :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hi).2.2).resolve_right
      (hno i (Finset.mem_filter.mp hi).2.1)
  have hlo : (activeValues x W) ⊆ S.image x := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,?_,?_⟩,rfl⟩
    · exact positive_at_every_step r hind' hpar i (Finset.mem_filter.mp hi).2
    · rw [show Q.eval (x i)=h from hsupport.1 _ ha]
  let R := Q-Polynomial.C h
  have hn : R ≠ 0 := by
    intro hz
    have hv := congrArg (Polynomial.eval 0) hz
    simp [R,h0] at hv
    linarith
  have hsub : S.image x ⊆ R.roots.toFinset := by
    rintro a ha; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset,mem_roots hn]; simp [IsRoot,R,hon i hi]
  have hle := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' R).trans ((natDegree_sub_le _ _).trans (max_le hd (by simp)))))
  have hge := Finset.card_le_card hlo
  rw [Finset.card_image_of_injective S hx] at hge hle
  apply small_retained_parity (s:=2) (by decide) hx hx0 r hh hd h0 hH hQ
  · change 2+1 ≤ S.card
    exact (show 2+1 ≤ (activeValues x W).card by rw [hfour]; decide).trans hge
  · change S.card ≤ 2+3
    exact hle.trans (by decide)

end ForsytheKrylov.Hermitian
