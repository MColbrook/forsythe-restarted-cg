module
public import Krylov.HermitianShadow

/-! # The retained orbit of a Hermitian minimum-residual iteration -/
@[expose] public section
noncomputable section
open Filter Set Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian.Map
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem subsequence_data {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 0 < s) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    {Q : ℝ[X]} {h : ℝ} (hdeg : Q.natDegree ≤ 2*s) (hQ0 : Q.eval 0 = 1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    {W : ι → ℝ} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (hW : Tendsto (weights y ∘ f) atTop (𝓝 W)) :
    regular s x W ∧ regular s x (T s x W) ∧ H s x W=h ∧ H s x (T s x W)=h ∧
      (∀ i, P s x W i * P s x (T s x W) i = Q.eval (x i)) ∧
      (∀ i, W i ≠ 0 → Q.eval (x i)=h) := by
  let K := closure (range (weights y))
  have hmem : W ∈ K := isClosed_closure.mem_of_tendsto hW
    (Eventually.of_forall fun n => subset_closure (mem_range_self (f n)))
  have hr := (return_regular hs hx hx0 r).2
  obtain ⟨hd,hh,htmem,_⟩ := hr W hmem
  have hd' := (hr _ htmem).1
  have hnext : Tendsto (fun n => weights y (f n+1)) atTop (𝓝 (T s x W)) := by
    apply ((T_analytic hd hh.ne').continuousAt.tendsto.comp hW).congr
    intro n; exact (actual hs hx hx0 r (f n)).2.2
  have hf' : Tendsto (fun n => f n+1) atTop atTop := (tendsto_add_atTop_nat 1).comp hf
  have he {z : ι → ℝ} {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
      (ht : Tendsto (fun n => weights y (g n)) atTop (𝓝 z)) (hz : regular s x z) : H s x z=h := by
    apply tendsto_nhds_unique ((H_analytic hz).continuousAt.tendsto.comp ht)
    exact (hH.comp hg).congr (fun n => (actual hs hx hx0 r (g n)).2.1.symm)
  have hsup := (support_of_limits hx0 (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive r.weight_step
    hQ0 hdeg hH hQ W f hf hW).1
  refine ⟨hd,hd',he hf hW hd,he hf' hnext hd',?_,fun i hi => hsup _ (Finset.mem_image.mpr
    ⟨i,Finset.mem_filter.mpr ⟨by simp,lt_of_le_of_ne (ge_of_tendsto' (tendsto_pi_nhds.mp hW i)
      (fun n => sq_nonneg _)) hi.symm⟩,rfl⟩)⟩
  intro i
  have hE {z : ι → ℝ} {g : ℕ → ℕ} (ht : Tendsto (fun n => weights y (g n)) atTop (𝓝 z))
      (hz : regular s x z) : Tendsto (fun n => (p (g n)).eval (x i)) atTop (𝓝 (P s x z i)) :=
    ((P_analytic hz i).continuousAt.tendsto.comp ht).congr (fun n => (actual hs hx hx0 r (g n)).1 i)
  apply tendsto_nhds_unique ((hE hW hd).mul (hE hnext hd'))
  have pd k : (p k*p (k+1)).natDegree ≤ 2*s := natDegree_mul_le.trans
    ((Nat.add_le_add (r.minimum k).1.2 (r.minimum _).1.2).trans_eq (by omega))
  have heval : Tendsto (fun k => (p k*p (k+1)).eval (x i)) atTop (𝓝 (Q.eval (x i))) := by
    simp_rw [(p _*p _).eval_eq_sum_range' (Nat.lt_succ_of_le (pd _)) (x i),
      Q.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (x i)]
    exact tendsto_finsetSum _ fun j _ => (hQ j).mul_const _
  simpa only [Function.comp_def,eval_mul] using heval.comp hf

def retained (x : ι → ℝ) (w : ℕ → ι → ℝ) (Q : ℝ[X]) (h : ℝ) : Finset ι :=
  Finset.univ.filter fun i => (∀ n, 0 < w n i) ∧ Q.eval (x i)^2=h^2

/-- An exact orbit on the retained finite spectral set has the same even
weight limits as the original Hermitian method. -/
theorem retained_orbit {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 0 < s) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    {Q : ℝ[X]} {h : ℝ} (hh : 0 < h) (hdeg : Q.natDegree ≤ 2*s) (hQ0 : Q.eval 0 = 1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j))) :
    let S := retained x (weights y) Q h
    let mu := fun i : S => x i
    let T' := T s mu
    ∀ b : ↥S, Nonempty {i : ↥S // i≠b} →
    ∃ (v : ℕ → ↥S → ℝ) (N : ℕ), (∀ n, v (n+1)=T' (T' (v n))) ∧
      (∀ n, (∑ i, v n i)=1 ∧ (∑ i, T' (v n) i)=1 ∧ 0 < H s mu (v n) ∧ 0 < H s mu (T' (v n)) ∧
        ∀ i, 0 < v n i ∧ 0 < T' (v n) i) ∧
      Tendsto (fun n => dist (extendWeightsByZero S (v n)) (weights y (2*(N+n)))) atTop (𝓝 0) := by
  intro S mu T' b hnonempty
  letI := hnonempty
  obtain ⟨hratio,⟨N₀,C,θ,hC,hθ,hθ1,hdec⟩,_⟩ := retained_mass hx0 r hh hQ0 hdeg hH hQ
  let idx := fun n : ℕ => 2*(N₀+n)
  let ev := fun n => weights y (idx n)
  have ht : Tendsto idx atTop atTop := (strictMono_nat_of_lt_succ (by intro n; dsimp [idx]; omega)).tendsto_atTop
  have hm n : 0 < ∑ i ∈ S, ev n i := lt_of_lt_of_le ((Finset.mem_filter.mp b.property).2.1 (idx n))
    (Finset.single_le_sum (fun j _ => sq_nonneg (y (idx n) j)) b.property)
  have hOrb n : ev (n+1)=T s x (T s x (ev n)) := by
    rw [(actual hs hx hx0 r (idx n)).2.2,(actual hs hx hx0 r (idx n+1)).2.2]
    dsimp [idx,ev]; congr 1
  have hclose : closure (range ev) ⊆ closure (range (weights y)) :=
    closure_mono (by rintro _ ⟨n,rfl⟩; exact mem_range_self _)
  obtain ⟨v,N,B,hB,hv,hpos,_,htrack⟩ := shadow_given_mass S b s x hx0 ev C θ hC hθ hθ1
    (fun n i => sq_nonneg (y (idx n) i)) (fun n => r.unit (idx n)) hOrb (fun n => ⟨hm n,(hdec n).2⟩)
    (fun n i hi => (Finset.mem_filter.mp hi).2.1 (idx n)) (fun i hi => by
      simpa only [Function.comp_def,ev,idx,Nat.add_assoc] using (hratio i hi).comp
        (show Tendsto (fun n : ℕ => N₀+n) atTop atTop by simpa [Nat.add_comm] using tendsto_add_atTop_nat N₀))
    (fun a ha => ((return_regular hs hx hx0 r).2 a (hclose ha)).2.2.2) (fun a φ hφ hL => by
      obtain ⟨hd,hd',h0,h1,hprod,hcore⟩ := subsequence_data hs hx hx0 r hdeg hQ0 hH hQ
        (ht.comp hφ.tendsto_atTop) hL
      refine ⟨hd,hd',h0 ▸ hh,h1.trans h0.symm,?_,?_⟩
      · intro i hi
        rw [hprod,h0]; exact (Finset.mem_filter.mp hi).2.2
      · intro i _ hi
        rw [hprod,hcore i hi,h0])
  exact ⟨v,N₀+N,hv,hpos,by simpa only [ev,idx,Nat.add_assoc] using htrack⟩

end ForsytheKrylov.Hermitian.Map
