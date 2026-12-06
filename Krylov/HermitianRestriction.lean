module
public import Krylov.HermitianMinimal

/-! Restriction after the last vanishing component and increasing order of the reciprocal nodes. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι] {s : ℕ} {x : ι → ℝ}
  {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}

theorem SignedRun.zero_after (r : SignedRun s x y p) {k : ℕ} {i : ι} (hz : y k i = 0)
    (j : ℕ) (hj : k ≤ j) : y j i = 0 := by
  induction j, hj using Nat.le_induction with
  | base => exact hz
  | succ j _ ih => rw [r.step j i, ih]; simp

theorem remove_lost_and_sort (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hgrade : Fintype.card ι ≤ s+3) (r : SignedRun s x y p)
    (sorted : ∀ {n : ℕ} {z : Fin (n+1) → ℝ} {u : ℕ → Fin (n+1) → ℝ} {a : ℕ → ℝ[X]},
      StrictMono (fun i => (z i)⁻¹) → (∀ i, z i ≠ 0) → n+1 ≤ s+3 → SignedRun s z u a →
      (∀ k i, 0 < u k i^2) →
      ∃ e o, Tendsto (fun k => u (2*k)) atTop (𝓝 e) ∧ Tendsto (fun k => u (2*k+1)) atTop (𝓝 o)) :
    ∃ e o, Tendsto (fun k => y (2*k)) atTop (𝓝 e) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 o) := by
  classical
  let J := Finset.univ.filter (fun i => ∀ k, y k i ≠ 0)
  have dead (i : ι) : ∃ N, ∀ k ≥ N, i ∉ J → y k i = 0 := by
    by_cases h : i ∈ J
    · exact ⟨0, fun _ _ hh => (hh h).elim⟩
    · have hz : ∃ j, y j i = 0 := by simpa [J] using h
      obtain ⟨j,hj⟩ := hz
      exact ⟨j,fun k hk _ => r.zero_after hj k hk⟩
  choose cut hcut using dead
  let K := Finset.univ.sup cut
  have hoff (k) (i : ι) (hi : i ∉ J) : y (2*K+k) i = 0 := by
    apply hcut i _ _ hi
    have h : cut i ≤ K := Finset.le_sup (s:=Finset.univ) (f:=cut) (Finset.mem_univ i)
    omega
  have hsum (f : ι → ℝ) (hf : ∀ i ∉ J, f i = 0) :
      ∑ j : J, f j.val = ∑ i, f i := by
    rw [Finset.sum_coe_sort]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hf i hi)
  have hc : 0 < Fintype.card J := by
    by_contra! h
    letI : IsEmpty ↥J := Fintype.card_eq_zero_iff.mp (by omega)
    have hh := hsum (fun i => y (2*K+0) i^2) (fun i hi => by rw [hoff 0 i hi]; norm_num)
    simp only [Finset.univ_eq_empty,Finset.sum_empty, r.unit] at hh
    linarith
  let n := Fintype.card J - 1
  have hn : Fintype.card J = n+1 := by dsimp [n]; omega
  let rank := fun i : J => (x i.val)⁻¹
  have hinj : Function.Injective rank := inv_injective.comp (hx.comp Subtype.val_injective)
  letI : LinearOrder J := LinearOrder.lift' rank hinj
  let e := Fintype.orderIsoFinOfCardEq J hn
  let z := fun i : Fin (n+1) => x (e i).val
  let u := fun k (i : Fin (n+1)) => y (2*K+k) (e i).val
  let a := fun k => p (2*K+k)
  have un (k) : ∑ i, u k i^2 = 1 := by
    exact (e.toEquiv.sum_comp fun i => y (2*K+k) i.val^2).trans
      ((hsum (fun i => y (2*K+k) i^2) (fun i hi => by simp [hoff k i hi])).trans (r.unit _))
  have he (k) (g : ℝ[X]) : energy z (weights u k) g = energy x (weights y (2*K+k)) g := by
    unfold energy
    exact (e.toEquiv.sum_comp (fun i => y (2*K+k) i.val^2 * g.eval (x i.val)^2)).trans
      (hsum (fun i => y (2*K+k) i^2 * g.eval (x i)^2) (fun i hi => by simp [hoff k i hi]))
  have run : SignedRun s z u a := by
    refine ⟨un,fun k => ⟨(r.minimum _).1,fun g hg => ?_⟩,fun k => ?_,fun k i => ?_⟩
    · rw [he,he]; exact (r.minimum _).2 g hg
    · rw [he]; exact r.positive _
    · rw [he]; exact r.step (2*K+k) (e i).val
  have hord : StrictMono (fun i => (z i)⁻¹) := fun _ _ hij => e.strictMono hij
  have hpos (k i) : 0 < u k i^2 := sq_pos_of_ne_zero ((Finset.mem_filter.mp (e i).property).2 _)
  obtain ⟨even,odd,one,two⟩ := sorted hord (fun i => hx0 _) (by
    rw [← hn]; exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hgrade) run hpos
  let extend := fun (v : Fin (n+1) → ℝ) (i : ι) => if h : i ∈ J then v (e.symm ⟨i,h⟩) else 0
  have cont : Continuous extend := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ J <;> simp [extend,hi,continuous_apply,continuous_const]
  have lift (k) : extend (u k) = y (2*K+k) := by
    funext i
    by_cases hi : i ∈ J
    · simp [extend,hi,u]
    · simp [extend,hi,hoff k i hi]
  refine ⟨extend even,extend odd,?_,?_⟩
  · apply (tendsto_add_atTop_iff_nat K).mp
    simpa only [Function.comp_def,lift,show ∀ k, 2*(k+K)=2*K+2*k by intro k; omega] using
      cont.continuousAt.tendsto.comp one
  · apply (tendsto_add_atTop_iff_nat K).mp
    simpa only [Function.comp_def,lift,show ∀ k, 2*(k+K)+1=2*K+(2*k+1) by intro k; omega] using
      cont.continuousAt.tendsto.comp two

end ForsytheKrylov.Hermitian
