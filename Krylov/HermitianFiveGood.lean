module
public import Krylov.HermitianFiveData
public import RestartedCG.DualRootIsolation
/-! The root in a gap with all external nodes on one side is extreme. -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian.FiveData
variable {J A : Finset ℝ}

private theorem eventually_of_both_parities
    (f : ℕ → Prop) (hE : ∀ᶠ n in atTop, f (2 * n)) (hO : ∀ᶠ n in atTop, f (2 * n + 1)) :
    ∀ᶠ n in atTop, f n := by
  obtain ⟨Nₑ, hₑ⟩ := eventually_atTop.mp hE
  obtain ⟨Nₒ, hₒ⟩ := eventually_atTop.mp hO
  refine eventually_atTop.mpr ⟨2 * max Nₑ Nₒ, fun n hn ↦ ?_⟩
  let k := n / 2
  have hIndex : n = 2 * k + n % 2 := (Nat.div_add_mod n 2).symm
  have he : Nₑ ≤ max Nₑ Nₒ := le_max_left _ _
  have ho : Nₒ ≤ max Nₑ Nₒ := le_max_right _ _
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [hm, add_zero] at hIndex
    rw [hIndex]
    exact hₑ k (by omega)
  · rw [hm] at hIndex
    rw [hIndex]
    exact hₒ k (by omega)


theorem good (d : FiveData J A) (l r : ℝ) (right : Bool) (hl : l∈J) (hr : r∈J)
    (hlr : l<r) (hcore : ∀ t∈J, t≤l ∨ r≤t)
    (hside : ∀ g∈A, if right then r<g else g<l)
    (hsign : ∀ (F : ℝ[X]), F=d.Pe ∨ F=d.Po → F.eval l*(Lagrange.nodal J id).derivative.eval l<0 ∧
      0<F.eval r*(Lagrange.nodal J id).derivative.eval r) :
    ∃ G : ℝ[X], ∀ t, Tendsto (fun k ↦ (d.K k).eval t) atTop (𝓝 (G.eval t)) := by
  let S := J∪A
  have inS (t) (ht : t∈J) : t∈S := Finset.mem_union_left _ ht
  have hgap (t) (ht : t∈S) : t≤l ∨ r≤t := by
    rcases Finset.mem_union.mp ht with ht|ht
    · exact hcore t ht
    · have h := hside t ht
      cases right
      · exact Or.inl (show t<l from h).le
      · exact Or.inr (show r<t from h).le
  have hd : A.card+1<S.card := by
    dsimp only [S]; rw [Finset.card_union_of_disjoint d.disjoint,d.card]; omega
  have hsF (F : ℝ[X]) (hF : F=d.Pe ∨ F=d.Po) : 0<F.eval l*F.eval r := by
    have hD := consecutiveNodalDerivativeSigns J l r hl hr hlr hcore
    have hi := mul_neg_of_neg_of_pos (hsign F hF).1 (hsign F hF).2
    rw [show (F.eval l*(Lagrange.nodal J id).derivative.eval l)*(F.eval r*(Lagrange.nodal J id).derivative.eval r)=
        (F.eval l*F.eval r)*((Lagrange.nodal J id).derivative.eval l*(Lagrange.nodal J id).derivative.eval r) by ring] at hi
    exact pos_of_mul_neg_left hi hD.le
  have hE t := coefficient_eval_limit (fun k ↦ (d.deg (2*k)).natDegree_eq.le) d.de.natDegree_eq.le d.even t
  have hO t := coefficient_eval_limit (fun k ↦ (d.deg (2*k+1)).natDegree_eq.le) d.do'.natDegree_eq.le d.odd t
  have hsp : ∀ᶠ k in atTop, 0<(d.P k).eval l*(d.P k).eval r := eventually_of_both_parities _
    (((hE l).mul (hE r)).eventually_const_lt (hsF d.Pe (Or.inl rfl)))
    (((hO l).mul (hO r)).eventually_const_lt (hsF d.Po (Or.inr rfl)))
  apply five_extreme_converges J A l r right d.K d.ν d.H hd hl hr hlr hgap hside d.Kdeg d.Npos d.Kne
    d.orth d.Hpos d.transport
  · filter_upwards [hsp] with k hk
    exact dualGapSignChange S l r (d.K k) (d.P k) (d.w k) (d.H k) (inS l hl) (inS r hr) hlr hgap
      (d.Hpos k) (d.Wpos k l (inS l hl)) (d.Wpos k r (inS r hr)) hk (d.primal k)
  · intro t ht
    have hn := pow_ne_zero 6 (d.nodes_ne t (inS t ht))
    have h := ((d.product_at t).div_const (t^6)).div (d.Hlim.comp (tendsto_add_atTop_nat 1)) d.hpos.ne'
    rw [d.poslevel t ht,mul_div_cancel_right₀ _ hn,div_self d.hpos.ne'] at h
    apply h.congr; intro k
    change (d.P k*d.P (k+1)).eval t/t^6/d.H (k+1)=(d.K (k+1)).eval t/(d.K k).eval t
    have heq := d.update k t (inS t ht)
    field_simp [hn,d.Kne k t (inS t ht),(d.Hpos (k+1)).ne'] at heq ⊢
    linear_combination -heq
  · intro φ hφ
    obtain ⟨ψ,θ,_,_,hψ,hθ,_,_,_,hk,_⟩ := d.cluster_shape l r hl hr hsign φ hφ
    exact ⟨ψ,θ,hθ,hψ,hk⟩

end ForsytheKrylov.Hermitian.FiveData
