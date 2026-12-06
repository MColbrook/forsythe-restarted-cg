module
public import Krylov.HermitianFiveExclusion
public import Krylov.HermitianFiveReflected

/-! Both orientations of the five-node variational obstruction. -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian.FiveData
variable {J A : Finset ℝ}

theorem bad_right (d : FiveData J A) (l r β z g : ℝ) (hl : l∈J) (hr : r∈J) (hg : g∈A)
    (hz : z∉J∪A) (hzβ : β<z) (hrβ : r≤β) (hA : ∀ t∈A, t≤β)
    (hDz : (Lagrange.nodal J id).eval z<0) (hDg : 0<(Lagrange.nodal J id).eval g)
    (he : d.Pe.eval z<0) (ho : d.Po.eval z<0)
    (hsign : ∀ (F : ℝ[X]), F=d.Pe ∨ F=d.Po → F.eval l*(Lagrange.nodal J id).derivative.eval l<0 ∧
      0<F.eval r*(Lagrange.nodal J id).derivative.eval r) : False := by
  have hcard : (J∪A).card=5+A.card := (Finset.card_union_of_disjoint d.disjoint).trans (by rw [d.card])
  apply d.fixed_exclusion l r g z hl hr hg hz (Or.inr (hrβ.trans_lt hzβ)) hsign
    (by rw [eval_mul]; exact mul_pos_of_neg_of_neg he ho) (div_neg_of_pos_of_neg hDg hDz)
    (mul_pos hDg (sub_pos.mpr ((hA _ hg).trans_lt hzβ)))
  exact right_variational_log J A d.P d.K d.Pe d.Po d.H d.ν 3 (A.card+1) d.h β z
    d.disjoint ⟨g,Finset.mem_union_right _ hg⟩ (by omega) (by omega) (by omega)
    hzβ hA hz hDz he ho (fun k ↦ (d.deg k).natDegree_eq.le) d.de.natDegree_eq.le d.do'.natDegree_eq.le
    d.even d.odd (d.product_at z) d.hpos d.Hpos d.Hlim d.Kdeg d.Npos d.orth d.dual d.transport
    (d.barrier_common l r β true hl hr hrβ hA hsign)

theorem bad_left (d : FiveData J A) (l r β z g : ℝ) (hl : l∈J) (hr : r∈J) (hg : g∈A)
    (hz : z∉J∪A) (hzβ : z<β) (hrβ : β≤l) (hA : ∀ t∈A, β≤t)
    (hDz : 0<(Lagrange.nodal J id).eval z) (hDg : (Lagrange.nodal J id).eval g<0)
    (he : 0<d.Pe.eval z) (ho : 0<d.Po.eval z)
    (hsign : ∀ (F : ℝ[X]), F=d.Pe ∨ F=d.Po → F.eval l*(Lagrange.nodal J id).derivative.eval l<0 ∧
      0<F.eval r*(Lagrange.nodal J id).derivative.eval r) : False := by
  apply d.fixed_exclusion l r g z hl hr hg hz (Or.inl (hzβ.trans_le hrβ)) hsign
    (by rw [eval_mul]; exact mul_pos he ho) (div_neg_of_neg_of_pos hDg hDz)
    (mul_pos_of_neg_of_neg hDg (sub_neg.mpr (hzβ.trans_le (hA _ hg))))
  exact d.left_variational β z hzβ hA hz hDz he ho (d.barrier_common l r β false hl hr hrβ hA hsign)

end ForsytheKrylov.Hermitian.FiveData
