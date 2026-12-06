module
public import Krylov.HermitianFiveNodes
public import Krylov.HermitianFivePotential

/-! # Interpolation at a sixth point for the five-node obstruction -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

/-- The extra evaluation is at a point distinct from all five nodes.
Its coefficient is negative and the total coefficient of the potential
is positive. All degree-five first variations cancel exactly. -/
theorem five_test_coefficients (J : Finset ℝ) (z g : ℝ) (M : ℝ[X])
    (hJ : J.card=5) (hz : z∉J) (hgz : g≠z) (hg : g∉J)
    (hM : M.IsMonicOfDegree 6) (hMg : M.eval g<0) (hMz : 0<M.eval z)
    (hn : ∀ i∈J, M.eval i≠0) :
    let D := Lagrange.nodal J id
    let T := insert z J
    D.eval g / D.eval z < 0 → 0 < D.eval g*(z-g) →
    ∃ a : ℝ → ℝ, a g=1 ∧ a z<0 ∧ 0 < ∑ t∈insert g T, a t ∧
      ∀ F : ℝ[X], F.natDegree≤5 → (∑ t∈insert g T, a t*(F.eval t/M.eval t))=0 := by
  intro D T hratio hdiff
  let DT := Lagrange.nodal T id
  have hT : T.card=6 := by simp [T,hz,hJ]
  have hgT : g∉T := by simp [T,hgz,hg]
  have hTn (t) (ht : t∈T) : M.eval t≠0 := by
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hMz.ne'
    · exact hn _ ht
  have hrec (F : ℝ[X]) (hF : F.natDegree≤5) :
      (∑ t∈T, (Lagrange.basis T id t).eval g*F.eval t)=F.eval g := by
    have hdeg : F.degree < (T.card : WithBot ℕ) := by
      rw [hT]; exact (degree_le_of_natDegree_le hF).trans_lt (by norm_num)
    have h := congrArg (eval g) (Lagrange.eq_interpolate (v:=id) Function.injective_id.injOn hdeg)
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq,mul_comm] using h.symm
  have herase : T.erase z=J := Finset.erase_insert hz
  have hbasis : (Lagrange.basis T id z).eval g = D.eval g / D.eval z := by
    have hzT : z∈T := Finset.mem_insert_self _ _
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hzT,←Lagrange.nodal_erase_eq_nodal_div hzT,
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv,herase,eval_mul,eval_C]
    change (D.eval z)⁻¹ * D.eval g = _; ring
  let a := fun t ↦ if t=g then 1 else (Lagrange.basis T id t).eval g * M.eval t / (-M.eval g)
  have hg' : a g=1 := by simp [a]
  have haway (t) (ht : t∈T) : a t=(Lagrange.basis T id t).eval g*M.eval t/(-M.eval g) := by
    have hne : t≠g := fun e ↦ hgT (e ▸ ht)
    simp [a,hne]
  have hz' : a z<0 := by
    rw [haway z (Finset.mem_insert_self _ _),hbasis]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hratio hMz) (neg_pos.mpr hMg)
  have hd : DT.IsMonicOfDegree 6 := ⟨Lagrange.natDegree_nodal.trans hT,Lagrange.nodal_monic⟩
  have hsub : (M-DT).natDegree≤5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rcases (show k=6 ∨ 6<k by omega) with rfl|hu
    · rw [coeff_sub,((isMonicOfDegree_iff _ _).mp hM).2,((isMonicOfDegree_iff _ _).mp hd).2,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hM.natDegree_eq ▸ hu),
        coeff_eq_zero_of_natDegree_lt (hd.natDegree_eq ▸ hu),sub_self]
  have hI := hrec (M-DT) hsub
  have ht0 (t) (ht : t∈T) : DT.eval t=0 := Lagrange.eval_nodal_at_node (v:=id) ht
  have hInterp : (∑ t∈T, (Lagrange.basis T id t).eval g*M.eval t)=M.eval g-DT.eval g := by
    calc
      _ = ∑ t∈T, (Lagrange.basis T id t).eval g*(M-DT).eval t :=
        Finset.sum_congr rfl fun t ht ↦ by rw [eval_sub,ht0 t ht,sub_zero]
      _ = _ := hI.trans (eval_sub ..)
  have DTg : DT.eval g=(g-z)*D.eval g := by
    simp only [DT,T,Lagrange.nodal_insert_eq_nodal hz,eval_mul,eval_sub,eval_X,eval_C,id_eq,D]
  have htot : 0 < ∑ t∈insert g T, a t := by
    rw [Finset.sum_insert hgT,hg',Finset.sum_congr rfl haway,←Finset.sum_div,hInterp,DTg]
    have h' : 1+(M.eval g-(g-z)*D.eval g)/(-M.eval g)=(D.eval g*(z-g))/(-M.eval g) := by
      field_simp [hMg.ne]; ring
    rw [h']; exact div_pos hdiff (neg_pos.mpr hMg)
  refine ⟨a,hg',hz',htot,?_⟩
  intro F hF
  rw [Finset.sum_insert hgT,hg',one_mul]
  have hscale (t) (ht : t∈T) : a t*(F.eval t/M.eval t)=
      ((Lagrange.basis T id t).eval g*F.eval t)/(-M.eval g) := by
    rw [haway t ht]; field_simp [hMg.ne,hTn t ht]
  rw [Finset.sum_congr rfl hscale,← Finset.sum_div,hrec F hF]; ring

end ForsytheKrylov.Hermitian
