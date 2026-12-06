module
public import Krylov.HermitianFiveData
public import Krylov.HermitianFiveFixedPoint

/-! Exclusion of a fully charged five-node face by a distinct test point
with nonnegative return logarithm. -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian.FiveData
variable {J A : Finset ℝ}

def barrier (β t : ℝ) (right : Bool) : Prop := if right then t≤β else β≤t

theorem barrier_common (d : FiveData J A) (l r β : ℝ) (right : Bool) (hl : l∈J) (hr : r∈J)
    (hrβ : if right then r≤β else β≤l) (hA : ∀ g∈A, barrier β g right)
    (hsign : ∀ (F : ℝ[X]), F=d.Pe ∨ F=d.Po → F.eval l*(Lagrange.nodal J id).derivative.eval l<0 ∧
      0<F.eval r*(Lagrange.nodal J id).derivative.eval r) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (R : ℝ[X]), StrictMono ψ ∧ R.natDegree≤A.card+1 ∧
      (∀ t, R.IsRoot t → barrier β t right) ∧
      tendstoPolynomialCoefficients (fun k ↦ d.K (φ (ψ k))) R ∧
      tendstoPolynomialCoefficients (fun k ↦ d.K (φ (ψ k)+1)) R := by
  obtain ⟨ψ,θ,_,_,hψ,hθ,_,_,_,hK,hK'⟩ := d.cluster_shape l r hl hr hsign φ hφ
  refine ⟨ψ,(Lagrange.nodal A id)*(X-C θ),hψ,?_,?_,hK,hK'⟩
  · exact natDegree_mul_le.trans (by simp [Lagrange.natDegree_nodal])
  · intro t ht
    by_cases ha : t∈A
    · exact hA _ ha
    have hne := Lagrange.eval_nodal_not_at_node (v:=id) (x:=t) (s:=A) (fun a ha' he ↦ ha (he ▸ ha'))
    have hEq := (mul_eq_zero.mp (show (Lagrange.nodal A id).eval t * (t-θ)=0 from by
      simpa only [IsRoot,eval_mul,eval_sub,eval_X,eval_C] using ht)).resolve_left hne
    rw [sub_eq_zero.mp hEq]
    cases right
    · exact le_trans (show β≤l from hrβ) hθ.1
    · exact le_trans hθ.2 (show r≤β from hrβ)

theorem fixed_exclusion (d : FiveData J A) (l r g z : ℝ) (hl : l∈J) (hr : r∈J)
    (hg : g∈A) (hz : z∉J∪A) (hgap : z<l ∨ r<z)
    (hsign : ∀ (F : ℝ[X]), F=d.Pe ∨ F=d.Po → F.eval l*(Lagrange.nodal J id).derivative.eval l<0 ∧
      0<F.eval r*(Lagrange.nodal J id).derivative.eval r)
    (hMpos : 0<(d.Pe*d.Po).eval z)
    (hratio : (Lagrange.nodal J id).eval g/(Lagrange.nodal J id).eval z<0)
    (hdiff : 0<(Lagrange.nodal J id).eval g*(z-g))
    (htest : ∀ᶠ k in atTop, (d.P k*d.P (k+1)).eval z≠0 ∧ (d.K k).eval z≠0 ∧ (d.K (k+1)).eval z≠0 ∧
      0≤Real.log (d.h*((d.P k*d.P (k+1)).eval z*(d.K k).eval z/(d.H (k+1)*(d.K (k+1)).eval z))/(d.Pe*d.Po).eval z)) :
    False := by
  let M := d.Pe*d.Po
  let q := fun k ↦ d.P k*d.P (k+1)
  let T := insert z J
  let V := insert g T
  have hgS : g∈J∪A := Finset.mem_union_right _ hg
  have hgJ : g∉J := fun h ↦ Finset.disjoint_left.mp d.disjoint h hg
  have hzJ : z∉J := fun h ↦ hz (Finset.mem_union_left _ h)
  have hzA : z∉A := fun h ↦ hz (Finset.mem_union_right _ h)
  have hgz : g≠z := fun e ↦ hz (e ▸ hgS)
  have mg : M.eval g<0 := by
    rw [show M.eval g= -d.h*g^6 from d.neglevel g hg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos d.hpos) (by
      rw [show 6=3*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ (d.nodes_ne _ hgS)))
  have mJ t (ht : t∈J) : M.eval t≠0 := (d.poslevel t ht).trans_ne
    (mul_ne_zero d.hpos.ne' (pow_ne_zero _ (d.nodes_ne _ (Finset.mem_union_left _ ht))))
  have hV t (ht : t∈V) : M.eval t≠0 := by
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact mg.ne
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hMpos.ne'
    · exact mJ _ ht
  have hdeg (k) : (q k-M).natDegree≤5 := by
    have hp : (q k).IsMonicOfDegree 6 := (d.deg k).mul (d.deg (k+1))
    have hm : M.IsMonicOfDegree 6 := d.de.mul d.do'
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases (show j=6 ∨ 6<j by omega) with rfl|hu
    · rw [coeff_sub,((isMonicOfDegree_iff _ _).mp hp).2,((isMonicOfDegree_iff _ _).mp hm).2,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hp.natDegree_eq ▸ hu),
        coeff_eq_zero_of_natDegree_lt (hm.natDegree_eq ▸ hu),sub_self]
  obtain ⟨C,hC,herr⟩ := d.error
  let L := fun t : ℝ ↦ (∑ j∈Finset.range 6, |t|^j)/|M.eval t|
  have hL t : 0≤L t := div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  have bound k t (ht : t∈V) : |(q k-M).eval t/M.eval t| ≤ ((∑ t∈V, L t)*C)*(d.h-d.H k) := by
    have hd := sub_nonneg.mpr (d.Hle k)
    have hE : |(q k-M).eval t| ≤ (∑ j∈Finset.range 6, |t|^j)*(C*(d.h-d.H k)) := by
      rw [(q k-M).eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg k)),Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul,abs_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left (herr k j) (pow_nonneg (abs_nonneg _) _)
    rw [abs_div]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right hE (abs_nonneg _)
      _ = L t*(C*(d.h-d.H k)) := by dsimp [L]; ring
      _ ≤ (∑ t∈V,L t)*(C*(d.h-d.H k)) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun t _ ↦ hL t) ht) (mul_nonneg hC hd)
      _ = _ := by ring
  have hqne k t (ht : t∈J∪A) : (q k).eval t ≠0 := by
    intro hz'
    have h := d.update k t ht
    rw [show (d.P k*d.P (k+1)).eval t=0 from hz',zero_mul,zero_div] at h
    exact mul_ne_zero (d.Hpos _).ne' (d.Kne _ _ ht) h
  have hξ k t (ht : t∈insert g J) : Real.log (d.h*((q k).eval t*(d.K k).eval t/
      (d.H (k+1)*(d.K (k+1)).eval t))/M.eval t)=0 := by
    have hS : t∈J∪A := (Finset.mem_insert.mp ht).elim (fun e ↦ e ▸ hgS) (Finset.mem_union_left _)
    have ht0 := pow_ne_zero 6 (d.nodes_ne _ hS)
    have hq := mul_ne_zero (hqne k t hS) (d.Kne k t hS)
    rw [d.update k t hS]
    change Real.log (d.h*((q k).eval t*(d.K k).eval t/((q k).eval t*(d.K k).eval t/t^6))/M.eval t)=0
    rw [show (q k).eval t*(d.K k).eval t/((q k).eval t*(d.K k).eval t/t^6)=t^6 by
      field_simp [ht0,hqne k t hS,d.Kne k t hS]]
    rcases Finset.mem_insert.mp ht with eq|hj
    · subst t
      rw [show M.eval g= -d.h*g^6 from d.neglevel g hg,neg_mul,div_neg,div_self (mul_ne_zero d.hpos.ne' ht0)]
      simp
    · rw [show M.eval t=d.h*t^6 from d.poslevel t hj,div_self (mul_ne_zero d.hpos.ne' ht0),Real.log_one]
  obtain ⟨φ,u,hφ,hu⟩ := d.charge
  obtain ⟨ψ,θ,U,F,hψ,hθ,hF,hW,hrec,hK,_⟩ := d.cluster_shape l r hl hr hsign φ hφ
  let G := Lagrange.nodal A id*(X-Polynomial.C θ)
  have hG : G.natDegree≤A.card+1 := natDegree_mul_le.trans (by simp [Lagrange.natDegree_nodal])
  have klim t : Tendsto (fun k ↦ (d.K ((φ ∘ ψ) k)).eval t) atTop (𝓝 (G.eval t)) :=
    coefficient_eval_limit (fun _ ↦ (d.Kdeg _).natDegree_eq.le) hG hK t
  apply five_fixed_point_exclusion J z g d.h ((∑ t∈V,L t)*C) d.H M q d.K d.card hzJ hgz hgJ
    (d.de.mul d.do') d.hpos mg hMpos mJ d.Hpos d.Hle d.Hlim
    (mul_nonneg (Finset.sum_nonneg (fun t _ ↦ hL t)) hC) hratio hdiff hdeg bound
    _ (Eventually.of_forall hξ) (htest.mono (fun _ h ↦ h.2.2.2))
    (φ ∘ ψ) (hφ.comp hψ)
  · have he : (Lagrange.nodal A id).eval g=0 := Lagrange.eval_nodal_at_node (v:=id) hg
    simpa only [G,eval_mul,he,zero_mul] using klim g
  · intro t ht
    apply Exists.intro (G.eval t); refine ⟨?_,klim t⟩
    have hA : t∉A := (Finset.mem_insert.mp ht).elim (fun e ↦ e ▸ hzA) (fun hj ↦ Finset.disjoint_left.mp d.disjoint hj)
    have hnod := Lagrange.eval_nodal_not_at_node (v:=id) (s:=A) (x:=t) (fun u hu he ↦ hA (he ▸ hu))
    have hneq : t≠θ := by
      rcases Finset.mem_insert.mp ht with rfl|hj
      · exact hgap.elim (fun h ↦ (h.trans_le hθ.1).ne) (fun h ↦ (hθ.2.trans_lt h).ne')
      · have hU : 0<U t := (tendsto_nhds_unique (hW t hj) ((hu t hj).1.comp hψ.tendsto_atTop)).symm ▸ (hu t hj).2
        have hf : F.eval t≠0 := hF.elim (fun e ↦ e ▸ (d.phase_ne t hj).1) (fun e ↦ e ▸ (d.phase_ne t hj).2)
        intro e
        have he := hrec t hj
        rw [e,sub_self,mul_zero,zero_div] at he
        exact (mul_ne_zero hU.ne' hf) (e ▸ he)
    simpa only [G,eval_mul,eval_sub,eval_X,eval_C] using mul_ne_zero hnod (sub_ne_zero.mpr hneq)
  · filter_upwards [htest] with k hk t ht
    by_cases eqz : t=z
    · subst t; exact ⟨hk.1,hk.2.1,hk.2.2.1⟩
    · have ht' : t∈J∪A := (Finset.mem_insert.mp ht).elim (fun e ↦ e ▸ hgS)
        (fun ht' ↦ Finset.mem_union_left _ ((Finset.mem_insert.mp ht').resolve_left eqz))
      exact ⟨hqne k t ht',d.Kne k t ht',d.Kne (k+1) t ht'⟩

end ForsytheKrylov.Hermitian.FiveData
