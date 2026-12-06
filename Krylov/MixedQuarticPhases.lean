module

public import Krylov.MixedForce
public import Krylov.MixedPhases
public import Krylov.MixedTransverse
import all Init.Data.List.Basic
import all Init.Data.Array.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic Polynomial Signed
open scoped BigOperators

noncomputable def rootPolynomial (ins : Nat → ℝ) (rs : List Expr) : ℝ[X] :=
  (rs.map (fun r => X-C (r.eval ins))).prod

theorem rootPolynomial_eval (ins : Nat → ℝ) (rs : List Expr) (t : ℝ) :
    (rootPolynomial ins rs).eval t=productAt ins rs t := by
  induction rs with
  | nil => simp [rootPolynomial,productAt]
  | cons r rs ih =>
    simpa [rootPolynomial,productAt] using congrArg (fun v => (t-r.eval ins)*v) ih

theorem rootPolynomial_monic (ins : Nat → ℝ) (rs : List Expr) :
    (rootPolynomial ins rs).Monic ∧ (rootPolynomial ins rs).natDegree=rs.length := by
  induction rs with
  | nil => simp [rootPolynomial]
  | cons r rs ih =>
    rw [show rootPolynomial ins (r::rs) = (X-C (r.eval ins))*rootPolynomial ins rs by simp [rootPolynomial]]
    refine ⟨(monic_X_sub_C _).mul ih.1,?_⟩
    rw [natDegree_mul (monic_X_sub_C _).ne_zero ih.1.ne_zero,natDegree_X_sub_C,ih.2,List.length_cons]
    omega

noncomputable def coreValues (ins : Nat → ℝ) : Fin 6 → ℝ := ![ins 2,ins 4,ins 5,ins 6,ins 7,ins 9]

def chosen : Fin 6 → Fin 8 := ![0,2,3,4,5,7]

lemma core_values (a q : ℝ) (i : Fin 6) : coreValues (coords a q) i = branch true (chosen i) q := by
  fin_cases i <;> rfl

lemma phase_product (ins : Nat → ℝ) (t : ℝ) :
    (rootPolynomial ins p).eval t*(rootPolynomial ins r).eval t=Quartic.phaseProduct t (ins 1) := by
  norm_num [rootPolynomial_eval,productAt,p,r,q,Expr.eval,Quartic.phaseProduct]
  ring

private lemma denominator (ins : Nat → ℝ) (i : Fin 6) :
    (Lagrange.nodal Finset.univ (coreValues ins)).derivative.eval (coreValues ins i) =
    productAt ins (core.take i.val++core.drop (i.val+1)) (coreValues ins i) := by
  fin_cases i <;>
    simp [Lagrange.nodal,Fin.prod_univ_succ,coreValues,core,productAt,derivative_mul,Expr.eval] <;> ring

private lemma sign_formula (ins : Nat → ℝ) (rs : List Expr) (i : Fin 6) :
    (signedCore i.val rs).eval ins =
      coreValues ins i * phaseMass (s:=4) (coreValues ins) (ins 0) (rootPolynomial ins rs) i := by
  have choose : core[i.val]!.eval ins = coreValues ins i := by fin_cases i <;> rfl
  have addmul (u v : Expr) : (u*v).eval ins=u.eval ins*v.eval ins := rfl
  have sub (u v : Expr) : (u-v).eval ins=u.eval ins-v.eval ins := rfl
  have div (u v : Expr) : (u/v).eval ins=u.eval ins/v.eval ins := rfl
  simp only [signedCore,addmul,sub,div,pl_eval,choose,phaseMass,rootPolynomial_eval]
  rw [← denominator ins i]
  rfl

/-- Over the whole parameter square the six-node signed phases are
actual monic two-cycles, with invertible Gram forms on the cubics. -/
theorem quarticPhasePair (a q : ℝ) (ha : aOK a) (hq : qOK q) :
    let ins := coords a q
    let ξ := coreValues ins
    let P := rootPolynomial ins p
    let Q := rootPolynomial ins r
    Function.Injective ξ ∧ ∀ A B : ℝ[X], (A=P ∧ B=Q) ∨ (A=Q ∧ B=P) →
      let μ := phaseMass (s:=4) ξ a B
      A.Monic ∧ A.natDegree=4 ∧ (∑ i, μ i)=1 ∧ (∀ i, μ i/ξ i<0) ∧
      (∀ v : ℝ[X], v.natDegree<4 → (∑ i, μ i*A.eval (ξ i)*v.eval (ξ i))=0) ∧
      (∑ i, μ i*(A.eval (ξ i))^2)=1 ∧ update μ (fun i => A.eval (ξ i))=phaseMass ξ a A ∧
      (∀ R : ℝ[X], R.natDegree<4 →
        (∀ v : ℝ[X], v.natDegree<4 → (∑ i, μ i*R.eval (ξ i)*v.eval (ξ i))=0) → R=0) := by
  let ins := coords a q
  let ξ := coreValues ins
  have hb := inside_holds (qInterior hq)
  have sorted : StrictMono (fun i => branch true i q) := by
    intro i j hij
    have gap : ((boxAt wholeInputs true i).hi:ℝ) < (boxAt wholeInputs true j).lo := by
      exact_mod_cast wholeOrdered true i j hij
    exact lt_of_mul_lt_mul_right ((branch_spec _ hb true i).1.2.trans_lt
      (gap.trans_le (branch_spec _ hb true j).1.1)) (by norm_num [scale])
  have select : StrictMono chosen := by decide +kernel
  have inj : Function.Injective ξ := by
    intro i j eq
    rw [show ξ i = branch true (chosen i) q from core_values a q i,
        show ξ j = branch true (chosen j) q from core_values a q j] at eq
    exact select.injective (sorted.injective eq)
  have both (rs : List Expr) (rh : rs=p ∨ rs=r) : (rootPolynomial ins rs).Monic ∧
      (rootPolynomial ins rs).natDegree=4 := by
    rcases rh with rfl|rfl <;> exact rootPolynomial_monic ins _
  have phase (i : Fin 6) : (rootPolynomial ins p).eval (ξ i)*(rootPolynomial ins r).eval (ξ i)=1 := by
    rw [phase_product,show ξ i=branch true (chosen i) q from core_values a q i]
    exact (branch_spec q hb true (chosen i)).2
  obtain ⟨_,_,_,_,_,_,_,_,signs,_⟩ := KrylovAnalysis.quarticValues _ (contained ha hq)
  have negative (rs : List Expr) (rh : rs=p ∨ rs=r) (i : Fin 6) :
      ξ i*phaseMass (s:=4) ξ a (rootPolynomial ins rs) i<0 := by
    change coreValues ins i*phaseMass (s:=4) (coreValues ins) (ins 0) (rootPolynomial ins rs) i<0
    rw [← sign_formula]
    rcases rh with rfl|rfl
    · exact (signs i).1
    · exact (signs i).2
  have nz (i : Fin 6) : ξ i≠0 := by
    intro hz
    have hn := negative p (Or.inl rfl) i
    rw [hz,zero_mul] at hn
    exact lt_irrefl _ hn
  refine ⟨inj,?_⟩
  intro A B ab
  have facts : A.Monic ∧ A.natDegree=4 ∧ B.Monic ∧ B.natDegree=4 ∧
      (∀ i, A.eval (ξ i)*B.eval (ξ i)=1) ∧ (∀ i, ξ i*phaseMass (s:=4) ξ a B i<0) := by
    rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(both _ (Or.inl rfl)).1,(both _ (Or.inl rfl)).2,(both _ (Or.inr rfl)).1,
        (both _ (Or.inr rfl)).2,phase,negative _ (Or.inr rfl)⟩
    · exact ⟨(both _ (Or.inr rfl)).1,(both _ (Or.inr rfl)).2,(both _ (Or.inl rfl)).1,
        (both _ (Or.inl rfl)).2,fun i => (mul_comm _ _).trans (phase i),negative _ (Or.inl rfl)⟩
  obtain ⟨am,ad,bm,bd,lev,sg⟩ := facts
  have neg (i : Fin 6) : phaseMass (s:=4) ξ a B i/ξ i < 0 := by
    rw [div_eq_mul_inv]
    rcases mul_neg_iff.mp (sg i) with h|h
    · exact mul_neg_of_neg_of_pos h.2 (inv_pos.mpr h.1)
    · exact mul_neg_of_pos_of_neg h.2 (inv_lt_zero.mpr h.1)
  have orth := phaseMass_orthogonal ξ inj a 1 A B lev
  obtain ⟨nrm,cy⟩ := phaseMass_cycle ξ inj a 1 one_ne_zero A B am ad lev
  refine ⟨am,ad,phaseMass_sum ξ inj a B bm bd,neg,orth,nrm,cy,?_⟩
  intro R rd kernel
  exact gram_nondegenerate (Or.inr neg) nz inj A am (by rw [ad]; decide)
    (by simpa [ad] using orth) R (by simpa [ad] using rd) (by simpa [ad] using kernel)

#print axioms quarticPhasePair

end KrylovAnalysis.Mixed
