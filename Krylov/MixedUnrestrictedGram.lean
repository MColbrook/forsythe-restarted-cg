module

public import Krylov.MixedAnalyticPhases

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Signed
open Polynomial ProofProject Mixed
open scoped BigOperators

/-- Signed interpolatory phases have a nonsingular moment Gram matrix
whenever the opposite polynomial is nonzero at the shift. The signs of
the individual masses are unrestricted. -/
theorem phaseGram {s : Nat} (x : Fin (s+2) → ℝ) (xi : Function.Injective x)
    (a c : ℝ) (cn : c≠0) (P Q : ℝ[X]) (pm : P.Monic) (pd : P.natDegree=s)
    (level : ∀ i,P.eval (x i)*Q.eval (x i)=c) (pa : P.eval a≠0) :
    (finiteMomentGram s x (phaseMass x a Q)).det≠0 := by
  classical
  apply gram_det_of_nondegenerate
  intro R rd null
  let ys := fun i => (x i-a)*Q.eval (x i)*R.eval (x i)
  let T := Lagrange.interpolate Finset.univ x ys
  let den := fun i => (Lagrange.nodal Finset.univ x).derivative.eval (x i)
  have delta i : den i=∏ j∈Finset.univ.erase i,(x i-x j) := by
    simpa only [den,Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C] using
      Lagrange.eval_nodal_derivative_eval_node_eq (R:=ℝ) (s:=Finset.univ) (v:=x) (Finset.mem_univ i)
  have ev i : T.eval (x i)=ys i := Lagrange.eval_interpolate_at_node ys xi.injOn (Finset.mem_univ i)
  have upper : T.natDegree ≤ s+1 := by
    have d := Lagrange.degree_interpolate_lt ys (s:=Finset.univ) xi.injOn
    by_cases tn : T=0
    · simp [tn]
    · change T.degree < _ at d
      rw [degree_eq_natDegree tn,Finset.card_univ,Fintype.card_fin] at d
      have h : T.natDegree < s+2 := by exact_mod_cast d
      omega
  have moment (S : ℝ[X]) (sd : S.natDegree < s) :
      (∑ i,(T*S).eval (x i)/den i)=0 := by
    rw [←null S sd]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,ev]
    simp only [ys,phaseMass,den]
    ring
  have td : T.natDegree≤1 := by
    by_contra! lo
    have tn : T≠0 := by rintro zero; simp [zero] at lo
    let k := s+1-T.natDegree
    have kd : k < s := by dsimp [k]; omega
    let S : ℝ[X] := X^k
    have sd : S.natDegree=k := by simp [S]
    have ne : T*S≠0 := mul_ne_zero tn (pow_ne_zero k X_ne_zero)
    have degree : (T*S).natDegree=s+1 := by
      rw [natDegree_mul tn (pow_ne_zero k X_ne_zero),sd]; dsimp [k]; omega
    have hc : ((Finset.univ : Finset (Fin (s+2))).card : WithBot Nat)=(T*S).degree+1 := by
      rw [degree_eq_natDegree ne,degree,Finset.card_univ,Fintype.card_fin]; push_cast; rfl
    have lead := Lagrange.leadingCoeff_eq_sum (s:=(Finset.univ : Finset (Fin (s+2)))) (v:=x)
      xi.injOn (P:=T*S) hc
    have lc : (T*S).leadingCoeff=0 := by
      rw [lead]
      simpa only [Lagrange.nodalWeight,Finset.prod_inv_distrib,div_eq_mul_inv,delta] using
        moment S (sd.trans_lt kd)
    exact ne (leadingCoeff_eq_zero.mp lc)
  let M := C c*(X-C a)*R
  have mdeg : M.natDegree ≤ s := by
    dsimp [M]
    have d : (C c*(X-C a)).natDegree≤1 := (natDegree_C_mul_le _ _).trans (by simp)
    exact (natDegree_mul_le.trans (Nat.add_le_add_right d _)).trans (by omega)
  have factor : M=P*T := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ xi
    · intro i
      simp only [M,eval_sub,eval_mul,eval_C,eval_X,ev,ys]
      rw [←level i]; ring
    · simp only [Fintype.card_fin]
      apply (natDegree_sub_le _ _).trans_lt
      exact max_lt (by omega) ((natDegree_mul_le.trans (Nat.add_le_add pd.le td)).trans_lt (by omega))
  have t0 : T.natDegree=0 := by
    by_cases z : T=0
    · simp [z]
    · rw [factor,natDegree_mul pm.ne_zero z,pd] at mdeg
      omega
  have va := congrArg (Polynomial.eval a) factor
  have tz : T.eval a=0 := by
    simp only [M,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,zero_mul] at va
    exact (mul_eq_zero.mp va.symm).resolve_left pa
  have zero : T=0 := by
    have E := eq_C_of_natDegree_eq_zero t0
    rw [E,eval_C] at tz
    rw [E,tz,C_0]
  rw [zero,mul_zero] at factor
  exact (mul_eq_zero.mp factor).resolve_left (mul_ne_zero (C_ne_zero.mpr cn) (X_sub_C_ne_zero a))

#print axioms phaseGram
end KrylovAnalysis.Signed
end
