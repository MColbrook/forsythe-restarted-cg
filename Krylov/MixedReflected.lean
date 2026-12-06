module

public import Krylov.MixedElevatedSigns

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic Polynomial Signed Filter
open scoped Topology BigOperators

/-- The four unreflected root locations of the phase polynomial. -/
noncomputable def phaseNodes (first : Bool) (q : ℝ) : Fin 4 → ℝ :=
  if first then ![-19/5,-17/50,3/2,11/5] else ![-23/10,-37/20,67/100,q]

/-- Evaluation of the reflected monic quartic. -/
noncomputable def reflectedPhase (first : Bool) (q x : ℝ) : ℝ :=
  ∏ j, (x+phaseNodes first q j)

theorem reflectedPhase_eval (first : Bool) (a q t : ℝ) :
    reflectedPhase first q t=
      (rootPolynomial (coords a q) (if first then p else r)).eval (-t) := by
  cases first <;> norm_num [rootPolynomial_eval,productAt,phaseNodes,reflectedPhase,
    Fin.prod_univ_succ,p,r,Quartic.q,Expr.eval,coords,source] <;> ring

theorem phaseNodes_continuous (first : Bool) (i : Fin 4) :
    Continuous (fun q => phaseNodes first q i) := by
  cases first <;> fin_cases i <;> simp [phaseNodes] <;> fun_prop

theorem reflectedPhase_continuous (first : Bool) :
    Continuous (fun z : ℝ×ℝ => reflectedPhase first z.1 z.2) := by
  exact continuous_finsetProd _ fun j _ => continuous_snd.add ((phaseNodes_continuous first j).comp continuous_fst)

theorem reflected_nodalDerivative (x : Fin 6 → ℝ) (i : Fin 6) :
    nodalDerivative (fun j => -x j) i = -nodalDerivative x i := by
  unfold nodalDerivative
  simp_rw [show ∀ j,-x i- -x j= -(x i-x j) by intro j; ring]
  rw [Finset.prod_neg]
  simp
  norm_num

/-- At the reflected quartic crossing the shift is −a, both phase
polynomials are monic, and the mass/node ratios have positive sign. -/
theorem reflectedPhase_sign (first : Bool) (a q : ℝ) (ha : aOK a) (hq : qOK q) :
    let x := fun i : Fin 6 => -branch true (chosen i) q
    Function.Injective x ∧ ∀ i, 0 < x i * ((x i-(-a))*reflectedPhase first q (x i) / nodalDerivative x i) := by
  let ins := coords a q
  let t := coreValues ins
  let B := rootPolynomial ins (if first then p else r)
  let A := rootPolynomial ins (if first then r else p)
  obtain ⟨inj,facts⟩ := quarticPhasePair a q ha hq
  have ab : (A=rootPolynomial ins p ∧ B=rootPolynomial ins r) ∨
      (A=rootPolynomial ins r ∧ B=rootPolynomial ins p) := by cases first <;> simp [A,B]
  obtain ⟨_,_,_,neg,_⟩ := facts A B ab
  have eq : (fun i : Fin 6 => -branch true (chosen i) q) = fun i => -t i :=
    funext fun i => congrArg Neg.neg (core_values a q i).symm
  rw [eq]
  refine ⟨fun i j hij => inj (neg_injective hij),?_⟩
  intro i
  change 0 < -t i*((-t i- -a)*reflectedPhase first q (-t i)/nodalDerivative (fun j => -t j) i)
  rw [reflectedPhase_eval first a q,neg_neg,reflected_nodalDerivative]
  have ratio := neg i
  change phaseMass (s:=4) t a B i/t i < 0 at ratio
  have original : t i*phaseMass (s:=4) t a B i < 0 := by
    rcases div_neg_iff.mp ratio with d|d
    · exact mul_neg_of_neg_of_pos d.2 d.1
    · exact mul_neg_of_pos_of_neg d.2 d.1
  unfold phaseMass at original
  rw [nodalDerivative_eval] at original
  change 0 < -t i * ((-t i- -a)*B.eval (t i)/ -nodalDerivative t i)
  have massEq : (-t i- -a)*B.eval (t i)/ -nodalDerivative t i =
      (t i-a)*B.eval (t i)/nodalDerivative t i := by ring
  rw [massEq,neg_mul,neg_pos]
  exact original

#print axioms reflectedPhase_sign

end KrylovAnalysis.Mixed
