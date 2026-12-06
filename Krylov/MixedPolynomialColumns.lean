module

public import Krylov.MixedPolynomialRealization

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Polynomial
open scoped BigOperators

def scaleFactor {m} (b : Fin m → ℝ) (e : ℝ) := ∏ j,-b j/e

theorem scaleFactor_ne_zero {m} (b : Fin m → ℝ) (e : ℝ) (be : ∀ j,b j≠0) (ee : e≠0) :
    scaleFactor b e≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => div_ne_zero (neg_ne_zero.mpr (be j)) ee)

def phaseFactor (first : Bool) : Factor := if first then .P else .Q

theorem phase_original (first : Bool) (B : BoundedNodes) (v : ℝ×ℝ) (a t : ℝ) :
    reflectedPhase first v.2 (-t)=productAt (parameters B v a) (phaseFactor first).roots t := by
  cases first <;> norm_num [phaseFactor,Factor.roots,reflectedPhase,phaseNodes,Fin.prod_univ_succ,
    productAt,p,r,Quartic.q,Expr.eval,parameters,source] <;> ring

theorem core_original (B : BoundedNodes) (v : ℝ×ℝ) (a t : ℝ) :
    (∏ i : Fin 6,(-t-B true (chosen i) v))=productAt (parameters B v a) core t := by
  norm_num [Fin.prod_univ_succ,chosen,productAt,core,parameters,source,Expr.eval]
  ring

theorem normalizedPhasePolynomial {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a t : ℝ) (first : Bool) (ee : v.1≠0) (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0) :
    let b := if first then p else r
    (physicalPhase b v.1 v.2 first).eval (-t)=scaleFactor b v.1*
      polyValue (phaseFactor first) (parameters B v a) v.1 p r (fun i => Z i v) t := by
  intro b
  have nz (i) : b i≠0 := by cases first <;> first | exact np i | exact nr i
  have fact : (∏ i,(-t-b i/v.1))=scaleFactor b v.1*∏ i,(b i+v.1*t)/b i := by
    unfold scaleFactor
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp [nz i,ee] <;> ring
  rw [physicalPhase_value,fact,phase_original first B v a t]
  cases first <;> simp only [b,phaseFactor,Bool.false_eq_true,ite_false,ite_true,polyValue,centers,norms] <;> ring

theorem normalizedCorePolynomial {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a t : ℝ) (ee : v.1≠0) (nr : ∀ j,r j≠0) :
    (nodal (splitCore B Z v)).eval (-t)=scaleFactor r v.1*
      polyValue .D (parameters B v a) v.1 p r (fun i => Z i v) t := by
  have fact : (∏ i,(-t-Z i v/v.1))=scaleFactor r v.1*∏ i,(Z i v+v.1*t)/r i := by
    unfold scaleFactor
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp [nr i,ee] <;> ring
  rw [splitCore,joined_nodal,eval_mul,nodal_value,nodal_value,fact,core_original B v a t]
  simp only [polyValue,Factor.roots,centers,norms]
  ring

theorem factors_avoid_of_nonzero {m} (k : Factor) (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ)
    (t : ℝ) (nz : polyValue k ins e p r z t≠0) :
    (∀ u∈k.roots,t≠u.eval ins) ∧ ∀ j,centers p r z k j+e*t≠0 := by
  obtain ⟨old,far⟩ := mul_ne_zero_iff.mp nz
  constructor
  · intro u hu eq
    apply old
    unfold productAt
    apply List.prod_eq_zero_iff.mpr
    exact List.mem_map.mpr ⟨u,hu,sub_eq_zero.mpr eq⟩
  · intro j
    have term := Finset.prod_ne_zero_iff.mp far j (Finset.mem_univ j)
    exact (div_ne_zero_iff.mp term).1

theorem physicalPhase_logDerivative {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a t : ℝ) (first : Bool) (ee : v.1≠0) (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0)
    (nz : (physicalPhase (if first then p else r) v.1 v.2 first).eval (-t)≠0) :
    let P := physicalPhase (if first then p else r) v.1 v.2 first
    P.derivative.eval (-t)/P.eval (-t)= -logValue (phaseFactor first) (parameters B v a) v.1 p r (fun j => Z j v) t := by
  let k := phaseFactor first
  let b := if first then p else r
  let P := physicalPhase b v.1 v.2 first
  let z := fun i => Z i v
  let val := polyValue k (parameters B v a) v.1 p r z
  let ld := logValue k (parameters B v a) v.1 p r z t
  have id (y : ℝ) : P.eval (-y)=scaleFactor b v.1*val y :=
    normalizedPhasePolynomial p r B Z v a y first ee np nr
  have nz' := nz
  change P.eval (-t)≠0 at nz'
  rw [id] at nz'
  have vv : val t≠0 := (mul_ne_zero_iff.mp nz').2
  obtain ⟨old,far⟩ := factors_avoid_of_nonzero k _ _ p r z t vv
  have nn (j) : norms p r k j≠0 := by cases first <;> first | exact np j | exact nr j
  have pd := (polyValue_deriv k _ _ p r z t old nn far).2.const_mul (scaleFactor b v.1)
  have d : HasDerivAt (fun y => P.eval (-y)) (-(P.derivative.eval (-t))) t := by
    simpa [Function.comp_def] using (P.hasDerivAt (-t)).comp t (hasDerivAt_id' t).neg
  have d' : HasDerivAt (fun y => P.eval (-y)) (scaleFactor b v.1*(val t*ld)) t := by
    convert pd using 1
    funext y; exact id y
  have eq := d.unique d'
  change P.derivative.eval (-t)/P.eval (-t)= -ld
  rw [div_eq_iff nz,id]
  linarith only [eq]

#print axioms normalizedPhasePolynomial
#print axioms normalizedCorePolynomial
#print axioms physicalPhase_logDerivative
end KrylovAnalysis.Mixed.Elevation
end
