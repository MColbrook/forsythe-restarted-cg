module
public import Krylov.MixedPolynomialColumns
public import Krylov.SignedEulerField
public import Krylov.MixedHopfElevatedField

/-! Reflection and scaling of the two external force columns of the physical return. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Polynomial
open ForsytheKrylov.SignedEuler

theorem physical_node (B : BoundedNodes) (v : ℝ×ℝ) (a : ℝ) (i : Fin 2) :
    physicalExternal B v i = -(h i.val).eval (parameters B v a) := by
  fin_cases i <;> simp [physicalExternal,h,external,parameters,source,Expr.eval]

variable {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a : ℝ)

private theorem reflected_offdiag (i : Fin 2) (t : ℝ) (ee : v.1≠0) (np : ∀ j,p j≠0)
    (nr : ∀ j,r j≠0) (sep : (h i.val).eval (parameters B v a)≠t)
    (pv : (physicalPhase p v.1 v.2 true).eval (-t)≠0)
    (qv : (physicalPhase r v.1 v.2 false).eval (-t)≠0) :
    sourceX (nodal (splitCore B Z v)) (physicalPhase p v.1 v.2 true) (physicalPhase r v.1 v.2 false)
      (scaleC p r v.1) (physicalExternal B v i) (-t) =
       -spatialColumn (parameters B v a) v.1 p r (fun j => Z j v) i t := by
  let g := (h i.val).eval (parameters B v a)
  let val := fun k => polyValue k (parameters B v a) v.1 p r (fun i => Z i v)
  let sp := scaleFactor p v.1
  let sr := scaleFactor r v.1
  have sn : sp≠0 := scaleFactor_ne_zero p _ np ee
  have rn : sr≠0 := scaleFactor_ne_zero r _ nr ee
  have ph (x) : (physicalPhase p v.1 v.2 true).eval (-x)=sp*val .P x :=
    normalizedPhasePolynomial p r B Z v a x true ee np nr
  have qh (x) : (physicalPhase r v.1 v.2 false).eval (-x)=sr*val .Q x :=
    normalizedPhasePolynomial p r B Z v a x false ee np nr
  have dh (x) : (nodal (splitCore B Z v)).eval (-x)=sr*val .D x :=
    normalizedCorePolynomial p r B Z v a x ee nr
  have cc : scaleC p r v.1=sp*sr := rfl
  have negsep : -g≠ -t := fun e => sep (neg_inj.mp e)
  rw [physical_node B v a i,sourceX_offdiag _ _ _ _ _ _ (cc.symm ▸ mul_ne_zero sn rn) negsep pv qv,
    ph g,qh g,ph t,qh t,dh t,cc]
  change 4*(sp*val .P g)*(sr*val .D t)/(sp*sr)*(_-_)/(-g- -t) =
    -(4*val .P g*val .D t*((val .P g/val .P t-val .Q g/val .Q t)/(g-t)))
  rw [mul_div_mul_left _ _ sn,mul_div_mul_left _ _ rn,show -g- -t= -(g-t) by ring]
  field_simp [sn,rn]

theorem physical_spatial (i : Fin 2) (t : ℝ) (ee : v.1≠0) (np : ∀ j,p j≠0)
    (nr : ∀ j,r j≠0) (sep : (h i.val).eval (parameters B v a)≠t)
    (pv : (physicalPhase p v.1 v.2 true).eval (-t)≠0)
    (qv : (physicalPhase r v.1 v.2 false).eval (-t)≠0) :
    sourceX (nodal (splitCore B Z v)) (physicalPhase p v.1 v.2 true) (physicalPhase r v.1 v.2 false)
      (scaleC p r v.1) (physicalExternal B v i) (-t) = -normalized (X i.val) p r B Z (v,t) := by
  rw [trueColumn p r B Z v a t i]
  exact reflected_offdiag p r B Z v a i t ee np nr sep pv qv

private lemma val_sub (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (a b : Formula) :
    (a-b).value ins e p r z=a.value ins e p r z-b.value ins e p r z := rfl
private lemma val_div (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (a b : Formula) :
    (a/b).value ins e p r z=a.value ins e p r z/b.value ins e p r z := rfl
private theorem matrix_offdiag (j i : Fin 2) (neq : j≠i) :
    normalized (matrix j.val i.val) p r B Z (v,a) =
      spatialColumn (parameters B v a) v.1 p r (fun i => Z i v) i ((h j.val).eval (parameters B v a)) := by
  have ne : (j.val==i.val)=false := by simpa using (fun h' => neq (Fin.ext h') : j.val≠i.val)
  simp only [normalized,matrix,column,ne,Bool.false_eq_true,ite_false,spatialColumn,
    val_div,val_sub,Formula.value,pl_eval,polyValue]
  norm_num [Expr.eval]

private theorem matrix_diag (i : Fin 2) :
    let ins := parameters B v a
    let g := (h i.val).eval ins
    let val := fun k => polyValue k ins v.1 p r (fun i => Z i v) g
    let ld := fun k => logValue k ins v.1 p r (fun i => Z i v) g
    normalized (matrix i.val i.val) p r B Z (v,a) =4*val .P*val .D*(ld .P-ld .Q) := by
  dsimp only
  simp only [normalized,matrix,column,beq_self_eq_true,ite_true,val_sub,Formula.value,pl_eval,ld_eval,polyValue,logValue]
  norm_num [Expr.eval]

theorem physical_matrix (j i : Fin 2) (ee : v.1≠0) (np : ∀ k,p k≠0) (nr : ∀ k,r k≠0)
    (inj : Function.Injective (physicalExternal B v))
    (pv : (physicalPhase p v.1 v.2 true).eval (physicalExternal B v j)≠0)
    (qv : (physicalPhase r v.1 v.2 false).eval (physicalExternal B v j)≠0) :
    sourceX (nodal (splitCore B Z v)) (physicalPhase p v.1 v.2 true) (physicalPhase r v.1 v.2 false)
      (scaleC p r v.1) (physicalExternal B v i) (physicalExternal B v j) =
       -normalized (matrix j.val i.val) p r B Z (v,a) := by
  let hval := fun k : Fin 2 => (h k.val).eval (parameters B v a)
  have hn (k : Fin 2) : physicalExternal B v k= -hval k := physical_node B v a k
  rw [hn j] at pv qv
  by_cases eq : j=i
  · subst j
    have sn := scaleFactor_ne_zero p v.1 np ee
    have rn := scaleFactor_ne_zero r v.1 nr ee
    have cc : scaleC p r v.1=scaleFactor p v.1*scaleFactor r v.1 := rfl
    have lp := physicalPhase_logDerivative p r B Z v a (hval i) true ee np nr pv
    have lq := physicalPhase_logDerivative p r B Z v a (hval i) false ee np nr qv
    have ph := normalizedPhasePolynomial p r B Z v a (hval i) true ee np nr
    simp [phaseFactor] at lp lq ph
    rw [hn i,sourceX_diag _ _ _ _ _ (cc.symm ▸ mul_ne_zero sn rn) pv qv,lp,lq,ph,
      normalizedCorePolynomial p r B Z v a (hval i) ee nr,cc,matrix_diag p r B Z v a i]
    dsimp only [hval]
    field_simp [sn,rn] <;> ring
  · have sep : hval i≠hval j := fun e => eq (inj (by rw [hn j,hn i,e]))
    rw [hn j,matrix_offdiag p r B Z v a j i eq]
    exact reflected_offdiag p r B Z v a i (hval j) ee np nr sep pv qv

end KrylovAnalysis.Mixed.Elevation
