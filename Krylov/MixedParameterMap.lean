module

public import Krylov.MixedSmoothRoots
public import Krylov.MixedDifferentialBounds
public import Krylov.MixedResult
import all Init.Data.Array.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic Polynomial

@[simp] private theorem eval_add (v : Nat → ℝ) (a b : Expr) :
    (a+b).eval v = a.eval v + b.eval v := rfl
@[simp] private theorem eval_mul (v : Nat → ℝ) (a b : Expr) :
    (a*b).eval v = a.eval v*b.eval v := rfl
@[simp] private theorem eval_sub (v : Nat → ℝ) (a b : Expr) :
    (a-b).eval v = a.eval v - b.eval v := rfl
@[simp] private theorem eval_div (v : Nat → ℝ) (a b : Expr) :
    (a/b).eval v = a.eval v / b.eval v := rfl
@[simp] private theorem eval_ofNat (v : Nat → ℝ) (n : Nat) :
    (OfNat.ofNat n : Expr).eval v = (n:ℝ) := by
  change ((Int.ofNat n:ℤ):ℝ)/((1:ℕ):ℝ) = _
  simp

@[simp] private theorem eval_zero (v : Nat → ℝ) : (0:Expr).eval v = 0 := by
  change ((0:ℤ):ℝ)/((1:ℕ):ℝ)=0
  norm_num
@[simp] private theorem eval_one (v : Nat → ℝ) : (1:Expr).eval v = 1 := by
  change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1
  norm_num

private theorem tangent_eval (ins : Nat → ℝ) (j : Nat) :
    (rootTangent j).eval ins = fixedPoly.eval (ins j) /
      (fixedPoly.derivative.eval (ins j)*(ins j-ins 1) + fixedPoly.eval (ins j)) := by
  let u := Expr.input j
  let fixed' := (List.range 7).foldl (fun z i => z+pl (fixedRoots.take i ++ fixedRoots.drop (i+1)) u) 0
  have B : (pl fixedRoots u).eval ins = fixedPoly.eval (ins j) := by
    norm_num [pl,fixedRoots,u,Expr.eval,fixedPoly]
  have dB : fixed'.eval ins = fixedPoly.derivative.eval (ins j) := by
    norm_num [fixed',pl,fixedRoots,u,Expr.eval,fixedPoly,derivative_mul,List.range_succ]
    ring
  change ((pl fixedRoots u)/(pl fixedRoots u + (u-q)*fixed')).eval ins = _
  simp only [eval_div,eval_add,eval_mul,eval_sub,B,dB]
  rw [mul_comm,add_comm]
  rfl

noncomputable def coords (av qv : ℝ) : Nat → ℝ :=
  source av qv (fun i => branch true i qv) (fun i => branch false i qv)

def aOK (av : ℝ) := |av-MixedContract.aCenter| ≤ MixedContract.radius
def qOK (qv : ℝ) := |qv-MixedContract.qCenter| ≤ MixedContract.radius

theorem qInterior {qv : ℝ} (h : qOK qv) : Inside wholeInputs[1]! qv := by
  unfold qOK at h
  rw [abs_le] at h
  norm_num [MixedContract.qCenter,MixedContract.radius] at h
  norm_num [Inside,wholeInputs,scale]
  constructor <;> linarith

theorem contained {av qv : ℝ} (ha : aOK av) (hq : qOK qv) :
    ∀ i < wholeInputs.size, Holds wholeInputs[i]! (coords av qv i) := by
  obtain ⟨a',q'⟩ := KrylovAnalysis.parameters_real ha hq
  exact KrylovAnalysis.in_boxes a' q'
    (fun i => (branch_spec qv q' true i).1) (fun i => (branch_spec qv q' false i).1)

theorem coords_a (av qv : ℝ) (j : Nat) :
    HasDerivAt (fun y => coords y qv j) ((aSlope j).eval (coords av qv)) av := by
  by_cases h : j=0
  · subst j
    simpa [coords,source,aSlope] using (hasDerivAt_id' av)
  · simp only [coords,source,aSlope,ite_eq_right h,eval_zero]
    exact hasDerivAt_const _ _

theorem coords_q (av qv : ℝ) (hq : qOK qv) (j : Nat) :
    HasDerivAt (fun z => coords av z j) ((qSlope j).eval (coords av qv)) qv := by
  by_cases j0 : j=0
  · subst j; simpa [coords,source,qSlope] using (hasDerivAt_const qv av)
  by_cases j1 : j=1
  · subst j; simpa [coords,source,qSlope] using (hasDerivAt_id' qv)
  by_cases hj : j<18
  swap
  · have hj10 : ¬j<10 := by omega
    simpa [coords,source,j0,j1,hj10,hj,qSlope] using (hasDerivAt_const qv (0:ℝ))
  simp only [qSlope,if_neg j0,if_neg j1,if_pos hj,tangent_eval]
  by_cases j10 : j<10
  · let i : Fin 8 := ⟨j-2,by omega⟩
    simpa [coords,source,j0,j1,j10,i] using (branch_strict_deriv qv (qInterior hq) true i).hasDerivAt
  · let i : Fin 8 := ⟨j-10,by omega⟩
    simpa [coords,source,j0,j1,j10,hj,i] using (branch_strict_deriv qv (qInterior hq) false i).hasDerivAt

theorem forceMatch : checkFormula certRow force 1675 = true := by decide +kernel
theorem hopfMatch : checkFormula certRow hopf 1989 = true := by decide +kernel

private theorem center_choice (pos : Bool) (i : Fin 8) :
    Holds (boxAt centerInputs pos i) (branch pos i MixedContract.qCenter) := by
  have qc : Holds centerInputs[1]! MixedContract.qCenter := by
    norm_num [Holds,centerInputs,scale,MixedContract.qCenter]
  have qw : Holds wholeInputs[1]! MixedContract.qCenter := by
    norm_num [Holds,wholeInputs,scale,MixedContract.qCenter]
  have both : ∀ (p : Bool) (j : Fin 8),
      (boxAt wholeInputs p j).lo ≤ (boxAt centerInputs p j).lo ∧
      (boxAt centerInputs p j).hi ≤ (boxAt wholeInputs p j).hi := by decide +kernel
  obtain ⟨u,ub,ue⟩ := center_roots _ qc (bracketIndex pos i)
  have h₁ : Holds (boxAt centerInputs pos i) u := ub
  have uw : Holds (boxAt wholeInputs pos i) u :=
    ⟨(by exact_mod_cast (both pos i).1 : ((boxAt wholeInputs pos i).lo:ℝ) ≤ (boxAt centerInputs pos i).lo).trans h₁.1,
      h₁.2.trans (by exact_mod_cast (both pos i).2)⟩
  have root : Mixed.phaseProduct u MixedContract.qCenter = level pos := by
    cases pos <;> simpa [level,bracketIndex,i.isLt] using ue
  rw [← branch_unique _ qw pos i u uw root]
  exact ub

theorem center_contained :
    ∀ j < centerInputs.size, Holds centerInputs[j]! (coords MixedContract.aCenter MixedContract.qCenter j) := by
  intro j hj
  change j < 18 at hj
  by_cases j0 : j=0
  · subst j; norm_num [coords,source,Holds,centerInputs,scale,MixedContract.aCenter]
  by_cases j1 : j=1
  · subst j; norm_num [coords,source,Holds,centerInputs,scale,MixedContract.qCenter]
  by_cases j10 : j<10
  · let i : Fin 8 := ⟨j-2,by omega⟩
    have h2 : j-2+2=j := by omega
    simpa [coords,source,j0,j1,j10,boxAt,bracketIndex,i,h2] using center_choice true i
  · let i : Fin 8 := ⟨j-10,by omega⟩
    have h2 : 8+(j-10)+2=j := by omega
    simpa [coords,source,j0,j1,j10,hj,boxAt,bracketIndex,i,h2] using center_choice false i

noncomputable def gcoord (i : Fin 2) (a q : ℝ) : ℝ :=
  (if i.val=0 then a else q) - (centerDrift i.val).eval (coords a q)

private noncomputable def base (i j : Nat) : ℝ := (pre i j).eval (fun _ => 0)

private theorem pre_eval (ins : Nat → ℝ) (i j : Nat) : (pre i j).eval ins = base i j := by
  unfold pre base
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [pre,hi,hj,Expr.eval]

private theorem drift_eval (ins : Nat → ℝ) (i : Nat) : (centerDrift i).eval ins =
    base i 0*force.eval ins + base i 1*hopf.eval ins := by
  simp [centerDrift,pre_eval]

private theorem defect_eval (ins : Nat → ℝ) (i j : Nat) : (rowDefect i j).eval ins =
    (if i=j then (1:ℝ) else 0) -
    (base i 0*((force.tangent (if j=0 then aSlope else qSlope)).eval ins) +
     base i 1*((hopf.tangent (if j=0 then aSlope else qSlope)).eval ins)) := by
  by_cases j0 : j=0
  · subst j; by_cases hi : i=0 <;> simp [rowDefect,hi,pre_eval]
  · by_cases ij : i=j <;> simp [rowDefect,ij,j0,pre_eval]

theorem component_a (i : Fin 2) (av qv : ℝ) (ha : aOK av) (hq : qOK qv) :
    HasDerivAt (fun z => gcoord i z qv) ((rowDefect i.val 0).eval (coords av qv)) av := by
  have hin := contained ha hq
  have df := Expr.hasDerivAt force (fun z => coords z qv) av aSlope (coords_a av qv)
    (match_regular _ hin _ _ (by decide) forceMatch)
  have dh := Expr.hasDerivAt hopf (fun z => coords z qv) av aSlope (coords_a av qv)
    (match_regular _ hin _ _ (by decide) hopfMatch)
  have dy := (df.const_mul (base i.val 0)).add (dh.const_mul (base i.val 1))
  by_cases h0 : i.val=0
  · simpa [gcoord,drift_eval,defect_eval,h0,id,Pi.add_def,Pi.sub_def] using (hasDerivAt_id av).sub dy
  · simpa [gcoord,drift_eval,defect_eval,h0,id,Pi.add_def,Pi.sub_def] using (hasDerivAt_const av qv).sub dy

theorem component_q (i : Fin 2) (av qv : ℝ) (ha : aOK av) (hq : qOK qv) :
    HasDerivAt (fun z => gcoord i av z) ((rowDefect i.val 1).eval (coords av qv)) qv := by
  have hin := contained ha hq
  have df := Expr.hasDerivAt force (fun z => coords av z) qv qSlope (coords_q av qv hq)
    (match_regular _ hin _ _ (by decide) forceMatch)
  have dh := Expr.hasDerivAt hopf (fun z => coords av z) qv qSlope (coords_q av qv hq)
    (match_regular _ hin _ _ (by decide) hopfMatch)
  have dy := (df.const_mul (base i.val 0)).add (dh.const_mul (base i.val 1))
  fin_cases i
  · simpa [gcoord,drift_eval,defect_eval,id,Pi.add_def,Pi.sub_def] using (hasDerivAt_const qv av).sub dy
  · simpa [gcoord,drift_eval,defect_eval,id,Pi.add_def,Pi.sub_def] using (hasDerivAt_id qv).sub dy

end KrylovAnalysis.Mixed
