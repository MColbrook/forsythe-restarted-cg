module

public import Krylov.MixedSpectrum
import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic

noncomputable def productAt (ins : Nat → ℝ) (roots : List Expr) (y : ℝ) : ℝ :=
  (roots.map (fun r => y-r.eval ins)).prod

noncomputable def logarithmicSum (ins : Nat → ℝ) (roots : List Expr) (y : ℝ) : ℝ :=
  (roots.map (fun r => 1/(y-r.eval ins))).sum

theorem pl_eval (ins : Nat → ℝ) (roots : List Expr) (x : Expr) :
    (pl roots x).eval ins=productAt ins roots (x.eval ins) := by
  have general (rs : List Expr) (z : Expr) :
      (rs.foldl (fun t r => t*(x-r)) z).eval ins = z.eval ins*productAt ins rs (x.eval ins) := by
    induction rs generalizing z with
    | nil => simp [productAt]
    | cons b bs ih =>
      rw [List.foldl_cons,ih]
      change (z.eval ins*(x.eval ins-b.eval ins))*_ = _
      simp [productAt,mul_assoc]
  rw [pl,general]
  have unit : (1:Expr).eval ins=1 := by change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1; norm_num
  rw [unit,one_mul]

theorem ld_eval (ins : Nat → ℝ) (roots : List Expr) (x : Expr) :
    (ld roots x).eval ins=logarithmicSum ins roots (x.eval ins) := by
  have unit : (1:Expr).eval ins=1 := by change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1; norm_num
  have general (rs : List Expr) (z : Expr) :
      (rs.foldl (fun t r => t+1/(x-r)) z).eval ins = z.eval ins+logarithmicSum ins rs (x.eval ins) := by
    induction rs generalizing z with
    | nil => simp [logarithmicSum]
    | cons b bs ih =>
      rw [List.foldl_cons,ih]
      change (z.eval ins+(1:Expr).eval ins/(x.eval ins-b.eval ins))+_ = _
      simp [unit,logarithmicSum,add_assoc]
  rw [ld,general]
  have nul : (0:Expr).eval ins=0 := by change ((0:ℤ):ℝ)/((1:ℕ):ℝ)=0; norm_num
  rw [nul,zero_add]

theorem product_derivative (ins : Nat → ℝ) (roots : List Expr) {x : ℝ}
    (avoid : ∀ u ∈ roots, x ≠ u.eval ins) :
    productAt ins roots x ≠ 0 ∧
    HasDerivAt (productAt ins roots) (productAt ins roots x*logarithmicSum ins roots x) x := by
  induction roots with
  | nil =>
    have ef : productAt ins [] = fun _ : ℝ => (1:ℝ) := by funext y; simp [productAt]
    rw [ef]
    simp [logarithmicSum,hasDerivAt_const]
  | cons u us ih =>
    obtain ⟨hn,hd⟩ := ih (fun y hy => avoid y (List.mem_cons_of_mem _ hy))
    have hu : x-u.eval ins ≠ 0 := sub_ne_zero.mpr (avoid _ (by simp))
    have splitProd (y : ℝ) : productAt ins (u::us) y = (y-u.eval ins)*productAt ins us y := by simp [productAt]
    have sum : logarithmicSum ins (u::us) x=1/(x-u.eval ins)+logarithmicSum ins us x := by simp [logarithmicSum]
    refine ⟨by rw [splitProd]; exact mul_ne_zero hu hn,?_⟩
    have der := ((hasDerivAt_id' x).sub_const (u.eval ins)).mul hd
    convert der using 1
    · funext y; exact splitProd y
    · rw [splitProd,sum]; field_simp [hu] <;> ring

theorem force_root_avoid (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) :
    (∀ u ∈ p, ins 0 ≠ u.eval ins) ∧ (∀ u ∈ r, ins 0 ≠ u.eval ins) ∧
      (∀ u ∈ core, ins 0 ≠ u.eval ins) := by
  have scales : (0:ℝ)<(scale:ℝ) := by norm_num [scale]
  have base : (10:ℤ)*scale < wholeInputs[0]!.lo := by decide +kernel
  have low : (10:ℝ) < ins 0 := lt_of_mul_lt_mul_right
    ((by exact_mod_cast base : (10:ℝ)*scale<wholeInputs[0]!.lo).trans_le (hi 0 (by decide)).1) scales.le
  have wide : ∀ j : Fin 18, j ≠ 0 → wholeInputs[j.val]!.hi<(10:ℤ)*scale := by decide +kernel
  have small (j : Fin 18) (hj : j≠0) : ins j<10 := by
    have sz : j.val<wholeInputs.size := j.isLt
    exact lt_of_mul_lt_mul_right ((hi j sz).2.trans_lt
      (by exact_mod_cast wide j hj : (wholeInputs[j.val]!.hi:ℝ)<10*scale)) scales.le
  have hq : ins 1 < 10 := small 1 (by decide)
  have h2 : ins 2 < 10 := small 2 (by decide)
  have h4 : ins 4 < 10 := small 4 (by decide)
  have h5 : ins 5 < 10 := small 5 (by decide)
  have h6 : ins 6 < 10 := small 6 (by decide)
  have h7 : ins 7 < 10 := small 7 (by decide)
  have h9 : ins 9 < 10 := small 9 (by decide)
  refine ⟨?_,?_,?_⟩ <;> intro u hu
  · simp [p] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> norm_num [Expr.eval] <;> linarith
  · simp [r] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> norm_num [Expr.eval,q] <;> linarith
  · simp [core] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> change ins 0 ≠ ins _ <;> linarith

/-- Evaluation of the off-diagonal X column at a variable polynomial
argument, with all quartic parameters, the six core roots and g fixed. -/
noncomputable def forceColumn (ins : Nat → ℝ) (j : Fin 2) (y : ℝ) : ℝ :=
  let g := (h j.val).eval ins
  4*productAt ins p g*productAt ins core y*
    ((productAt ins p g/productAt ins p y-productAt ins r g/productAt ins r y)/(g-y))

@[simp] private lemma emul (ins : Nat → ℝ) (a b : Expr) : (a*b).eval ins=a.eval ins*b.eval ins := rfl
@[simp] private lemma eadd (ins : Nat → ℝ) (a b : Expr) : (a+b).eval ins=a.eval ins+b.eval ins := rfl
@[simp] private lemma esub (ins : Nat → ℝ) (a b : Expr) : (a-b).eval ins=a.eval ins-b.eval ins := rfl
@[simp] private lemma ediv (ins : Nat → ℝ) (a b : Expr) : (a/b).eval ins=a.eval ins/b.eval ins := rfl
@[simp] private lemma eneg (ins : Nat → ℝ) (a : Expr) : (-a).eval ins= -a.eval ins := rfl
@[simp] private lemma e1 (ins : Nat → ℝ) : (1:Expr).eval ins=1 := by change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1; norm_num
@[simp] private lemma e4 (ins : Nat → ℝ) : (4:Expr).eval ins=4 := by change ((4:ℤ):ℝ)/((1:ℕ):ℝ)=4; norm_num

theorem forceColumn_base (ins : Nat → ℝ) (j : Fin 2) :
    forceColumn ins j (ins 0) = (x j.val).eval ins := by
  simp [forceColumn,x,xcolumn,pl_eval]
  rfl

theorem forceColumn_derivative (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (j : Fin 2) : HasDerivAt (forceColumn ins j) ((xp j.val).eval ins) (ins 0) := by
  obtain ⟨ap,aq,ad⟩ := force_root_avoid ins hi
  obtain ⟨p0,pd⟩ := product_derivative _ _ ap
  obtain ⟨r0,rd⟩ := product_derivative _ _ aq
  obtain ⟨_,dd⟩ := product_derivative _ _ ad
  let g := (h j.val).eval ins
  have sep : g-ins 0 ≠ 0 := nodeSeparation ins hi j
  have der := (dd.const_mul (4*productAt ins p g)).mul
    ((((hasDerivAt_const (ins 0) (productAt ins p g)).div pd p0).sub
      ((hasDerivAt_const (ins 0) (productAt ins r g)).div rd r0)).div
        ((hasDerivAt_const (ins 0) g).sub (hasDerivAt_id' (ins 0))) sep)
  convert der using 1
  · funext y; rfl
  · unfold xp
    simp only [emul,eadd,ediv,esub,eneg,e1,e4,pl_eval,ld_eval,← forceColumn_base]
    change forceColumn ins j (ins 0)*(logarithmicSum ins core (ins 0)+1/(g-ins 0))+
      4*productAt ins p g*productAt ins core (ins 0)*
        (-(productAt ins p g)/productAt ins p (ins 0)*logarithmicSum ins p (ins 0)+
          productAt ins r g/productAt ins r (ins 0)*logarithmicSum ins r (ins 0))/(g-ins 0)=_
    unfold forceColumn
    simp only [Pi.div_apply,Pi.sub_apply,id_eq]
    dsimp only [g] at *
    field_simp [p0,r0,sep]
    ring

#print axioms forceColumn_derivative

/-- The signed column sum as a function of displacement from an equilibrium.
The first displacement is in a. The other two are in log absolute mass,
so that the signed external masses become c_j exp(z_j). -/
noncomputable def physicalX (ins : Nat → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  forceColumn ins 0 (ins 0+z 0)*(c 0).eval ins*Real.exp (z 1)+
  forceColumn ins 1 (ins 0+z 0)*(c 1).eval ins*Real.exp (z 2)

noncomputable def externalX (ins : Nat → ℝ) (i : Fin 2) (z : Fin 3 → ℝ) : ℝ :=
  (m i.val 0).eval ins*(c 0).eval ins*Real.exp (z 1)+
  (m i.val 1).eval ins*(c 1).eval ins*Real.exp (z 2)

noncomputable def physicalForce (ins : Nat → ℝ) (z : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if h0 : i=0 then 2*physicalX ins z
  else let hidx : Fin 2 := ⟨i.val-1,by omega⟩
       2*((externalX ins hidx z-physicalX ins z)/((h hidx.val).eval ins-(ins 0+z 0))-1)

private lemma x_at_origin (ins : Nat → ℝ) (hf : force.eval ins=0) :
    physicalX ins 0=0 := by
  simp only [physicalX,Pi.zero_apply,add_zero,forceColumn_base,Real.exp_zero,mul_one]
  change (x 0).eval ins*(c 0).eval ins + (x 1).eval ins*(c 1).eval ins=0
  have zero : (0:Expr).eval ins=0 := by change ((0:ℤ):ℝ)/((1:ℕ):ℝ)=0; norm_num
  simpa only [force,eadd,emul,zero,zero_add] using hf

private lemma external_at_origin (ins : Nat → ℝ)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) (i : Fin 2) :
    externalX ins i 0=(h i.val).eval ins-ins 0 := by
  simpa [externalX,a,Expr.eval] using cramerEquations ins hi i

theorem physicalForce_equilibrium (ins : Nat → ℝ)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) (hf : force.eval ins=0) :
    physicalForce ins 0=0 := by
  funext i
  have h0 : (h 0).eval ins-ins 0≠0 := nodeSeparation ins hi 0
  have h1 : (h 1).eval ins-ins 0≠0 := nodeSeparation ins hi 1
  fin_cases i <;> simp [physicalForce,x_at_origin ins hf,external_at_origin ins hi,h0,h1]

private lemma physicalX_derivative (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (v : Fin 3 → ℝ) :
    HasDerivAt (fun y : ℝ => physicalX ins (y • v))
      (t.eval ins*v 0+(x 0).eval ins*(c 0).eval ins*v 1+(x 1).eval ins*(c 1).eval ins*v 2) 0 := by
  have ray (i : Fin 3) : HasDerivAt (fun y : ℝ => y*v i) (v i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  have shifted := (ray 0).const_add (ins 0)
  have term (i : Fin 2) (j : Fin 3) : HasDerivAt (fun y : ℝ =>
      forceColumn ins i (ins 0+y*v 0)*(c i.val).eval ins*Real.exp (y*v j))
      ((xp i.val).eval ins*v 0*(c i.val).eval ins+(x i.val).eval ins*(c i.val).eval ins*v j) 0 := by
    have col : HasDerivAt (forceColumn ins i) ((xp i.val).eval ins) (ins 0+0*v 0) := by
      simpa using forceColumn_derivative ins hi i
    simpa [Function.comp_def,forceColumn_base,Pi.mul_def] using
      ((col.comp 0 shifted).mul_const ((c i.val).eval ins)).mul (ray j).exp
  have d := (term 0 1).add (term 1 2)
  convert d using 1
  · funext; rfl
  · have nul : (0:Expr).eval ins=0 := by change ((0:ℤ):ℝ)/((1:ℕ):ℝ)=0; norm_num
    simp only [t,eadd,emul,nul,zero_add,Fin.val_zero,Fin.val_one]
    ring

private lemma external_derivative (ins : Nat → ℝ) (i : Fin 2) (v : Fin 3 → ℝ) :
    HasDerivAt (fun y : ℝ => externalX ins i (y • v))
      ((m i.val 0).eval ins*(c 0).eval ins*v 1+(m i.val 1).eval ins*(c 1).eval ins*v 2) 0 := by
  have ray (i : Fin 3) : HasDerivAt (fun y : ℝ => y*v i) (v i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  simpa [externalX,Pi.smul_apply,smul_eq_mul,Pi.add_def] using
    (((ray 1).exp.const_mul ((m i.val 0).eval ins*(c 0).eval ins)).add
      ((ray 2).exp.const_mul ((m i.val 1).eval ins*(c 1).eval ins)))

/-- Differentiating the actual signed reduced force along any displacement
gives precisely multiplication by the matrix used in the spectral certificate. -/
theorem physicalForce_derivative (ins : Nat → ℝ)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) (hf : force.eval ins=0)
    (v : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun y : ℝ => physicalForce ins (y • v) i) ((forceMatrix ins).mulVec v i) 0 := by
  have dx := physicalX_derivative ins hi v
  have two : (2:Expr).eval ins=2 := by change ((2:ℤ):ℝ)/((1:ℕ):ℝ)=2; norm_num
  have inner (j : Fin 2) : HasDerivAt (fun y : ℝ =>
      2*((externalX ins j (y • v)-physicalX ins (y • v))/((h j.val).eval ins-(ins 0+y*v 0))-1))
      (2*((1-t.eval ins)*v 0+((m j.val 0).eval ins-(x 0).eval ins)*(c 0).eval ins*v 1+
        ((m j.val 1).eval ins-(x 1).eval ins)*(c 1).eval ins*v 2)/((h j.val).eval ins-ins 0)) 0 := by
    have sep : (h j.val).eval ins-ins 0≠0 := nodeSeparation ins hi j
    have den := (hasDerivAt_const (0:ℝ) ((h j.val).eval ins)).sub
      (((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).const_add (ins 0))
    have sep' : (h j.val).eval ins-(ins 0+0*v 0)≠0 := by simpa using sep
    have divd := (((external_derivative ins j v).sub dx).div den sep').sub_const 1
    convert divd.const_mul 2 using 1
    simp only [Pi.sub_apply,zero_smul,external_at_origin ins hi,x_at_origin ins hf,zero_mul,
      add_zero,sub_zero,one_mul,zero_sub]
    field_simp [sep]; ring
  fin_cases i
  · convert dx.const_mul 2 using 1
    · funext; rfl
    · simp [forceMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,jac,two]; ring
  · convert inner 0 using 1
    · funext; rfl
    · simp [forceMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,jac,a,Expr.eval]
      ring
  · convert inner 1 using 1
    · funext; rfl
    · simp [forceMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,jac,a,Expr.eval]
      ring

#print axioms physicalForce_equilibrium
#print axioms physicalForce_derivative

/-- The matrix in the signed certificate represents the Fréchet derivative
of the reduced nonlinear force in the ordinary three displacement coordinates. -/
theorem physicalForce_fderiv (ins : Nat → ℝ)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) (hf : force.eval ins=0) :
    DifferentiableAt ℝ (physicalForce ins) 0 ∧
    ∀ v : Fin 3 → ℝ, fderiv ℝ (physicalForce ins) 0 v = (forceMatrix ins).mulVec v := by
  have pj (i : Fin 3) : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z i) 0 :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).differentiableAt
  have col (i : Fin 2) : DifferentiableAt ℝ
      (fun z : Fin 3 → ℝ => forceColumn ins i (ins 0+z 0)) 0 := by
    have hd : DifferentiableAt ℝ (forceColumn ins i) (ins 0+(0:Fin 3→ℝ) 0) := by
      simpa using (forceColumn_derivative ins hi i).differentiableAt
    exact hd.comp 0 ((pj 0).const_add (ins 0))
  have xin : DifferentiableAt ℝ (physicalX ins) 0 :=
    (((col 0).mul_const ((c 0).eval ins)).mul (pj 1).exp).add
      (((col 1).mul_const ((c 1).eval ins)).mul (pj 2).exp)
  have exin (j : Fin 2) : DifferentiableAt ℝ (externalX ins j) 0 :=
    ((pj 1).exp.const_mul ((m j.val 0).eval ins*(c 0).eval ins)).add
      ((pj 2).exp.const_mul ((m j.val 1).eval ins*(c 1).eval ins))
  have rest (j : Fin 2) : DifferentiableAt ℝ (fun z : Fin 3 → ℝ =>
      2*((externalX ins j z-physicalX ins z)/((h j.val).eval ins-(ins 0+z 0))-1)) 0 := by
    have sep : (h j.val).eval ins-(ins 0+(0:Fin 3→ℝ) 0) ≠ 0 := by
      simpa using (show (h j.val).eval ins-ins 0≠0 from nodeSeparation ins hi j)
    have den : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => (h j.val).eval ins-(ins 0+z 0)) 0 :=
      (differentiableAt_const (c := (h j.val).eval ins)).sub ((pj 0).const_add (ins 0))
    have invden := den.inv (show (fun z : Fin 3 → ℝ => (h j.val).eval ins-(ins 0+z 0)) 0 ≠ 0 from sep)
    have ratio := ((exin j).sub xin).mul invden
    simpa only [div_eq_mul_inv,Pi.mul_def,Pi.sub_def,Pi.inv_apply,Function.comp_def] using (ratio.sub_const 1).const_mul 2
  have hd : DifferentiableAt ℝ (physicalForce ins) 0 := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact xin.const_mul 2
    · exact rest 0
    · exact rest 1
  refine ⟨hd,?_⟩
  intro v
  have ray : HasDerivAt (fun y : ℝ => y • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have actual : HasDerivAt (fun y : ℝ => physicalForce ins (y • v))
      ((forceMatrix ins).mulVec v) 0 := hasDerivAt_pi.mpr (physicalForce_derivative ins hi hf v)
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ray (zero_smul _ _).symm).unique actual

#print axioms physicalForce_fderiv

end KrylovAnalysis.Mixed
