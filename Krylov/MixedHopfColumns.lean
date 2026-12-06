module
public import Krylov.MixedHopfCriterion

/-! Differential of the reduced force in the three displacement coordinates. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.ColumnData
open Filter
open scoped Topology

structure Data where
  a : ℝ
  node : Fin 2 → ℝ
  c : Fin 2 → ℝ
  col : Fin 2 → ℝ → ℝ
  m : Fin 2 → Fin 2 → ℝ
  slope : Fin 2 → ℝ

variable (d : Data)

def xsum (z : Fin 3 → ℝ) : ℝ :=
  d.col 0 (d.a+z 0)*d.c 0*Real.exp (z 1)+d.col 1 (d.a+z 0)*d.c 1*Real.exp (z 2)
def esum (i : Fin 2) (z : Fin 3 → ℝ) : ℝ :=
  d.m i 0*d.c 0*Real.exp (z 1)+d.m i 1*d.c 1*Real.exp (z 2)
def force (z : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if h : i=0 then 2*xsum d z else
    let j : Fin 2 := ⟨i.val-1,by omega⟩
    2*((esum d j z-xsum d z)/(d.node j-(d.a+z 0))-1)
def tau := d.slope 0*d.c 0+d.slope 1*d.c 1
def jac (i j : Fin 3) : ℝ :=
  if h : i=0 then
    if j=0 then 2*tau d else
    let g : Fin 2 := ⟨j.val-1,by omega⟩
    2*d.col g d.a*d.c g
  else
    let k : Fin 2 := ⟨i.val-1,by omega⟩
    if j=0 then 2*(1-tau d)/(d.node k-d.a) else
    let g : Fin 2 := ⟨j.val-1,by omega⟩
    2*(d.m k g-d.col g d.a)*d.c g/(d.node k-d.a)

structure Regular : Prop where
  separated : ∀ i,d.node i-d.a≠0
  equilibrium : d.col 0 d.a*d.c 0+d.col 1 d.a*d.c 1=0
  amplitude : ∀ i,d.m i 0*d.c 0+d.m i 1*d.c 1=d.node i-d.a
  deriv : ∀ i, HasDerivAt (d.col i) (d.slope i) d.a

theorem xzero (rd : Regular d) : xsum d 0=0 := by simpa [xsum] using rd.equilibrium
theorem ezero (rd : Regular d) (i) : esum d i 0=d.node i-d.a := by simpa [esum] using rd.amplitude i
theorem zero (rd : Regular d) : force d 0=0 := by
  funext i; fin_cases i <;> simp [force,xzero d rd,ezero d rd,rd.separated]

private theorem xderiv (rd : Regular d) (v : Fin 3 → ℝ) :
    HasDerivAt (fun y : ℝ => xsum d (y • v))
      (tau d*v 0+d.col 0 d.a*d.c 0*v 1+d.col 1 d.a*d.c 1*v 2) 0 := by
  have ray (i : Fin 3) : HasDerivAt (fun y : ℝ => y*v i) (v i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  have shifted := (ray 0).const_add d.a
  have term (i : Fin 2) (j : Fin 3) : HasDerivAt (fun y : ℝ =>
      d.col i (d.a+y*v 0)*d.c i*Real.exp (y*v j))
      (d.slope i*v 0*d.c i+d.col i d.a*d.c i*v j) 0 := by
    have col : HasDerivAt (d.col i) (d.slope i) (d.a+0*v 0) := by simpa using rd.deriv i
    simpa [Function.comp_def,Pi.mul_def] using
      ((col.comp 0 shifted).mul_const (d.c i)).mul (ray j).exp
  convert (term 0 1).add (term 1 2) using 1
  · funext; rfl
  · unfold tau; ring

private theorem ederiv (i : Fin 2) (v : Fin 3 → ℝ) :
    HasDerivAt (fun y : ℝ => esum d i (y • v))
      (d.m i 0*d.c 0*v 1+d.m i 1*d.c 1*v 2) 0 := by
  have ray (i : Fin 3) : HasDerivAt (fun y : ℝ => y*v i) (v i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  simpa [esum,Pi.smul_apply,smul_eq_mul,Pi.add_def] using
    (((ray 1).exp.const_mul (d.m i 0*d.c 0)).add ((ray 2).exp.const_mul (d.m i 1*d.c 1)))

theorem ray (rd : Regular d) (v : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun y : ℝ => force d (y • v) i) ((show Matrix (Fin 3) (Fin 3) ℝ from jac d).mulVec v i) 0 := by
  have dx := xderiv d rd v
  have inner (j : Fin 2) : HasDerivAt (fun y : ℝ =>
      2*((esum d j (y • v)-xsum d (y • v))/(d.node j-(d.a+y*v 0))-1))
      (2*((1-tau d)*v 0+(d.m j 0-d.col 0 d.a)*d.c 0*v 1+
        (d.m j 1-d.col 1 d.a)*d.c 1*v 2)/(d.node j-d.a)) 0 := by
    have den := (hasDerivAt_const (0:ℝ) (d.node j)).sub
      (((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).const_add d.a)
    have sep : d.node j-(d.a+0*v 0)≠0 := by simpa using rd.separated j
    have divd := (((ederiv d j v).sub dx).div den sep).sub_const 1
    convert divd.const_mul 2 using 1
    simp only [Pi.sub_apply,zero_smul,ezero d rd,xzero d rd,zero_mul,add_zero,sub_zero,one_mul,zero_sub]
    field_simp [rd.separated j]; ring
  fin_cases i
  · convert dx.const_mul 2 using 1
    · funext; rfl
    · simp [jac,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring
  · convert inner 0 using 1
    · funext; rfl
    · simp [jac,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring
  · convert inner 1 using 1
    · funext; rfl
    · simp [jac,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring

theorem hasFDerivAt (rd : Regular d) (ha : DifferentiableAt ℝ (force d) 0) :
    HasFDerivAt (force d) (Matrix.toLin' (jac d)).toContinuousLinearMap 0 := by
  convert ha.hasFDerivAt using 1
  ext1 v
  have linear : HasDerivAt (fun y : ℝ => y • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have actual := hasDerivAt_pi.mpr (ray d rd v)
  exact (ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 linear (zero_smul _ _).symm).unique actual |>.symm

end KrylovAnalysis.ColumnData
