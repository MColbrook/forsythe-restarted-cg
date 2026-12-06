module
public import Krylov.MixedHopfColumns
public import Krylov.MixedElevatedColumns
public import Krylov.MixedElevatedSpectrum

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic ProofProject Filter
open scoped Topology

variable {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m) (w : (ℝ×ℝ)×ℝ)
local notation "V(" d ")" => normalized d p r B Z w
@[simp] private lemma val_add (d e : Formula) : V(d+e)=V(d)+V(e) := rfl
@[simp] private lemma val_sub (d e : Formula) : V(d-e)=V(d)-V(e) := rfl
@[simp] private lemma val_mul (d e : Formula) : V(d*e)=V(d)*V(e) := rfl
@[simp] private lemma val_div (d e : Formula) : V(d/e)=V(d)/V(e) := rfl
@[simp] private lemma val_zero : V(0)=0 := by change ((0:ℤ):ℝ)/((1:ℕ):ℝ)=0; norm_num
@[simp] private lemma val_one : V(1)=1 := by change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1; norm_num
@[simp] private lemma val_two : V(2)=2 := by change ((2:ℤ):ℝ)/((1:ℕ):ℝ)=2; norm_num
@[simp] private lemma val_four : V(4)=4 := by change ((4:ℤ):ℝ)/((1:ℕ):ℝ)=4; norm_num
@[simp] private lemma val_base (d : Expr) : V(Formula.base d)=d.eval (parameters B w.1 w.2) := rfl
@[simp] private lemma val_a : V(Formula.base Quartic.a)=w.2 := rfl
@[simp] private lemma parameter_a : Quartic.a.eval (parameters B w.1 w.2)=w.2 := rfl


theorem evalDiscriminant : V(discriminant) = V(tr)^2-4*V(determinant2) := by simp [discriminant,pow_two]
theorem evalCrossing : V(crossing) = scalarHopfFunctionalFromTheta V(tr) V(determinant2) := by
  simp [crossing,evalDiscriminant,scalarHopfFunctionalFromTheta,scalarHopfThetaDiscriminant]

def columns : ColumnData.Data where
  a := w.2
  node i := (h i.val).eval (parameters B w.1 w.2)
  c i := V(amplitude i.val)
  col i a := normalized (X i.val) p r B Z (w.1,a)
  m i j := V(matrix i.val j.val)
  slope i := V(Xprime i.val)

def ColumnGerm := ∀ j : Fin 2, AnalyticAt ℝ (normalized (X j.val) p r B Z) w ∧
  HasDerivAt (fun y => normalized (X j.val) p r B Z (w.1,y)) (V(Xprime j.val)) w.2 ∧
  AnalyticAt ℝ (normalized (amplitude j.val) p r B Z) w ∧
  ∀ i : Fin 2, AnalyticAt ℝ (normalized (matrix i.val j.val) p r B Z) w

theorem columns_jac : ColumnData.jac (columns p r B Z w) = J p r B Z w := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [ColumnData.jac,ColumnData.tau,columns,J,jacobian,partialA]

theorem columns_regular (reg : RegularCrossing p r B Z w.1 w.2) (f : V(equilibrium)=0)
    (germ : ColumnGerm p r B Z w) : ColumnData.Regular (columns p r B Z w) := by
  have ca (i : Fin 2) : V(matrix i.val 0)*V(amplitude 0)+V(matrix i.val 1)*V(amplitude 1)
      = (h i.val).eval (parameters B w.1 w.2)-w.2 := by
    have dn : V(determinant)≠0 := reg.2.1
    fin_cases i <;> simp only [Fin.val_zero,Fin.val_one,amplitude,beq_self_eq_true,ite_true,
      show ((1:ℕ)==0)=false from rfl,Bool.false_eq_true,ite_false,val_div,val_sub,val_mul,val_a,val_base,parameter_a]
      <;> field_simp [dn] <;> simp only [determinant,val_sub,val_mul] <;> ring
  exact ⟨fun i => (reg.2.2.1 i).1,by simpa [columns,equilibrium] using f,ca,fun i => (germ i).2.1⟩

/-- Joint parameter/state analyticity of the normalized, enlarged force. -/
theorem columns_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {W : E → (ℝ×ℝ)×ℝ} (hw : AnalyticAt ℝ W x) (hw₀ : W x=w)
    {z : E → Fin 3 → ℝ} (hz : ∀ j, AnalyticAt ℝ (fun t => z t j) x) (hz₀ : z x=0)
    (reg : RegularCrossing p r B Z w.1 w.2) (germ : ColumnGerm p r B Z w)
    (hn : ∀ j : Fin 2,AnalyticAt ℝ (fun w' : (ℝ×ℝ)×ℝ => (h j.val).eval (parameters B w'.1 w'.2)) w) :
    AnalyticAt ℝ (fun t => ColumnData.force (columns p r B Z (W t)) (z t)) x := by
  let D := fun t => columns p r B Z (W t)
  have base : AnalyticAt ℝ (fun t => (W t).2+z t 0) x := (analyticAt_snd.comp (f:=W) hw).add (hz 0)
  have center : ((W x).1,(W x).2+z x 0)=w := by simp [hw₀,hz₀]
  have shifted (i : Fin 2) : AnalyticAt ℝ (fun t => (D t).col i ((D t).a+z t 0)) x := by
    have an := (germ i).1
    rw [←center] at an
    exact an.comp (f:=fun t => ((W t).1,(W t).2+z t 0)) ((analyticAt_fst.comp (f:=W) hw).prod base)
  have ca (i : Fin 2) : AnalyticAt ℝ (fun t => (D t).c i) x := by
    have an := (germ i).2.2.1; rw [←hw₀] at an; exact an.comp hw
  have ma (i j : Fin 2) : AnalyticAt ℝ (fun t => (D t).m i j) x := by
    have an := (germ j).2.2.2 i; rw [←hw₀] at an; exact an.comp hw
  have na (i : Fin 2) : AnalyticAt ℝ (fun t => (D t).node i) x := by
    have an := hn i; rw [←hw₀] at an; exact an.comp hw
  have xa : AnalyticAt ℝ (fun t => ColumnData.xsum (D t) (z t)) x :=
    (((shifted 0).mul (ca 0)).mul (hz 1).rexp).add (((shifted 1).mul (ca 1)).mul (hz 2).rexp)
  have ea (i : Fin 2) : AnalyticAt ℝ (fun t => ColumnData.esum (D t) i (z t)) x :=
    (((ma i 0).mul (ca 0)).mul (hz 1).rexp).add (((ma i 1).mul (ca 1)).mul (hz 2).rexp)
  have rest (i : Fin 2) : AnalyticAt ℝ (fun t => 2*((ColumnData.esum (D t) i (z t)-ColumnData.xsum (D t) (z t))/
      ((D t).node i-((D t).a+z t 0))-1)) x := by
    have ne : (D x).node i-((D x).a+z x 0)≠0 := by simpa [D,columns,hw₀,hz₀] using (reg.2.2.1 i).1
    exact analyticAt_const.mul ((((ea i).sub xa).div ((na i).sub base) ne).sub analyticAt_const)
  apply analyticAt_pi_iff.mpr
  intro j; fin_cases j
  · exact analyticAt_const.mul xa
  · exact rest 0
  · exact rest 1

end KrylovAnalysis.Mixed.Elevation
