module
public import Krylov.HermitianDual
public import Krylov.HermitianTangent
public import ProofProject.GeneralSquaredWeightFirstJet
public import ProofProject.RestartFourFixedSheetReturn

/-! # The analytic Hermitian minimum-residual map

Reflection in the reciprocal nodes turns an admissible residual polynomial
into the canonical monic polynomial for the weights `x^(2*s) * w`.
This gives a single analytic model for the minimiser, valid also on a face
whenever the moment Gram matrix is invertible.
-/
@[expose] public section
noncomputable section
open Polynomial ProofProject Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian.Map
variable {ι : Type*} [Fintype ι]

def tilt (s : ℕ) (x w : ι → ℝ) : ι → ℝ := fun i => (x i^s)^2 * w i
def coeff (s : ℕ) (x w : ι → ℝ) := generalMonicCoefficients s (fun i => (x i)⁻¹) (tilt s x w)
def B (s : ℕ) (x : ι → ℝ) (i : ι) (j : Fin s) := x i^s * (x i)⁻¹^j.val
def evalL (s : ℕ) (x : ι → ℝ) (i : ι) : (Fin s → ℝ) →L[ℝ] ℝ :=
  ∑ j, (B s x i j) • ContinuousLinearMap.proj (R:=ℝ) j

theorem evalL_apply (s : ℕ) (x : ι → ℝ) (i : ι) (a : Fin s → ℝ) :
    evalL s x i a = ∑ j, a j * B s x i j := by
  simp [evalL,ContinuousLinearMap.sum_apply,mul_comm]

def P (s : ℕ) (x w : ι → ℝ) (i : ι) : ℝ := 1 + evalL s x i (coeff s x w)
def H (s : ℕ) (x w : ι → ℝ) : ℝ := ∑ i, w i * P s x w i ^ 2
def T (s : ℕ) (x w : ι → ℝ) (i : ι) : ℝ := w i * P s x w i^2 / H s x w
def regular (s : ℕ) (x w : ι → ℝ) : Prop :=
  (finiteMomentGram s (fun i => (x i)⁻¹) (tilt s x w)).det ≠ 0

theorem eval_monic {s : ℕ} {x : ι → ℝ} (hx0 : ∀ i, x i≠0) (w : ι → ℝ) (i : ι) :
    P s x w i=x i^s*(canonicalMonicPolynomial s (fun k => (x k)⁻¹) (tilt s x w)).eval (x i)⁻¹ := by
  rw [P,evalL_apply,canonicalMonicPolynomial_eval]
  unfold generalMonicEval lowerPolynomialEval
  rw [mul_add,←mul_pow,mul_inv_cancel₀ (hx0 i),one_pow,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by dsimp [coeff,B]; ring

theorem eval_eq_minimizer {s : ℕ} {x w : ι → ℝ} {p : ℝ[X]}
    (hs : 0 < s) (hx0 : ∀ i, x i≠0) (hd : regular s x w) (hm : minimizes s x w p) (i : ι) :
    P s x w i=p.eval (x i) := by
  have horth (j : Fin s) : ∑ k, tilt s x w k * (reflect s p).eval (x k)⁻¹ * (x k)⁻¹ ^ j.val = 0 := by
    have h := reciprocal_orthogonality hx0 hm (X^j.val) (by simpa using j.isLt)
    simpa only [eval_pow,eval_X,tilt,pow_mul,show 2*s=s*2 by omega] using h
  have hm' := eq_canonicalMonicPolynomial_of_monic_orthogonal hs hd
    (p:=reflect s p) ⟨(reflected_monic hm.1).2,(reflected_monic hm.1).1⟩ horth
  rw [eval_monic hx0,←hm',mul_comm,reflected_eval hm.1.2 (hx0 i)]

theorem normal (s : ℕ) (x w : ι → ℝ) (hx0 : ∀ i, x i≠0) (hd : regular s x w) (j : Fin s) :
    Tangent.moment (B s x) w (P s x w) j = 0 := by
  let z := fun i => (x i)⁻¹
  have hh := generalMonicCoefficients_orthogonal s z (tilt s x w) hd j
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hh
  rw [eval_monic hx0,canonicalMonicPolynomial_eval]
  dsimp [B,tilt,z]
  ring

theorem gram (s : ℕ) (x w : ι → ℝ) (hd : regular s x w) : Function.Injective
    (fun a : Fin s → ℝ => fun j => Tangent.moment (B s x) w (fun i => ∑ l, a l*B s x i l) j) := by
  let M := finiteMomentGram s (fun i => (x i)⁻¹) (tilt s x w)
  have heq (a : Fin s → ℝ) (j : Fin s) : Tangent.moment (B s x) w (fun i => ∑ l, a l*B s x i l) j=M.mulVec a j := by
    rw [show M = _ from rfl,finiteMomentGram_mulVec]
    apply Finset.sum_congr rfl
    intro i _
    simp only [tilt,B,lowerPolynomialEval,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  intro a b h
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  rw [Matrix.mulVec_sub,sub_eq_zero]
  funext j
  exact (heq a j).symm.trans ((congrFun h j).trans (heq b j))

theorem tilt_analytic (s : ℕ) (x w : ι → ℝ) : AnalyticAt ℝ (tilt s x) w := by
  apply AnalyticAt.pi
  intro i
  exact analyticAt_const.mul ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt w)

theorem regular_near {s : ℕ} {x w : ι → ℝ} (hd : regular s x w) : ∀ᶠ v in 𝓝 w, regular s x v :=
  ((analyticAt_finiteMomentGram_det s (fun i => (x i)⁻¹) (tilt s x w)).comp (tilt_analytic s x w)).continuousAt.eventually_ne hd

theorem coeff_analytic {s : ℕ} {x w : ι → ℝ} (hd : regular s x w) : AnalyticAt ℝ (coeff s x) w :=
  (analyticAt_generalMonicCoefficients s (fun i => (x i)⁻¹) hd).comp (tilt_analytic s x w)

theorem P_analytic {s : ℕ} {x w : ι → ℝ} (hd : regular s x w) (i : ι) :
    AnalyticAt ℝ (fun v => P s x v i) w :=
  analyticAt_const.add (((evalL s x i).analyticAt _).comp (coeff_analytic hd))

theorem H_analytic {s : ℕ} {x w : ι → ℝ} (hd : regular s x w) : AnalyticAt ℝ (H s x) w :=
  Finset.univ.analyticAt_fun_sum fun i _ => ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt w).mul
    ((P_analytic hd i).pow 2)

theorem T_analytic {s : ℕ} {x w : ι → ℝ} (hd : regular s x w) (hh : H s x w ≠ 0) :
    AnalyticAt ℝ (T s x) w := by
  apply AnalyticAt.pi
  intro i
  exact (((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt w).mul ((P_analytic hd i).pow 2)).div
    (H_analytic hd) hh

theorem T_sum {s : ℕ} {x w : ι → ℝ} (hh : H s x w ≠ 0) : (∑ i,T s x w i)=1 := by
  simp only [T,←Finset.sum_div]
  exact div_self hh


set_option backward.isDefEq.respectTransparency false in
/-- The three quantities in the restart update are differentiated along
a weight variation. The derivative of the normal equations supplies the
moment equation in `Tangent.StepJet`. -/
def jet {s : ℕ} {x w : ι → ℝ} (hx0 : ∀ i, x i≠0) (hd : regular s x w) (hh : H s x w ≠ 0) :
    Tangent.StepJet (B s x) w (P s x w) (H s x w) := by
  let D := fderiv ℝ (coeff s x) w
  let Dp (d : ι → ℝ) (i : ι) := evalL s x i (D d)
  let L := fderiv ℝ (T s x) w
  let Dh := fderiv ℝ (H s x) w
  let path (d : ι → ℝ) (t : ℝ) := w+t • d
  have h0 d : path d 0=w := by simp [path]
  have hline d : HasDerivAt (path d) d 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const d
    simpa only [path,id_eq,one_smul,zero_add,Pi.add_def] using (hasDerivAt_const (0:ℝ) w).add h
  have hcoord (d : ι → ℝ) (i : ι) : HasDerivAt (fun t => path d t i) (d i) 0 :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (hline d)
  have hp (d : ι → ℝ) (i : ι) : HasDerivAt (fun t => P s x (path d t) i) (Dp d i) 0 := by
    have hc : HasFDerivAt (coeff s x) D (path d 0) := h0 d ▸ (coeff_analytic hd).differentiableAt.hasFDerivAt
    have hm := (evalL s x i).hasFDerivAt.comp_hasDerivAt 0 (hc.comp_hasDerivAt 0 (hline d))
    simpa only [P,Dp,Function.comp_def,zero_add,Pi.add_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).add hm
  have hT d : HasDerivAt (fun t => T s x (path d t)) (L d) 0 := by
    have ht : HasFDerivAt (T s x) L (path d 0) := h0 d ▸ (T_analytic hd hh).differentiableAt.hasFDerivAt
    exact ht.comp_hasDerivAt 0 (hline d)
  have hH d : HasDerivAt (fun t => H s x (path d t)) (Dh d) 0 := by
    have ht : HasFDerivAt (H s x) Dh (path d 0) := h0 d ▸ (H_analytic hd).differentiableAt.hasFDerivAt
    exact ht.comp_hasDerivAt 0 (hline d)
  refine ⟨L,Dp,Dh,D,fun d i => evalL_apply _ _ _ _,gram s x w hd,?_,?_,?_⟩
  · intro d j
    have h := HasDerivAt.fun_sum (u:=Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      ((hcoord d i).mul (hp d i)).mul_const (B s x i j)
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), regular s x (path d t) :=
      ((h0 d) ▸ (hline d).continuousAt.tendsto).eventually (regular_near hd)
    have hzero : (fun t => ∑ i, path d t i * P s x (path d t) i * B s x i j) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) :=
      hnear.mono fun t ht => normal s x _ hx0 ht j
    have hz := (h.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa only [h0,add_mul,Finset.sum_add_distrib,Tangent.moment] using hz
  · intro d
    funext i
    have hleft : HasDerivAt (fun t => T s x (path d t) i) (L d i) 0 :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (hT d)
    have hright := ((hcoord d i).mul ((hp d i).pow 2)).div (hH d) (by simpa only [h0] using hh)
    have heq := hleft.unique hright
    rw [heq, Tangent.push]
    simp only [Pi.pow_apply,Pi.mul_apply,h0,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    field_simp [hh]
  · intro d
    have h := HasDerivAt.fun_sum (u:=Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (hT d)
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), H s x (path d t) ≠ 0 :=
      (hH d).continuousAt.eventually_ne (by simpa only [h0] using hh)
    have heq : (fun t => ∑ i,T s x (path d t) i) =ᶠ[𝓝 0] (fun _ => (1:ℝ)) := hnear.mono fun t ht => T_sum ht
    exact (h.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
end ForsytheKrylov.Hermitian.Map
