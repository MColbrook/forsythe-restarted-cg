module
public import Krylov.ArnoldiComplexContract
public import Krylov.ArnoldiComplexReal
public import Krylov.MatrixReduction
/-! Spectral reduction of the complex Arnoldi process, retaining the
initial complex phase vector in each eigenspace. -/
@[expose] public section
noncomputable section
open Filter Polynomial WithLp
open scoped Topology BigOperators InnerProductSpace
namespace ForsytheKrylov.ArnoldiComplex
open ClassificationTarget MatrixOperator NormalSpectral
set_option warn.classDefReducibility false in
attribute [local instance] NormalSpectral.finiteSpectrum NormalSpectral.finiteActive

theorem good {n s : ℕ} {A : CMat n} {v : ℕ → CVec n} {p : ℕ → ℂ[X]} {cross : Bool}
    (hs : 1 ≤ s) (hA : A.IsHermitian) (hr : ArnoldiComplexContract.run s cross A v p)
    (hcase : s ≤ 3 ∨ gradeLE A (v 0) (s+3)) : ArnoldiComplexContract.Good v := by
  classical
  by_cases terminates : ∃ k,v k=0
  · exact Or.inl terminates
  have hn := not_exists.mp terminates
  let T := op A
  let R := fun k ↦ embed (v k)
  let hT : IsSelfAdjoint T := selfAdjoint hA
  let P := resolution T hT.isStarNormal
  let I := Active T hT.isStarNormal (R 0)
  let x (i : I) := i.val.val.re
  let u (k) (i : I) := P.proj i.val (R k)
  let a (k : ℕ) (g : ℂ[X]) := aeval T.toLinearMap g (R k)
  let D k := ‖a k (p k)‖
  have hconj : A.conjTranspose=A := hA
  have hk k := hr.2 k (hn k)
  simp only [hconj,ite_self] at hk
  have hm k (q : ℂ[X]) : ‖a k q‖=length ((aeval A q).mulVec (v k)) := by
    rw [show a k q=embed ((aeval A q).mulVec (v k)) from action _ _ _,norm_embed]
  have next (k) : R (k+1)=(((D k)⁻¹ : ℝ):ℂ) • a k (p k) := by
    change embed (v (k+1))=_
    rw [(hk k).2.2.2,show a k (p k)=_ from action A (p k) (v k)]
    dsimp [direction]
    rw [show D k=length _ from hm k (p k)]
    rfl
  have non (k) : R k ≠ 0 := fun h ↦ hn k (congrArg ofLp h)
  have dpos k : 0<D k := norm_pos_iff.mpr fun h ↦ non (k+1) (by rw [next,h,smul_zero])
  have unit (k) : ‖R k‖=1 := by
    cases k with
    | zero => exact (norm_embed _).trans hr.1
    | succ k =>
      rw [next,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos (dpos k)]
      exact inv_mul_cancel₀ (dpos k).ne'
  have hz k (z : spectrum ℂ T) (hz₀ : P.proj z (R 0)=0) : P.proj z (R k)=0 := by
    induction k with
    | zero => exact hz₀
    | succ k ih => rw [next,map_smul,P.proj_polynomial,ih,smul_zero,smul_zero]
  have ht (i : I) : (x i : ℂ)=i.val.val := HermitianOperator.real_node T hT i.val
  have he k (q : ℂ[X]) : SpectralReal.cmass x (fun i ↦ ‖u k i‖^2) q=‖a k q‖^2 := by
    have eq := HermitianOperator.sum_active T hT.isStarNormal (R 0)
      (fun z ↦ ‖P.proj z (a k q)‖^2) (fun z h ↦ by dsimp [a]; rw [P.proj_polynomial,hz k z h]; simp)
    rw [←P.mass _,Normal.mass,←eq]
    apply Finset.sum_congr rfl; intro i _
    change ‖u k i‖^2*Complex.normSq (q.eval (x i : ℂ))=‖P.proj i.val (aeval T.toLinearMap q (R k))‖^2
    rw [ht,P.proj_polynomial,norm_smul,mul_pow,Complex.sq_norm,mul_comm]
  have mass k : ∑ i, ‖u k i‖^2=1 := by
    have eq := HermitianOperator.sum_active T hT.isStarNormal (R 0)
      (fun z ↦ ‖P.proj z (R k)‖^2) (fun z h ↦ by rw [hz k z h]; simp)
    exact (eq.trans (P.mass _)).trans (by rw [unit,one_pow])
  obtain ⟨y,q,f,run,rec⟩ := coordinates x u p D (fun i ↦ i.property) mass dpos
    (fun k ↦ ⟨(hk k).1,(hk k).2.1,fun g gm gd ↦ by
      rw [he,he,hm,hm]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hk k).2.2.1 g gm gd) _⟩)
    (fun k ↦ he k (p k)) (fun k i ↦ by
      change P.proj i.val (R (k+1))=_
      rw [next,map_smul,P.proj_polynomial,ht])
  have act (i : I) : active A (v 0) (x i : ℂ) := by
    let z := projection T hT.isStarNormal i.val (R 0)
    refine ⟨ofLp z,?_,?_⟩
    · rw [ht]
      exact congrArg ofLp (HermitianOperator.projected_eigenvector T hT.isStarNormal i.val (R 0))
    · rw [←inner_embed]
      exact HermitianOperator.active_inner T hT.isStarNormal (R 0) i
  have ix : Function.Injective x := fun i j h ↦ Subtype.ext (Subtype.ext
    ((ht i).symm.trans ((congrArg Complex.ofReal h).trans (ht j))))
  have small : ¬(4 ≤ s ∧ s+4 ≤ Fintype.card I) := by
    rcases hcase with h|hg
    · omega
    have h := MatrixReduction.card_of_grade ix act hg
    omega
  have par := Arnoldi.finite_parity hs small run
  let fwd (z : I → ℝ) : CVec n := ofLp (∑ i,(z i : ℂ) • f i)
  have cf : Continuous fwd := (PiLp.continuous_ofLp 2 _).comp
    (continuous_finsetSum _ fun i _ ↦ (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const)
  have id (k) : v k=fwd (y k) := by
    have sum := (HermitianOperator.sum_active T hT.isStarNormal (R 0) (fun z ↦ P.proj z (R k)) (hz k)).trans (P.sum_proj _)
    have h : ∑ i : I, (y k i : ℂ) • f i = R k := (Finset.sum_congr rfl (fun i _ ↦ (rec k i).symm)).trans sum
    exact (congrArg ofLp h).symm
  refine Or.inr fun j ↦ ?_
  obtain ⟨b,hb⟩ := par j
  exact ⟨fwd b,(cf.continuousAt.tendsto.comp hb).congr (fun k ↦ (id _).symm)⟩

end ForsytheKrylov.ArnoldiComplex
