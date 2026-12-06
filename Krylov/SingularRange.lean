module
public import Krylov.MatrixReduction
public import Krylov.LeastSquares
public import Krylov.DirectionMap

/-! Orthogonal range reduction for singular Hermitian minimum residual problems. -/
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped BigOperators Topology InnerProductSpace
namespace ForsytheKrylov.SingularRange
open MatrixOperator ClassificationTarget NormalSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
attribute [local instance] NormalSpectral.finiteSpectrum NormalSpectral.finiteActive

theorem at_kernel (T : E →ₗ[ℂ] E) (c : E) (hc : T c = 0) (g : ℂ[X]) :
    aeval T g c = g.eval 0 • c := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,add_smul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul,aeval_C,map_pow,aeval_X,
      Algebra.algebraMap_eq_smul_one,Module.End.mul_apply]
    cases n with
    | zero => simp
    | succ n => simp [pow_succ,Module.End.mul_apply,hc]

theorem in_range (T : E →ₗ[ℂ] E) (u : E) (hu : u ∈ T.range) (g : ℂ[X]) :
    aeval T g u ∈ T.range := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simpa using T.range.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul,aeval_C,map_pow,aeval_X,
      Algebra.algebraMap_eq_smul_one,Module.End.mul_apply]
    apply T.range.smul_mem
    cases n with
    | zero => exact hu
    | succ n => rw [pow_succ',Module.End.mul_apply]; exact LinearMap.mem_range_self _ _

theorem reduction (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (s : ℕ)
    (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : NormalProjection.IsRun A.toLinearMap s r p) :
    let P := A.toLinearMap.range.starProjection
    let c := r 0-P (r 0)
    (∀ k, r k = c+P (r k)) ∧ A c = 0 ∧
    NormalProjection.IsRun A.toLinearMap s (fun k => P (r k)) p ∧
    Antitone (fun k => ‖P (r k)‖) := by
  intro P c
  let T := A.toLinearMap
  have hperp : c ∈ T.rangeᗮ := T.range.sub_starProjection_mem_orthogonal _
  have zero : T c = 0 := by
    have hh : c ∈ A.rangeᗮ := hperp
    rw [A.orthogonal_range, show A.adjoint=A from hA] at hh
    exact hh
  have hy (u : E) : P u ∈ T.range := (T.range.orthogonalProjectionOnto u).property
  have hpC : P c=0 := Submodule.eq_starProjection_of_mem_orthogonal (T.range.zero_mem) (by simpa using hperp)
  have dec (k : ℕ) : r k = c+P (r k) := by
    induction k with
    | zero => dsimp [c]; abel
    | succ k ih =>
      rw [(hr k).2.2.2,ih, map_add,at_kernel T c zero,(hr k).2.1,one_smul,P.map_add,hpC,zero_add]
      rw [Submodule.starProjection_eq_self_iff.mpr (in_range T _ (hy _) _)]
  have energy (k) (g : ℂ[X]) (hg : g.eval 0 = 1) :
      ‖aeval T g (r k)‖^2 = ‖c‖^2 + ‖aeval T g (P (r k))‖^2 := by
    conv_lhs => rw [dec k,map_add,at_kernel T c zero,hg,one_smul]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero c _
      ((T.range.mem_orthogonal' c).mp hperp _ (in_range _ _ (hy _) _))
  have reduced : NormalProjection.IsRun T s (fun k => P (r k)) p := by
    intro k
    refine ⟨(hr k).1,(hr k).2.1,fun g hd hg => ?_,?_⟩
    · have hh := (hr k).2.2.1 g hd hg
      change ‖aeval T (p k) (r k)‖^2 ≤ ‖aeval T g (r k)‖^2 at hh
      rw [energy _ _ (hr k).2.1,energy _ _ hg] at hh
      exact le_of_add_le_add_left hh
    · simp only
      conv_lhs => rw [(hr k).2.2.2, dec k, map_add, at_kernel T c zero, (hr k).2.1,one_smul,P.map_add,hpC,zero_add]
      exact Submodule.starProjection_eq_self_iff.mpr (in_range _ _ (hy _) _)
  refine ⟨dec,zero,reduced,antitone_nat_of_succ_le fun k => ?_⟩
  have hh := (reduced k).2.2.1 1 (by simp) (by simp)
  change ‖P (r (k+1))‖ ≤ _
  have hstep := (reduced k).2.2.2
  dsimp only at hstep
  rw [hstep]
  exact le_of_pow_le_pow_left₀ (by decide : 2≠0) (norm_nonneg _) (by simpa using hh)

def SignedParity (s : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → ℝ) (y : ℕ → I → ℝ) (p : ℕ → ℝ[X]),
    Function.Injective x → (∀ i, x i ≠ 0) → Hermitian.SignedRun s x y p →
    ∃ e o, Tendsto (fun k => y (2*k)) atTop (𝓝 e) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 o)

/-- A singular operator is permitted. Membership of the initial residual in
the range excludes zero from its active spectrum. -/
theorem range_parities {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (s : ℕ) (hs : SignedParity s) (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : NormalProjection.IsRun A.toLinearMap s r p)
    (h0 : r 0 ∈ A.range) (hne : ∀ k, r k ≠ 0) :
    ∀ j : Fin 2, ∃ v, Tendsto (fun k => NormalProjection.unitVector (r (2*k+j.val))) atTop (𝓝 v) := by
  classical
  obtain ⟨y,q,v,run,_,hrv⟩ := HermitianOperator.signed A hA s r p hr hne
  let I := Active A hA.isStarNormal (r 0)
  let t := fun i : I => i.val.val.re
  have ht (i : I) : (t i : ℂ) = i.val.val := HermitianOperator.real_node A hA i.val
  have hti : Function.Injective t := fun i k h => Subtype.ext (Subtype.ext
    ((ht i).symm.trans ((congrArg Complex.ofReal h).trans (ht k))))
  obtain ⟨u,hu⟩ := h0
  have hn (i : I) : t i ≠ 0 := by
    intro h
    have he : i.val.val = 0 := by rw [← ht i,h]; rfl
    apply i.property
    calc _ = (resolution A hA.isStarNormal).proj i.val (A u) := congrArg (projection A hA.isStarNormal i.val) hu.symm
         _ = (i.val.val : ℂ) • _ := (resolution A hA.isStarNormal).intertwines i.val u
         _ = 0 := by rw [he,zero_smul]
  obtain ⟨e,o,hE,hO⟩ := hs I t y q hti hn run
  let F := fun a : I → ℝ => ∑ i, (a i : ℂ) • v i
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const
  intro j
  fin_cases j
  · refine ⟨F e,?_⟩
    simpa only [Fin.val_zero,Nat.add_zero,hrv,Function.comp_def,F] using hF.continuousAt.tendsto.comp hE
  · refine ⟨F o,?_⟩
    simpa only [Fin.val_one,hrv,Function.comp_def,F] using hF.continuousAt.tendsto.comp hO

end ForsytheKrylov.SingularRange
