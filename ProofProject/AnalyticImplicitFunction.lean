module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section


/-!
# Analytic implicit functions on product domains

Mathlib's product-domain implicit-function API records strict differentiability
and smoothness of the selected branch. This small lemma records the
corresponding analytic statement, obtained by applying analyticity of the local
inverse and then projecting to the second coordinate.
-/

namespace ProofProject

noncomputable section

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem AnalyticAt.implicitFunctionOfProdDomain
    {u : E₁ × E₂} {f : E₁ × E₂ → F}
    (hf : AnalyticAt ℝ f u)
    (if₂ : (fderiv ℝ f u ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    AnalyticAt ℝ
      (hf.hasStrictFDerivAt.implicitFunctionOfProdDomain if₂) u.1 := by
  let dfu := hf.hasStrictFDerivAt
  let phi := dfu.implicitFunctionDataOfProdDomain if₂
  let i : (E₁ × E₂) ≃L[ℝ] (F × E₁) :=
    phi.leftDeriv.equivProdOfSurjectiveOfIsCompl
      phi.rightDeriv phi.range_leftDeriv phi.range_rightDeriv phi.isCompl_ker
  have hpt : phi.pt = u := dfu.pt_implicitFunctionDataOfProdDomain if₂
  have hprod_eq : (⇑phi.toOpenPartialHomeomorph : E₁ × E₂ → F × E₁) =
      fun x ↦ (f x, x.1) := by
    funext x
    simpa only [phi, HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain] using
      phi.toOpenPartialHomeomorph_apply x
  have hprod : AnalyticAt ℝ (⇑phi.toOpenPartialHomeomorph) phi.pt := by
    rw [hprod_eq, hpt]
    exact hf.prod analyticAt_fst
  have hderiv : fderiv ℝ (⇑phi.toOpenPartialHomeomorph) phi.pt =
      (i : (E₁ × E₂) →L[ℝ] (F × E₁)) := by
    rw [phi.toOpenPartialHomeomorph_coe]
    exact phi.hasStrictFDerivAt.hasFDerivAt.fderiv
  have hinv : AnalyticAt ℝ phi.toOpenPartialHomeomorph.symm (f u, u.1) := by
    have hpoint : phi.toOpenPartialHomeomorph phi.pt = (f u, u.1) := by
      calc
        phi.toOpenPartialHomeomorph phi.pt = (f phi.pt, phi.pt.1) := congrFun hprod_eq phi.pt
        _ = (f u, u.1) := by rw [hpt]
    rw [← hpoint]
    exact phi.toOpenPartialHomeomorph.analyticAt_symm'
      phi.pt_mem_toOpenPartialHomeomorph_source hprod hderiv
  have hpair : AnalyticAt ℝ (fun x : E₁ ↦ (f u, x)) u.1 :=
    analyticAt_const.prod analyticAt_id
  have hcomp := hinv.comp
    (f := fun x : E₁ ↦ (f u, x)) hpair
  have hsnd := analyticAt_snd.comp
    (f := fun x : E₁ ↦ phi.toOpenPartialHomeomorph.symm (f u, x)) hcomp
  simpa [HasStrictFDerivAt.implicitFunctionOfProdDomain_def,
    ImplicitFunctionData.implicitFunction_apply, phi, dfu, Function.comp_def]
    using hsnd

/-- A real continuous linear endomorphism is invertible as soon as its value
at `1` is nonzero. -/
theorem realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
    (f : ℝ →L[ℝ] ℝ) (hf : f 1 ≠ 0) : f.IsInvertible := by
  let i : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hf)
  refine ⟨i, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  simp only [i]
  change x * f 1 = f x
  rw [← smul_eq_mul, ← f.map_smul]
  simp

/-- The derivative in the second coordinate is the value at `1` of the
Fréchet derivative composed with the canonical second-coordinate inclusion. -/
theorem AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice
    {f : E₁ × ℝ → ℝ} {q : E₁} {a : ℝ}
    (hf : AnalyticAt ℝ f (q, a)) :
    (fderiv ℝ f (q, a) ∘L ContinuousLinearMap.inr ℝ E₁ ℝ) 1 =
      deriv (fun x ↦ f (q, x)) a := by
  have hpair : HasFDerivAt (fun x : ℝ ↦ (q, x))
      (ContinuousLinearMap.inr ℝ E₁ ℝ) a :=
    (hasFDerivAt_const (x := a) (c := q)).prodMk (hasFDerivAt_id a)
  have hcomp := hf.hasStrictFDerivAt.hasFDerivAt.comp a hpair
  have hderiv := hcomp.hasDerivAt.deriv
  simpa [Function.comp_def] using hderiv.symm

end

end ProofProject
