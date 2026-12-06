module

public import RestartedCG.QuarticExampleComplexOperatorNormStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem prescribedComplexOperatorNorm : PrescribedComplexOperatorNorm := by
  intro M
  let Rc := Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ) (M.map Complex.ofRealHom)
  let Rr := Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ) M
  let re (x : PrescribedComplexState) : EuclideanSpace ℝ (Fin 7) :=
    WithLp.toLp 2 (fun j ↦ (WithLp.ofLp x j).re)
  let im (x : PrescribedComplexState) : EuclideanSpace ℝ (Fin 7) :=
    WithLp.toLp 2 (fun j ↦ (WithLp.ofLp x j).im)
  have hSplit (x : PrescribedComplexState) : ‖x‖ ^ 2 = ‖re x‖ ^ 2 + ‖im x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    change ‖WithLp.ofLp x j‖ ^ 2 = (WithLp.ofLp x j).re ^ 2 + (WithLp.ofLp x j).im ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hRe (x : PrescribedComplexState) : re (Rc x) = Rr (re x) := by
    apply WithLp.ofLp_injective 2
    funext j
    change (((M.map Complex.ofRealHom).mulVec (WithLp.ofLp x)) j).re =
      (M.mulVec (fun i ↦ (WithLp.ofLp x i).re)) j
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
  have hIm (x : PrescribedComplexState) : im (Rc x) = Rr (im x) := by
    apply WithLp.ofLp_injective 2
    funext j
    change (((M.map Complex.ofRealHom).mulVec (WithLp.ofLp x)) j).im =
      (M.mulVec (fun i ↦ (WithLp.ofLp x i).im)) j
    simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
  have hUpper : ‖Rc‖ ≤ ‖Rr‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [hSplit, hRe, hIm, mul_pow, hSplit, mul_add]
    exact add_le_add
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (Rr.le_opNorm (re x)) 2)
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (Rr.le_opNorm (im x)) 2)
  let incl (x : EuclideanSpace ℝ (Fin 7)) : PrescribedComplexState :=
    WithLp.toLp 2 (fun i ↦ (WithLp.ofLp x i : ℂ))
  have hIncl (x : EuclideanSpace ℝ (Fin 7)) : ‖incl x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [incl, Complex.norm_real]
  have hInclMap (x : EuclideanSpace ℝ (Fin 7)) : Rc (incl x) = incl (Rr x) := by
    apply WithLp.ofLp_injective 2
    funext j
    change ((M.map Complex.ofRealHom).mulVec (fun i ↦ (WithLp.ofLp x i : ℂ))) j =
      (((M.mulVec (WithLp.ofLp x)) j : ℝ) : ℂ)
    simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  have hLower : ‖Rr‖ ≤ ‖Rc‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [hInclMap, hIncl] using Rc.le_opNorm (incl x)
  exact le_antisymm hUpper hLower

end ForsytheCG

#print axioms ForsytheCG.prescribedComplexOperatorNorm
