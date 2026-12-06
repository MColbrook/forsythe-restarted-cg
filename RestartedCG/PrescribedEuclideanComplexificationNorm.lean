module

public import RestartedCG.PrescribedEuclideanComplexificationNormStatement
public import RestartedCG.PrescribedStateComplexification

@[expose] public section


namespace ForsytheCG

set_option maxHeartbeats 2200000 in
theorem prescribedEuclideanComplexificationNorm : PrescribedEuclideanComplexificationNorm := by
  intro A K hK hAR
  let Z := EuclideanSpace ℝ (Fin 7)
  let C := PeriodicComplexVector 7
  let T := prescribedStateEquiv
  let M := LinearMap.toMatrix' A.toLinearMap
  let re := fun x : C ↦ (WithLp.toLp 2 (fun j ↦ (x.ofLp j).re) : Z)
  let im := fun x : C ↦ (WithLp.toLp 2 (fun j ↦ (x.ofLp j).im) : Z)
  let L := prescribedEuclideanComplexification A
  have hA (u : Fin 7 → ℝ) : M.mulVec u = A u := LinearMap.toMatrix'_mulVec _ _
  have hEntry (x : C) : (L x).ofLp = (M.map Complex.ofRealHom).mulVec x.ofLp :=
    Matrix.ofLp_toEuclideanCLM _ _
  have hRe (x : C) : re (L x) = T (A (T.symm (re x))) := by
    apply WithLp.ofLp_injective
    funext i
    change ((L x).ofLp i).re = A (fun j ↦ (x.ofLp j).re) i
    rw [hEntry,← hA]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum]
    change Complex.reCLM (∑ j, Complex.ofRealHom (M i j)*x.ofLp j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (((M i j : ℝ) : ℂ)*x.ofLp j).re = _
    simp [Complex.mul_re]
  have hIm (x : C) : im (L x) = T (A (T.symm (im x))) := by
    apply WithLp.ofLp_injective
    funext i
    change ((L x).ofLp i).im = A (fun j ↦ (x.ofLp j).im) i
    rw [hEntry,← hA]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum]
    change Complex.imCLM (∑ j, Complex.ofRealHom (M i j)*x.ofLp j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (((M i j : ℝ) : ℂ)*x.ofLp j).im = _
    simp [Complex.mul_im]
  have hSplit (x : C) : ‖x‖^2 = ‖re x‖^2+‖im x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change ‖x.ofLp j‖^2 = ‖(x.ofLp j).re‖^2+‖(x.ofLp j).im‖^2
    simp only [Real.norm_eq_abs,sq_abs]
    rw [RCLike.norm_sq_eq_def]
    change (x.ofLp j).re*(x.ofLp j).re+(x.ofLp j).im*(x.ofLp j).im = _
    ring
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  have hR : ‖re (L x)‖ ≤ K*‖re x‖ := by rw [hRe]; exact hAR _
  have hI : ‖im (L x)‖ ≤ K*‖im x‖ := by rw [hIm]; exact hAR _
  have hh : ‖L x‖^2 ≤ (K*‖x‖)^2 := by
    rw [hSplit]
    calc
      _ ≤ (K*‖re x‖)^2+(K*‖im x‖)^2 := add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) hR _) (pow_le_pow_left₀ (norm_nonneg _) hI _)
      _ = K^2 * (‖re x‖^2+‖im x‖^2) := by ring
      _ = (K*‖x‖)^2 := by rw [← hSplit,mul_pow]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hK (norm_nonneg _)) hh

end ForsytheCG
