module

public import RestartedCG.PrescribedComplexVectorCoordinatesStatement

@[expose] public section


namespace ForsytheCG

noncomputable def prescribedComplexCoordinateMap {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
    (n : ℕ) (L : 𝕜 →L[ℝ] 𝕜') :
    EuclideanSpace 𝕜 (Fin n) →L[ℝ] EuclideanSpace 𝕜' (Fin n) := by
  let P : EuclideanSpace 𝕜 (Fin n) →ₗ[ℝ] EuclideanSpace 𝕜' (Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ L (v.ofLp i))
      map_add' := by intro u v; apply WithLp.ofLp_injective; funext i; exact L.map_add _ _
      map_smul' := by intro c v; apply WithLp.ofLp_injective; funext i; exact L.map_smul c _ }
  exact P.mkContinuous ‖L‖ (fun v ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (v.ofLp i)) 2)

noncomputable def prescribedComplexVectorCoordinates (n : ℕ) : PrescribedComplexVectorCoordinates n := by
  let I := prescribedComplexCoordinateMap n Complex.ofRealCLM
  let R := prescribedComplexCoordinateMap n Complex.reCLM
  let K := prescribedComplexCoordinateMap n Complex.conjCLE.toContinuousLinearMap
  have hI (v : PeriodicRealVector n) (i : Fin n) : (I v).ofLp i = (v.ofLp i : ℂ) := rfl
  have hR (v : PeriodicComplexVector n) (i : Fin n) : (R v).ofLp i = (v.ofLp i).re := rfl
  have hK (v : PeriodicComplexVector n) (i : Fin n) : (K v).ofLp i = star (v.ofLp i) := rfl
  refine ⟨I,R,K,hI,hR,hK,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp only [hI,Complex.norm_real]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_le_sum
      intro i _
      rw [hR,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  · intro v
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp only [hK,norm_star]
  · intro c v
    apply WithLp.ofLp_injective
    funext i
    change star (c * v.ofLp i) = star c * star (v.ofLp i)
    rw [star_mul,mul_comm]
  · intro v
    apply WithLp.ofLp_injective
    funext i
    simp only [hK,star_star]
  · intro v
    apply WithLp.ofLp_injective
    funext i
    simp only [hR,hI,Complex.ofReal_re]
  · intro v hv
    apply WithLp.ofLp_injective
    funext i
    rw [hI,hR]
    have hh : star (v.ofLp i) = v.ofLp i := by rw [← hK,hv]
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im hh
      change -(v.ofLp i).im = (v.ofLp i).im at hi
      simp only [Complex.ofReal_im]
      linarith

end ForsytheCG
