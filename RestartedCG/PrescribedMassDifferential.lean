module

public import RestartedCG.PrescribedMassDifferentialStatement
public import RestartedCG.PrescribedStateComplexification

@[expose] public section


namespace ForsytheCG

set_option maxHeartbeats 2500000 in
theorem prescribedMassDifferential_exact : PrescribedMassDifferential := by
  classical
  unfold PrescribedMassDifferential
  intro E C Q
  have hVal (c : Fin 2 → ℝ) (x : E) (j : Fin 7) :
      prescribedMassDifferential c x j = if j=5 then c 0*x j else if j=6 then c 1*x j else x j := by
    unfold prescribedMassDifferential prescribedMassCoordinateProjector
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,Pi.add_apply,Pi.smul_apply,
      ContinuousLinearMap.one_apply,Pi.single_apply,smul_eq_mul]
    by_cases h5 : j=5
    · subst j
      simp [show (5 : Fin 7) ≠ 6 by decide]
      ring
    · by_cases h6 : j=6
      · subst j
        simp [show (6 : Fin 7) ≠ 5 by decide]
        ring
      · simp only [if_neg h5,if_neg h6,mul_zero,add_zero]
  refine ⟨hVal,?_,?_,?_⟩
  · intro c x
    let D := prescribedMassDifferential c
    let M := LinearMap.toMatrix' D.toLinearMap
    let scale (j : Fin 7) : ℝ := if j=5 then c 0 else if j=6 then c 1 else 1
    have hRow (i j : Fin 7) : M i j = if i=j then scale i else 0 := by
      change (D (Pi.single j 1)) i = _
      rw [hVal]
      by_cases hi : i = j
      · subst j
        simp [Pi.single_eq_same,scale]
      · simp only [Pi.single_eq_of_ne hi,if_neg hi,mul_zero,ite_self]
    apply WithLp.ofLp_injective
    funext i
    change ((Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ) (M.map Complex.ofRealHom)) x).ofLp i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,hRow,apply_ite,map_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    change ((scale i : ℝ) : ℂ)*x.ofLp i =
      (if i = 5 then (c 0 : ℂ)*x.ofLp i else if i = 6 then (c 1 : ℂ)*x.ofLp i else x.ofLp i)
    by_cases h5 : i = 5
    · simp [scale,h5]
    · by_cases h6 : i = 6
      · simp [scale,h6]
      · simp [scale,h5,h6]
  · intro c h₀ h₁
    ext x j
    change prescribedMassDifferential (fun i ↦ (c i)⁻¹) (prescribedMassDifferential c x) j = x j
    rw [hVal,hVal]
    by_cases h5 : j=5
    · simp [h5,h₀]
    · by_cases h6 : j=6
      · simp [h6,h₁]
      · simp only [if_neg h5,if_neg h6]
  · intro c q h h₀ h₁
    have hG (i : Fin 2) : AnalyticAt ℝ (fun p ↦ c p i) q := by
      let G : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact (G.analyticAt _).comp (f := c) h
    have h5 := ((hG 0).inv h₀).sub (analyticAt_const (v := (1:ℝ)))
    have h6 := ((hG 1).inv h₁).sub (analyticAt_const (v := (1:ℝ)))
    unfold prescribedMassDifferential
    exact (analyticAt_const.add (h5.smul analyticAt_const)).add (h6.smul analyticAt_const)

end ForsytheCG

#print axioms ForsytheCG.prescribedMassDifferential_exact
