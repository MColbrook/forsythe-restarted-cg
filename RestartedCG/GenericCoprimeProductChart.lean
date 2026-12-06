module

public import RestartedCG.GenericCoprimeProductChartStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- Evaluation of a lower-coefficient variation is continuous linear. -/
noncomputable def coreFactorEvalCLM (s : ℕ) (x : ℝ) : (Fin s → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ (coreFactorVariation s v).eval x
    map_add' := by
      intro v w
      simp [coreFactorVariation, eval_add]
    map_smul' := by
      intro a v
      simp [coreFactorVariation, eval_smul, smul_eq_mul] }

theorem genericCoprimeProductChart : genericCoprimeProductChartStatement := by
  intro s P Q hs hP hQ hcoprime x hx
  let A := Fin s → ℝ
  let B := Fin (2 * s) → ℝ
  let ev₁ (i : Fin (2 * s)) : (A × A) →L[ℝ] ℝ :=
    (coreFactorEvalCLM s (x i)).comp (ContinuousLinearMap.fst ℝ A A)
  let ev₂ (i : Fin (2 * s)) : (A × A) →L[ℝ] ℝ :=
    (coreFactorEvalCLM s (x i)).comp (ContinuousLinearMap.snd ℝ A A)
  let F : A × A → B := coreProductValues s P Q x
  have hF (i : Fin (2 * s)) : (fun v : A × A ↦ F v i) =
      fun v ↦ (P.eval (x i) + ev₁ i v) * (Q.eval (x i) + ev₂ i v) := by
    funext v
    simp only [F, coreProductValues, eval_mul, eval_add]
    rfl
  let dF : (A × A) →L[ℝ] B :=
    ContinuousLinearMap.pi (fun i ↦ Q.eval (x i) • ev₁ i + P.eval (x i) • ev₂ i)
  have hderiv : HasFDerivAt F dF 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    change HasFDerivAt (fun v ↦ F v i) (Q.eval (x i) • ev₁ i + P.eval (x i) • ev₂ i) 0
    rw [hF i]
    have h₁ : HasFDerivAt (fun v : A × A ↦ P.eval (x i) + ev₁ i v) (ev₁ i) 0 :=
      (ev₁ i).hasFDerivAt.const_add _
    have h₂ : HasFDerivAt (fun v : A × A ↦ Q.eval (x i) + ev₂ i v) (ev₂ i) 0 :=
      (ev₂ i).hasFDerivAt.const_add _
    simpa only [map_zero, add_zero, zero_add, add_comm] using h₁.fun_mul h₂
  have hana : AnalyticAt ℝ F 0 := by
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℝ (fun v ↦ F v i) 0
    rw [hF i]
    exact (analyticAt_const.add ((ev₁ i).analyticAt 0)).mul
      (analyticAt_const.add ((ev₂ i).analyticAt 0))
  let e := twoRestartCoprimeSplittingLinearEquiv hP hQ hcoprime
  let lower := (degreeLTEquiv ℝ s).symm
  have hzero (v : A × A) (hv : dF v = 0) : v = 0 := by
    let p := e (lower v.1, lower v.2)
    have hd : p.val.natDegree < 2 * s := by
      by_cases hp : p.val = 0
      · rw [hp, natDegree_zero]
        omega
      · exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
    have heval (i : Fin (2 * s)) : p.val.eval (x i) = 0 := by
      have h := congrFun hv i
      change Q.eval (x i) * (coreFactorVariation s v.1).eval (x i) +
        P.eval (x i) * (coreFactorVariation s v.2).eval (x i) = 0 at h
      change (Q * coreFactorVariation s v.1 + P * coreFactorVariation s v.2).eval (x i) = 0
      simpa only [eval_add, eval_mul] using h
    have hp : p = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_zero] using
        (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p.val hx heval (by simpa using hd))
    have hpair : (lower v.1, lower v.2) = 0 := e.injective (by simpa only [map_zero] using hp)
    apply Prod.ext
    · apply lower.injective
      change lower v.1 = lower 0
      rw [map_zero]
      exact congrArg Prod.fst hpair
    · apply lower.injective
      change lower v.2 = lower 0
      rw [map_zero]
      exact congrArg Prod.snd hpair
  have hinj : Function.Injective dF.toLinearMap := by
    intro v w h
    apply sub_eq_zero.mp
    apply hzero
    change dF v = dF w at h
    rw [map_sub, h, sub_self]
  have hdim : Module.finrank ℝ (A × A) = Module.finrank ℝ B := by
    simp [A, B, Module.finrank_prod, two_mul]
  let dE := (dF.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hdE : (dE : (A × A) →L[ℝ] B) = dF := rfl
  have hstrict : HasStrictFDerivAt F (dE : (A × A) →L[ℝ] B) 0 := by
    rw [hdE]
    simpa only [hderiv.fderiv] using hana.hasStrictFDerivAt
  let chart := hstrict.toOpenPartialHomeomorph F
  have hsplit : AnalyticAt ℝ chart.symm (F 0) :=
    chart.analyticAt_symm' hstrict.mem_toOpenPartialHomeomorph_source hana
      (hderiv.fderiv.trans hdE.symm)
  exact ⟨chart.symm, hstrict.localInverse_apply_image, hsplit,
    hstrict.eventually_right_inverse, hstrict.eventually_left_inverse⟩

end RestartedCG

#print axioms RestartedCG.genericCoprimeProductChart
