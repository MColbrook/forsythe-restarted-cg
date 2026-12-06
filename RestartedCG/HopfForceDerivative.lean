module

public import RestartedCG.HopfForceDerivativeStatement

@[expose] public section


namespace RestartedCG

open Matrix
open scoped BigOperators

private abbrev ForceFunctional := ReducedForceState →L[ℝ] ℝ

private noncomputable def forceProjection (i : ReducedForceIndex) : ForceFunctional :=
  ContinuousLinearMap.proj i

private theorem composeRecoveryDerivative (f : ℝ → ℝ) (d a : ℝ) (z : ReducedForceState)
    (ha : z (Sum.inl 0) = a) (hf : HasDerivAt f d a) :
    HasFDerivAt (fun y ↦ f (y (Sum.inl 0))) (d • forceProjection (Sum.inl 0)) z :=
  hf.comp_hasFDerivAt_of_eq z (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl 0) z) ha.symm

private theorem reducedWeightedLogSum_hasFDerivAt
    (F : Fin 2 → ℝ → ℝ) (dF c : Fin 2 → ℝ) (z : ReducedForceState) (a : ℝ)
    (ha : z (Sum.inl 0) = a) (hc : ∀ j, Real.exp (z (Sum.inr j)) = c j)
    (hF : ∀ j, HasDerivAt (F j) (dF j) a) :
    HasFDerivAt (reducedWeightedLogSum F)
      (∑ j : Fin 2,
        (F j a • (c j • forceProjection (Sum.inr j)) +
          c j • (dF j • forceProjection (Sum.inl 0)))) z := by
  have hterm (j : Fin 2) :
      HasFDerivAt (fun y : ReducedForceState ↦ F j (y (Sum.inl 0)) * Real.exp (y (Sum.inr j)))
        (F j a • (c j • forceProjection (Sum.inr j)) +
          c j • (dF j • forceProjection (Sum.inl 0))) z := by
    have hj := composeRecoveryDerivative (F j) (dF j) a z ha (hF j)
    have he := (Real.hasDerivAt_exp (z (Sum.inr j))).comp_hasFDerivAt z
      (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr j) z)
    change HasFDerivAt
      ((fun y : ReducedForceState ↦ F j (y (Sum.inl 0))) *
        (Real.exp ∘ fun y : ReducedForceState ↦ y (Sum.inr j))) _ z
    simpa only [Function.comp_apply, ha, hc, forceProjection] using hj.mul he
  apply (HasFDerivAt.sum (u := Finset.univ) (fun j _ ↦ hterm j)).congr_of_eventuallyEq
  filter_upwards [] with y
  simp [reducedWeightedLogSum, Finset.sum_apply]

theorem hopfForceFDeriv : hopfForceFDerivStatement := by
  intro κ A ell T z a c dκ dA dEll dT ha _hκne hc hA0 hT2 hκ hA hEll hT
  have hAz : reducedWeightedLogSum A z = 0 := by
    simpa only [reducedWeightedLogSum, ha, hc] using hA0
  have hTz (i : Fin 2) : reducedWeightedLogSum (T i) z = 2 := by
    simpa only [reducedWeightedLogSum, ha, hc] using hT2 i
  refine ⟨?_, ?_⟩
  · funext i
    rcases i with i | i <;> simp [reducedForce, hAz, hTz]
  rw [hasFDerivAt_pi']
  intro i
  have hAf := reducedWeightedLogSum_hasFDerivAt A dA c z a ha hc hA
  rcases i with i | i
  · fin_cases i
    have hκf := composeRecoveryDerivative κ dκ a z ha hκ
    apply (hκf.mul hAf).congr_fderiv
    ext v
    simp [forceProjection,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hopfForceDerivative, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hAz, ha]
    ring
  · have hEllf := composeRecoveryDerivative (ell i) (dEll i) a z ha (hEll i)
    have hTf := reducedWeightedLogSum_hasFDerivAt (T i) (dT i) c z a ha hc (hT i)
    apply (HasFDerivAt.sub_const 2 (hTf.add (hEllf.mul hAf))).congr_fderiv
    ext v
    simp [forceProjection,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hopfForceDerivative, Matrix.mulVec,
      Matrix.mul_apply, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hAz, ha]
    ring

end RestartedCG

#print axioms RestartedCG.hopfForceFDeriv
