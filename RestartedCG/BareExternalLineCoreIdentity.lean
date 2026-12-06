module

public import RestartedCG.BareExternalLineCoreIdentityStatement
public import ProofProject.TwoRestartGeneralPureNormalReturnShape
public import ProofProject.SixNodeExternalFiniteMassBarrier

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem bareExternalLineCoreIdentity : BareExternalLineCoreIdentity := by
  intro s ξ w η g t nodes W₀ j e W W₁ W₂ raw hE hE₁ hRaw hG₁
  classical
  let d := twoRestartExternalInsertionDirection W₀ j
  have hW : W = fun i ↦ W₀ i + t * d i := by
    have he : ∑ h, e h = t := by simp [e]
    funext i
    cases i with
    | inl i =>
      simp [W, W₀, e, bareFullWeights, d, twoRestartExternalInsertionDirection, j, he]
      ring
    | inr i =>
      by_cases h : i = g
      · subst i
        simp [W, W₀, bareFullWeights, e, d, twoRestartExternalInsertionDirection, j]
      · simp [W, W₀, bareFullWeights, e, d, twoRestartExternalInsertionDirection, j, h]
  let E := canonicalMonicEnergy s nodes W
  have hScale : W₁ = fun i ↦ E⁻¹ * raw i := by
    funext i
    change _ / E = _
    dsimp only [raw, twoRestartUnnormalizedNextWeight]
    ring
  have hGscaled : (finiteMomentGram s nodes (fun i ↦ E⁻¹ * raw i)).det ≠ 0 := hScale ▸ hG₁
  have hQ : canonicalMonicPolynomial s nodes W₁ = canonicalMonicPolynomial s nodes raw := by
    rw [hScale]
    unfold canonicalMonicPolynomial
    rw [generalMonicCoefficients_const_mul (inv_ne_zero hE) hRaw hGscaled]
  let shape := twoRestartUnnormalizedReturnShape s nodes W
  have hW₂ : W₂ = fun i ↦ shape i / ∑ k, shape k :=
    generalMonicSquaredWeightMap_twice_eq_normalized_productShape rfl hQ.symm hE hE₁
  have hShapeSum : (∑ i, shape i) = E * canonicalMonicEnergy s nodes W₁ := by
    unfold canonicalMonicEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [shape, twoRestartUnnormalizedReturnShape, hQ]
    rw [hScale]
    dsimp only [raw, twoRestartUnnormalizedNextWeight]
    have hEn : E ≠ 0 := hE
    rw [mul_pow, ← mul_assoc E, ← mul_assoc E E⁻¹, mul_inv_cancel₀ hEn, one_mul]
    ring
  have hTotal : (∑ i, shape i) ≠ 0 := by rw [hShapeSum]; exact mul_ne_zero hE hE₁
  have hCore (i : Fin (s+2)) :
      bareNormalizedCore s W₂ i = shape (.inl i) / ∑ k : Fin (s+2), shape (.inl k) := by
    simp only [bareNormalizedCore, hW₂, ← Finset.sum_div]
    exact div_div_div_cancel_right₀ hTotal _ _
  let core (i : BareFullNodes s) : ℝ := if i = j then 0 else shape i
  have hCoreExt (h : Fin 2) : core (.inr h) = 0 := by
    by_cases hEq : h = g
    · subst h
      simp [core, j]
    · simp [core, shape, twoRestartUnnormalizedReturnShape, W, bareFullWeights, e, j, hEq]
  have hCoreIn (i : Fin (s+2)) : core (.inl i) = shape (.inl i) := by simp [core,j]
  have hSumCore : ∑ i, core i = ∑ i : Fin (s+2), shape (.inl i) := by
    simp only [Fintype.sum_sum_type, hCoreIn, hCoreExt, Finset.sum_const_zero, add_zero]
  have hReturn : genericNormalizedReturnedCore s nodes W₀ j t =
      fun i ↦ core i / ∑ k, core k := by
    change (let v := twoRestartUnnormalizedReturnShape s nodes (fun i ↦ W₀ i + t*d i)
      let v₀ := fun i ↦ if i = j then 0 else v i
      fun i ↦ v₀ i / ∑ k, v₀ k) = _
    rw [← hW]
  rw [hReturn, hSumCore]
  funext i
  cases i with
  | inl i =>
    simp only [bareFullWeights, Sum.elim_inl, Pi.zero_apply, Finset.sum_const_zero, sub_zero, one_mul]
    rw [hCore i, hCoreIn]
  | inr i =>
    simp only [bareFullWeights, Sum.elim_inr, Pi.zero_apply, hCoreExt, zero_div]

end RestartedCG
