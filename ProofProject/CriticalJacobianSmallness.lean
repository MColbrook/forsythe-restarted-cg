module

public import ProofProject.CriticalJacobianForcingAlgebra

@[expose] public section


/-!
# Choosing the tail index in the critical-Jacobian shadow argument

The nonlinear terms in the normalized forcing carry the single scalar factor
`(sqrt N)⁻¹`.  Consequently, once the limiting linear ball and contraction
inequalities are strict, one common sufficiently large tail index makes both
full inequalities hold.  Keeping this selection lemma separate avoids
repeating epsilon arithmetic in the application to the actual restart-four
map.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- A single sufficiently large tail index absorbs both nonlinear residuals
in the critical-Jacobian fixed-point argument. -/
theorem exists_tailIndex_criticalJacobian_smallness
    (K epsilon quadraticConstant remainderBound remainderLipschitz radius : ℝ)
    (hselfLimit : K * (epsilon * radius) < radius)
    (hcontractLimit : K * epsilon < 1) :
    ∃ N : ℕ, 1 ≤ N ∧
      K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound)) ≤ radius ∧
      K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) < 1 := by
  have hinv :
      Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hselfTendsto :
      Tendsto
        (fun N : ℕ ↦ K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
          (quadraticConstant * radius ^ 2 + remainderBound))) atTop
        (nhds (K * (epsilon * radius))) := by
    convert tendsto_const_nhds.mul
      (tendsto_const_nhds.add
        (hinv.mul_const
          (quadraticConstant * radius ^ 2 + remainderBound))) using 1 <;>
      ring
  have hcontractTendsto :
      Tendsto
        (fun N : ℕ ↦ K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
          (2 * quadraticConstant * radius + remainderLipschitz))) atTop
        (nhds (K * epsilon)) := by
    convert tendsto_const_nhds.mul
      (tendsto_const_nhds.add
        (hinv.mul_const
          (2 * quadraticConstant * radius + remainderLipschitz))) using 1 <;>
      ring
  have hselfEventually : ∀ᶠ N : ℕ in atTop,
      K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound)) < radius :=
    hselfTendsto.eventually (Iio_mem_nhds hselfLimit)
  have hcontractEventually : ∀ᶠ N : ℕ in atTop,
      K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) < 1 :=
    hcontractTendsto.eventually (Iio_mem_nhds hcontractLimit)
  have hall : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧
        K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
          (quadraticConstant * radius ^ 2 + remainderBound)) ≤ radius ∧
        K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
          (2 * quadraticConstant * radius + remainderLipschitz)) < 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hselfEventually,
      hcontractEventually] with N hN hself hcontract
    exact ⟨hN, hself.le, hcontract⟩
  rcases eventually_atTop.1 hall with ⟨N, hN⟩
  exact ⟨N, hN N le_rfl⟩

/-- The same large-tail selection with an additional prescribed lower
bound.  This lets applications place the discrete scale inside an analytic
tube before invoking the fixed-point argument. -/
theorem exists_tailIndex_ge_criticalJacobian_smallness
    (Nmin : ℕ)
    (K epsilon quadraticConstant remainderBound remainderLipschitz radius : ℝ)
    (hselfLimit : K * (epsilon * radius) < radius)
    (hcontractLimit : K * epsilon < 1) :
    ∃ N : ℕ, Nmin ≤ N ∧ 1 ≤ N ∧
      K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound)) ≤ radius ∧
      K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) < 1 := by
  have hinv :
      Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hselfTendsto :
      Tendsto
        (fun N : ℕ ↦ K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
          (quadraticConstant * radius ^ 2 + remainderBound))) atTop
        (nhds (K * (epsilon * radius))) := by
    convert tendsto_const_nhds.mul
      (tendsto_const_nhds.add
        (hinv.mul_const
          (quadraticConstant * radius ^ 2 + remainderBound))) using 1 <;>
      ring
  have hcontractTendsto :
      Tendsto
        (fun N : ℕ ↦ K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
          (2 * quadraticConstant * radius + remainderLipschitz))) atTop
        (nhds (K * epsilon)) := by
    convert tendsto_const_nhds.mul
      (tendsto_const_nhds.add
        (hinv.mul_const
          (2 * quadraticConstant * radius + remainderLipschitz))) using 1 <;>
      ring
  have hselfEventually : ∀ᶠ N : ℕ in atTop,
      K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound)) < radius :=
    hselfTendsto.eventually (Iio_mem_nhds hselfLimit)
  have hcontractEventually : ∀ᶠ N : ℕ in atTop,
      K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) < 1 :=
    hcontractTendsto.eventually (Iio_mem_nhds hcontractLimit)
  have hall : ∀ᶠ N : ℕ in atTop,
      Nmin ≤ N ∧ 1 ≤ N ∧
        K * (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
          (quadraticConstant * radius ^ 2 + remainderBound)) ≤ radius ∧
        K * (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
          (2 * quadraticConstant * radius + remainderLipschitz)) < 1 := by
    filter_upwards [eventually_ge_atTop Nmin, eventually_ge_atTop (1 : ℕ),
      hselfEventually, hcontractEventually] with N hNmin hN hself hcontract
    exact ⟨hNmin, hN, hself.le, hcontract⟩
  rcases eventually_atTop.1 hall with ⟨N, hN⟩
  exact ⟨N, hN N le_rfl⟩

end

end ProofProject
