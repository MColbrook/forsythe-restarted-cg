module

public import RestartedCG.GenericCoreQuadraticScalarChangeStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericCoreQuadraticScalarChange : GenericCoreQuadraticScalarChange := by
  intro s ξ wPlus Δ D DPlus DNext R a aPlus aNext U UPlus CPlus CNext URem dd d J E K A
    hC hCNext hMass hMean hEnergy hDef hD hU hA hANext
  have hDifference (i : Fin (s + 2)) : d i - CPlus = U * J i := by
    have hh := congrArg (fun F : ℝ[X] ↦ F.eval (ξ i)) hD
    simp only [eval_sub, eval_smul, smul_eq_mul] at hh
    dsimp only [d, J]
    rw [eval_mul, show DNext.eval (ξ i) = D.eval (ξ i) + U^2 * R.eval (ξ i) by linarith only [hh]]
    linarith only [show DPlus.eval (ξ i) * (D.eval (ξ i) + U^2 * R.eval (ξ i)) =
      D.eval (ξ i) * DPlus.eval (ξ i) + U^2 * (DPlus.eval (ξ i) * R.eval (ξ i)) by ring, hDef i]
  have hSq : (∑ i, wPlus i * (d i - CPlus)^2) =
      (∑ i, wPlus i * (d i)^2) - CPlus^2 := by
    calc
      _ = (∑ i, wPlus i * (d i)^2) - 2 * CPlus * (∑ i, wPlus i * d i) +
          CPlus^2 * ∑ i, wPlus i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hMean, hMass]; ring
  have hFactorSq : (∑ i, wPlus i * (d i - CPlus)^2) = U^2 * ∑ i, wPlus i * (J i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hDifference, mul_pow]
    ring
  have hCEE : CNext - CPlus = U^2 * E := by
    calc
      _ = ((∑ i, wPlus i * (d i)^2) - CPlus^2) / CPlus := by
        rw [hEnergy]
        field_simp [hC]
      _ = U^2 * E := by
        rw [← hSq, hFactorSq]
        dsimp only [E]
        ring
  have hDelta : Δ.eval aPlus - Δ.eval a = U * K * dd.eval aPlus := by
    have hDiv : (X - C a) * dd = Δ - C (Δ.eval a) := by
      apply eq_sub_iff_add_eq.mpr
      have h := modByMonic_add_div Δ (X - C a)
      rw [modByMonic_X_sub_C_eq_C_eval] at h
      exact (add_comm _ _).trans h
    have hh := congrArg (fun F : ℝ[X] ↦ F.eval aPlus) hDiv
    simp only [eval_mul, eval_sub, eval_X, eval_C, hA] at hh
    dsimp only [K]
    rw [← hh]
    ring
  refine ⟨hCEE, ?_⟩
  have hStep : aNext - a = U * K + (U + U^2 * URem) * Δ.eval aPlus / CNext := by
    calc
      _ = (aPlus - a) + (aNext - aPlus) := by ring
      _ = _ := by
        rw [hA, hANext, show UPlus = U + U^2 * URem by linarith only [hU]]
        dsimp only [K]
        ring
  have hDelta' : Δ.eval aPlus = Δ.eval a + U * K * dd.eval aPlus := by linarith only [hDelta]
  have hCorr : U * Δ.eval a / CNext - U * K =
      -(U^3 * Δ.eval a * E / (CPlus * CNext)) := by
    dsimp only [K]
    field_simp [hC, hCNext]
    have hCEE' : CPlus - CNext = -(U^2 * E) := by linarith only [hCEE]
    linear_combination U * Δ.eval a * hCEE'
  have hExpanded : (U + U^2 * URem) * Δ.eval aPlus / CNext =
      U * Δ.eval a / CNext + U^2 * (K * dd.eval aPlus / CNext + URem * Δ.eval aPlus / CNext) := by
    rw [hDelta']
    ring
  rw [hStep, hExpanded]
  dsimp only [A]
  linear_combination hCorr

end RestartedCG
