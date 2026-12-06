module

public import RestartedCG.QuarticExampleBarycentricNormalizerJetStatement
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedBarycentricNormalizerJet : PrescribedBarycentricNormalizerJet := by
  intro d q a A p c ξ Δ w hPQ hΔ hmass hmean hA₀ hA
  let f (t : ℝ) (i : Fin 6) := (ξ i - a) / (A t i * Δ.eval (ξ i))
  let j (i : Fin 6) : ℝ := -(w i * (p.eval (ξ i) / restartFourP.eval (ξ i))) / restartFourC
  let T (t : ℝ) : ℝ := ∑ i, f t i
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hp (i : Fin 6) : restartFourP.eval (ξ i) ≠ 0 := by
    intro hz
    have h := hPQ i
    rw [hz, zero_mul] at h
    exact hC h.symm
  have hF₀ (i : Fin 6) : f 0 i = w i / restartFourC := by
    change (ξ i - a) / (A 0 i * Δ.eval (ξ i)) =
      ((ξ i - a) * (restartFourQ q).eval (ξ i) / Δ.eval (ξ i)) / restartFourC
    rw [hA₀, ← hPQ i]
    field_simp [hp i, hΔ i, show (restartFourQ q).eval (ξ i) ≠ 0 from by
      intro hz
      have h := hPQ i
      rw [hz, mul_zero] at h
      exact hC h.symm]
  have hF (i : Fin 6) : HasDerivAt (fun t ↦ f t i) (j i) 0 := by
    have hne : A 0 i * Δ.eval (ξ i) ≠ 0 := by rw [hA₀]; exact mul_ne_zero (hp i) (hΔ i)
    have h := (hasDerivAt_const 0 (ξ i - a)).div ((hA i).mul_const (Δ.eval (ξ i))) hne
    apply h.congr_deriv
    change (0 * (A 0 i * Δ.eval (ξ i)) - (ξ i - a) * (p.eval (ξ i) * Δ.eval (ξ i))) /
      (A 0 i * Δ.eval (ξ i))^2 = _
    rw [hA₀]
    change _ = -(((ξ i - a) * (restartFourQ q).eval (ξ i) / Δ.eval (ξ i)) *
      (p.eval (ξ i) / restartFourP.eval (ξ i))) / restartFourC
    field_simp [hC,hp i,hΔ i]
    rw [← hPQ i]
    ring
  have hT₀ : T 0 = restartFourC⁻¹ := by
    change (∑ i, f 0 i) = _
    simp_rw [hF₀, div_eq_mul_inv]
    rw [← Finset.sum_mul, hmass, one_mul]
  have hT (I : Finset (Fin 6)) :
      HasDerivAt (fun t ↦ ∑ i ∈ I, f t i) (∑ i ∈ I, j i) 0 := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | @insert i I hi hI =>
      simp only [Finset.sum_insert hi]
      change HasDerivAt ((fun t ↦ f t i) + (fun t ↦ ∑ j ∈ I, f t j)) _ 0
      exact (hF i).add hI
  have hj : (∑ i, j i) = -c / restartFourC^2 := by
    change (∑ i, -(w i * (p.eval (ξ i) / restartFourP.eval (ξ i))) / restartFourC) = _
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
    have hh : (∑ i, w i * (p.eval (ξ i) * (restartFourP.eval (ξ i))⁻¹)) = c * restartFourC⁻¹ :=
      by simpa only [div_eq_mul_inv] using hmean
    rw [hh]
    field_simp [hC]
    <;> ring
  have hDet : HasDerivAt T (-c / restartFourC^2) 0 := by
    rw [← hj]
    exact hT Finset.univ
  refine ⟨?_, ?_⟩
  · change (T 0)⁻¹ = _
    rw [hT₀, inv_inv]
  · have hn : T 0 ≠ 0 := by rw [hT₀]; exact inv_ne_zero hC
    apply (hDet.inv hn).congr_deriv
    rw [hT₀]
    field_simp [hC]
    <;> ring

end ForsytheCG
