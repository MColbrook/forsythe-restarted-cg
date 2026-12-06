module

public import RestartedCG.BareExternalClosedFormStatement
public import RestartedCG.BareExternalNormalColumn
public import RestartedCG.GenericExternalReturnedFactorJet

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareExternalClosedForm : BareExternalClosedForm := by
  intro s hs ξ w η g a c nd Δ w₀ raw wQ P Q h e W W₁ W₂ V V₁ F iU
    hξ hΔ hc hMass hξa hξh hha hPa hQa hG hRaw hCore hExt hMom₀ hMom₁ ha₀ hU₀ hF hReg
  let KgP := externalCoreKernel Δ P a h c
  let KgQ := externalCoreKernel Δ Q a h c
  let p_g := C (-4*P.eval h)*KgP
  let q_g := C (4*P.eval h)*KgQ
  let S := Q*p_g+P*q_g
  let Cg := 4*P.eval h*(P.eval h-Q.eval h)
  let A := externalFactorSlope P Q h
  let G (t : ℝ) := genericNormalizedReturnedCore s nd w₀ (.inr g) t
  let D (t : ℝ) := canonicalMonicPolynomial s nd (G t)
  let DPlus (t : ℝ) := canonicalMonicPolynomial s nd (twoRestartUnnormalizedNextWeight s nd (G t))
  have hw₀ : w₀ = Sum.elim w (fun _ ↦ 0) := by
    funext i
    cases i <;> simp [w₀,bareFullWeights]
  have hJ := genericExternalReturnedFactorJet s ξ w η g a c
  dsimp only at hJ
  rw [← hw₀] at hJ
  obtain ⟨hBase,hDeriv,hExpr⟩ := hJ (by omega) hc hξ hMass hξa hξh hha hPa hQa hG hRaw hCore hExt hMom₀ hMom₁
  have hBase' : G 0 = w₀ := hBase
  have hD₀ : D 0 = P := by change canonicalMonicPolynomial s nd (G 0) = _; rw [hBase']
  have hQ₀ : DPlus 0 = Q := by
    change canonicalMonicPolynomial s nd (twoRestartUnnormalizedNextWeight s nd (G 0)) = _
    rw [hBase']
  have hDerivS (i : Fin (s+2)) : HasDerivAt (fun t ↦ (D t).eval (ξ i)*(DPlus t).eval (ξ i))
      (S.eval (ξ i)) 0 := by
    have hi₀ : HasDerivAt (fun t ↦ (D t).eval (ξ i)) (p_g.eval (ξ i)) 0 := (hDeriv (ξ i)).1
    have hi₁ : HasDerivAt (fun t ↦ (DPlus t).eval (ξ i)) (q_g.eval (ξ i)) 0 := (hDeriv (ξ i)).2
    have hh := hi₀.mul hi₁
    change HasDerivAt (fun t ↦ (D t).eval (ξ i)*(DPlus t).eval (ξ i))
      (p_g.eval (ξ i)*(DPlus 0).eval (ξ i)+(D 0).eval (ξ i)*q_g.eval (ξ i)) 0 at hh
    rw [hD₀,hQ₀] at hh
    simpa only [S,eval_add,eval_mul,mul_comm (Q.eval (ξ i))] using hh
  have hExprCore (i : Fin (s+2)) : S.eval (ξ i) =
      Cg+A a*(corePolynomialDividedDifference Δ a).eval (ξ i) := by
    have hpq : P.eval (ξ i)*Q.eval (ξ i) ≠ 0 := by rw [hCore i]; exact hc.ne'
    have hPi : P.eval (ξ i) ≠ 0 := left_ne_zero_of_mul hpq
    have hQi : Q.eval (ξ i) ≠ 0 := right_ne_zero_of_mul hpq
    have hi : S.eval (ξ i) = (P.eval (ξ i)*Q.eval (ξ i)/c)*
        (Cg+(Δ.eval (ξ i)*A (ξ i)-Δ.eval a*A a)/(ξ i-a)) := hExpr (ξ i) (hξa i) hPi hQi
    have hz : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    have hΔdd : (X-C a)*corePolynomialDividedDifference Δ a = Δ-C (Δ.eval a) := by
      have heq := modByMonic_add_div Δ (X-C a)
      rw [modByMonic_X_sub_C_eq_C_eval] at heq
      unfold corePolynomialDividedDifference
      linear_combination heq
    have hlo := congrArg (fun B : ℝ[X] ↦ B.eval (ξ i)) hΔdd
    simp only [eval_mul,eval_sub,eval_X,eval_C,hz,zero_sub] at hlo
    rw [hi,hCore i,div_self hc.ne',one_mul,hz,zero_mul,zero_sub]
    congr 1
    have hne : ξ i-a ≠ 0 := sub_ne_zero.mpr (hξa i)
    apply (div_eq_iff hne).mpr
    linear_combination - A a * hlo
  exact bareExternalNormalColumn s hs ξ w η g a S Cg (A a) hξ hΔ ha₀ hU₀ hF hDerivS hExprCore hReg

end RestartedCG
