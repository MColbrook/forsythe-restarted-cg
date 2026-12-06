module

public import Krylov.SignedEulerProduct
public import RestartedCG.BareExternalClosedFormStatement
public import RestartedCG.BareExternalNormalColumn
public import RestartedCG.GenericExternalReturnedFactorJet

/-! Full signed external coupling, adapted from RestartedCG.BareExternalClosedForm by Matthew J. Colbrook, George Stepaniants and Alex Townsend. -/
@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

def SignedExternalCoupling : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (g : Fin 2) (a c : ℝ),
    let nd := Sum.elim ξ η
    let Δ := Lagrange.nodal Finset.univ ξ
    let w₀ := bareFullWeights s w 0
    let raw := twoRestartUnnormalizedNextWeight s nd w₀
    let wQ (i : Fin (s+2)) := raw (.inl i) / c
    let P := canonicalMonicPolynomial s nd w₀
    let Q := canonicalMonicPolynomial s nd raw
    let h := η g
    let e (t : ℝ) (h : Fin 2) := if h = g then t else 0
    let W (t : ℝ) := bareFullWeights s w (e t)
    let W₁ (t : ℝ) := generalMonicSquaredWeightMap s nd (W t)
    let W₂ (t : ℝ) := generalMonicSquaredWeightMap s nd (W₁ t)
    let V (t : ℝ) := bareNormalizedCore s (W₂ t)
    let V₁ (t : ℝ) := generalMonicSquaredWeightMap s ξ (V t)
    let F (t : ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s) ξ w η (e t)
    let iU : Fin s := ⟨0,by omega⟩
    Function.Injective ξ → Δ.eval a ≠ 0 → 0 < c → (∑ i, w i) = 1 →
    (∀ i, ξ i ≠ a) → (∀ i, ξ i ≠ h) → h ≠ a →
    P.eval a ≠ 0 → Q.eval a ≠ 0 →
    (finiteMomentGram s nd w₀).det ≠ 0 → (finiteMomentGram s nd raw).det ≠ 0 →
    (∀ i, P.eval (ξ i) * Q.eval (ξ i) = c) → P.eval h * Q.eval h = -c →
    (∀ i, w i * P.eval (ξ i) = c*(ξ i-a)/Δ.derivative.eval (ξ i)) →
    (∀ i, wQ i * Q.eval (ξ i) = c*(ξ i-a)/Δ.derivative.eval (ξ i)) →
    (F 0).1.1 = a → (F 0).1.2 iU = 0 → AnalyticAt ℝ F 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ),
      canonicalMonicEnergy s nd (W t) ≠ 0 ∧
      canonicalMonicEnergy s nd (W₁ t) ≠ 0 ∧
      (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (W t))).det ≠ 0 ∧
      (finiteMomentGram s nd (W₁ t)).det ≠ 0 ∧
      0 < canonicalMonicEnergy s ξ (V t) ∧
      0 < canonicalMonicEnergy s ξ (V₁ t) ∧
      (finiteMomentGram s ξ (V t)).det ≠ 0 ∧
      (finiteMomentGram s ξ (V₁ t)).det ≠ 0 ∧
      (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (bareFullWeights s (V t) 0))).det ≠ 0) →
    let b (j : Fin s) := deriv (fun t ↦ (F t).1.2 j) 0
    let A := externalFactorSlope P Q h
    HasDerivAt (fun t ↦ (F t).1.2 iU) (A a) 0 ∧
      ∀ x : ℝ, x ≠ a → P.eval x * Q.eval x = -c →
        weightedLogTangential s hs Δ c x b + weightedLogNormal Δ c a x * b iU =
          2*((Δ.eval x*A x/c - Δ.eval a*A a/c)/(x-a))

theorem signedExternalCoupling : SignedExternalCoupling := by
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
  let b (j : Fin s) := deriv (fun t ↦ (F t).1.2 j) 0
  let Hcurve t := twoRestartPhaseFactorStateH (by omega : 2 ≤ s) (F t).1
  let Jcurve t := corePolynomialDividedDifference Δ (F t).1.1
  let dH := twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ b ⟨j.val+2,by omega⟩)
  have hb (j : Fin s) : HasDerivAt (fun t ↦ (F t).1.2 j) (b j) 0 :=
    ((analyticAt_pi_iff.mp (analyticAt_snd.comp (analyticAt_fst.comp hF))) j).differentiableAt.hasDerivAt
  have hH (x : ℝ) : HasDerivAt (fun t ↦ (Hcurve t).eval x) (dH.eval x) 0 := by
    have ht : HasDerivAt (fun t (j : Fin (s-2)) ↦ (F t).1.2 ⟨j.val+2,by omega⟩)
        (fun j ↦ b ⟨j.val+2,by omega⟩) 0 := hasDerivAt_pi.mpr fun j ↦ hb _
    exact HasDerivAt.twoRestart_generalMonicPolynomial_eval ht
  have hJ (x : ℝ) : DifferentiableAt ℝ (fun t ↦ (Jcurve t).eval x) 0 := by
    have hroot : AnalyticAt ℝ (fun t ↦ (F t).1.1) 0 := analyticAt_fst.comp (analyticAt_fst.comp hF)
    let R (t : ℝ) := X - C (F t).1.1
    have hRec : SpectralPolynomialCoeffAnalyticAt R 0 :=
      (show SpectralPolynomialCoeffAnalyticAt (fun _ : ℝ ↦ X) 0 from fun _ ↦ analyticAt_const).sub
        (spectralPolynomialC_coeffAnalyticAt hroot)
    have hPoly : SpectralPolynomialCoeffAnalyticAt Jcurve 0 :=
      (show SpectralPolynomialCoeffAnalyticAt (fun _ : ℝ ↦ Δ) 0 from fun _ ↦ analyticAt_const).divByMonic
        hRec (d := Δ.natDegree + 1) (Eventually.of_forall fun _ ↦ Nat.lt_succ_self _)
          (Eventually.of_forall fun t ↦ isMonicOfDegree_X_sub_one (F t).1.1)
    have hd : ∀ᶠ t in 𝓝 (0 : ℝ), (Jcurve t).natDegree < Δ.natDegree+1 :=
      Eventually.of_forall fun t ↦ by
        unfold Jcurve corePolynomialDividedDifference
        rw [natDegree_divByMonic _ (monic_X_sub_C _)]
        exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_self _)
    exact (hPoly.eval hd (show AnalyticAt ℝ (fun _ : ℝ ↦ x) 0 from analyticAt_const)).differentiableAt
  have hline := signedExternalProductLine s hs ξ w η g hξ hReg
  have hS : S=C (b ⟨1,by omega⟩)+Δ*dH+C (b iU)*corePolynomialDividedDifference Δ a :=
    genericFactorCoordinateDifferential D DPlus Hcurve Jcurve (fun t ↦ (F t).1.2 ⟨1,by omega⟩)
      (fun t ↦ (F t).1.2 iU) P Q p_g q_g dH Δ a _ _ hD₀ hQ₀ hU₀
      (congrArg (corePolynomialDividedDifference Δ) ha₀) (hb _) (hb _) (fun x ↦ (hDeriv x).1)
      (fun x ↦ (hDeriv x).2) hH hJ hline
  obtain ⟨hC,hU,hProjected⟩ := genericExternalFactorProjection s ξ S dH a c Cg (b ⟨1,by omega⟩)
    (b iU) A hξ hΔ hc.ne' hξa hS hExprCore
  refine ⟨(hb iU).congr_deriv hU,?_⟩
  intro x hxa hneg
  have nz : P.eval x*Q.eval x ≠ 0 := hneg ▸ neg_ne_zero.mpr hc.ne'
  have ex := hExpr x hxa (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
  have hv : S.eval x = -(Cg+(Δ.eval x*A x-Δ.eval a*A a)/(x-a)) := by
    change S.eval x = (P.eval x*Q.eval x/c)*(Cg+(Δ.eval x*A x-Δ.eval a*A a)/(x-a)) at ex
    rw [ex,hneg,neg_div,div_self hc.ne',neg_one_mul]
  exact hProjected x hxa hv

end RestartedCG
