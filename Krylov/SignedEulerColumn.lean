module

public import RestartedCG.BareExternalColumnAtCycleStatement
public import Krylov.SignedEulerCoupling
public import RestartedCG.BareExternalRegularity
public import RestartedCG.BareAdjacentCoreRemainders
public import RestartedCG.BareFullReturnAnalyticAtCore

/-! Exact external coupling at a signed cycle, assembled from the two-phase polynomial kernels. Adapted from RestartedCG.BareExternalColumnAtCycle by Matthew J. Colbrook, George Stepaniants and Alex Townsend. -/
@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

def SignedExternalAtCycle : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (g : Fin 2)
    (a c : ℝ) (H : ℝ[X]),
    let w₁ := generalMonicSquaredWeightMap s ξ w
    let P := canonicalMonicPolynomial s ξ w
    let Q := canonicalMonicPolynomial s ξ w₁
    let iU : Fin s := ⟨0,by omega⟩
    let G (t : ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s) ξ w η (fun h ↦ if h = g then t else 0)
    Function.Injective ξ → 0 < c → (∑ i, w i) = 1 →
    (finiteMomentGram s ξ w).det ≠ 0 → (finiteMomentGram s ξ w₁).det ≠ 0 →
    (∀ i, ξ i ≠ a) → (∀ i, ξ i ≠ η g) → η g ≠ a → P.eval a ≠ 0 → Q.eval a ≠ 0 →
    (∀ i, P.eval (ξ i)*Q.eval (ξ i) = c) → (∀ h, P.eval (η h)*Q.eval (η h) = -c) →
    bareCoreFactorCoordinates s (by omega : 2 ≤ s) ξ w = bareCoreFactorState s a 0 c H →
    let b (j : Fin s) := deriv (fun t ↦ (G t).1.2 j) 0
    let A := externalFactorSlope P Q (η g)
    let Δ := Lagrange.nodal Finset.univ ξ
    HasDerivAt (fun t ↦ (G t).1.2 iU) (A a) 0 ∧
      ∀ x : ℝ, x ≠ a → P.eval x*Q.eval x = -c →
        weightedLogTangential s hs Δ c x b + weightedLogNormal Δ c a x * b iU =
          2*((Δ.eval x*A x/c - Δ.eval a*A a/c)/(x-a))

theorem signedExternalAtCycle : SignedExternalAtCycle := by
  intro s hs ξ w η g a c H w₁ P Q iU G hξ hc hMass hG hG₁ hξa hξg hga hPa hQa hCore hExt hChart
  let Δ := Lagrange.nodal Finset.univ ξ
  let nd := Sum.elim ξ η
  let W₀ := bareFullWeights s w 0
  let R := twoRestartUnnormalizedNextWeight s nd W₀
  let e (t : ℝ) (h : Fin 2) := if h = g then t else 0
  have he : AnalyticAt ℝ e 0 := analyticAt_pi_iff.mpr fun h ↦ by
    by_cases hh : h = g
    · simp only [e,if_pos hh]
      exact analyticAt_id
    · simpa [e,hh] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0)
  have he₀ : e 0 = 0 := by ext h; by_cases hh : h = g <;> simp [e,hh]
  have hΔ : Δ.eval a ≠ 0 := by
    rw [show Δ.eval a = ∏ i : Fin (s+2), (a-ξ i) by simp [Δ,Lagrange.nodal,eval_prod]]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hξa i).symm
  have hA : bareCoreRecoveryRoot s ξ w = a := congrArg Prod.fst hChart
  have hU : (bareCoreFactorCoordinates s (by omega : 2 ≤ s) ξ w).2 iU = 0 := by
    rw [hChart]
    rfl
  obtain ⟨hE,hE₁,_⟩ := bareCoreTwoCycle s ξ w c (by omega) hc.ne' hMass hG hG₁ hCore
  have hEpos : 0 < canonicalMonicEnergy s ξ w := hE.symm ▸ hc
  have hE₁pos : 0 < canonicalMonicEnergy s ξ w₁ := hE₁.symm ▸ hc
  have hMom₀ := bareCoreCanonicalMoment s ξ w (by omega) hξ hG hEpos
  have hMom₁ := bareCoreCanonicalMoment s ξ w₁ (by omega) hξ hG₁ hE₁pos
  have hW (i : Fin (s+2)) : w₁ i = w i*(P.eval (ξ i))^2/canonicalMonicEnergy s ξ w := rfl
  have hPdeg : IsMonicOfDegree P s := generalMonicPolynomial_isMonicOfDegree (by omega) _
  have hQdeg : IsMonicOfDegree Q s := generalMonicPolynomial_isMonicOfDegree (by omega) _
  have hdiv := genericCoreDivision s ξ w w₁ P Q (bareCoreRecoveryRoot s ξ w)
    (bareCoreRecoveryRoot s ξ w₁) (canonicalMonicEnergy s ξ w) (canonicalMonicEnergy s ξ w₁)
    hs hξ hPdeg hQdeg hEpos hE₁pos hMom₀ hW hMom₁
  have hA₁ : bareCoreRecoveryRoot s ξ w₁ = a := by
    have hh := hdiv.2.2.2.2.2
    change bareCoreRecoveryRoot s ξ w₁ - bareCoreRecoveryRoot s ξ w =
      (bareCoreFactorCoordinates s (by omega : 2 ≤ s) ξ w).2 iU *
      Δ.eval (bareCoreRecoveryRoot s ξ w) / canonicalMonicEnergy s ξ w₁ at hh
    rw [hU,hA,zero_mul,zero_div] at hh
    linarith only [hh]
  obtain ⟨hFullG,hFullP,hFullE,hFullW₁⟩ := bareZeroExtension s ξ w η
  obtain ⟨hFullG₁,hFullQ,_,_⟩ := bareZeroExtension s ξ w₁ η
  have hFullG' : (finiteMomentGram s nd W₀).det ≠ 0 := by
    change (finiteMomentGram s (Sum.elim ξ η) (bareFullWeights s w 0)).det ≠ 0
    rw [hFullG]
    exact hG
  have hHfull : canonicalMonicEnergy s nd W₀ = c := hFullE.trans hE
  have hGfull₁ : (finiteMomentGram s nd (generalMonicSquaredWeightMap s nd W₀)).det ≠ 0 := by
    change (finiteMomentGram s (Sum.elim ξ η) (generalMonicSquaredWeightMap s (Sum.elim ξ η) (bareFullWeights s w 0))).det ≠ 0
    rw [hFullW₁,hFullG₁]
    exact hG₁
  have hRawG : (finiteMomentGram s nd R).det ≠ 0 :=
    bareRawGramDetNonzero s nd W₀ (hHfull.symm ▸ hc.ne') hGfull₁
  have hRadial : (fun i ↦ c⁻¹*R i) = bareFullWeights s w₁ 0 := by
    rw [← hFullW₁]
    funext i
    change c⁻¹*R i = R i/canonicalMonicEnergy s nd W₀
    rw [hHfull,div_eq_mul_inv,mul_comm]
  have hRawG' : (finiteMomentGram s nd (fun i ↦ c⁻¹*R i)).det ≠ 0 := by
    rw [hRadial,hFullG₁]
    exact hG₁
  have hRawQ : canonicalMonicPolynomial s nd R = Q := by
    have hCQ : canonicalMonicPolynomial s nd (bareFullWeights s w₁ 0) = Q := hFullQ
    rw [← hCQ,← hRadial]
    unfold canonicalMonicPolynomial
    rw [generalMonicCoefficients_const_mul (inv_ne_zero hc.ne') hRawG hRawG']
  have hRawMass (i : Fin (s+2)) : R (.inl i)/c = w₁ i := by
    have hh := congrFun hRadial (.inl i)
    rw [div_eq_mul_inv,mul_comm]
    simpa [bareFullWeights] using hh
  have hMom₀' (i : Fin (s+2)) : w i * P.eval (ξ i) = c*(ξ i-a)/Δ.derivative.eval (ξ i) := by
    simpa only [hE,hA] using hMom₀ i
  have hMom₁' (i : Fin (s+2)) : w₁ i * Q.eval (ξ i) = c*(ξ i-a)/Δ.derivative.eval (ξ i) := by
    have hh := hMom₁ i
    change w₁ i * Q.eval (ξ i) = canonicalMonicEnergy s ξ w₁ * (ξ i-bareCoreRecoveryRoot s ξ w₁)/Δ.derivative.eval (ξ i) at hh
    have he : canonicalMonicEnergy s ξ w₁ = c := hE₁
    rwa [he,hA₁] at hh
  obtain ⟨hGF,hG₀,_⟩ := bareFullReturnAnalyticAtCore ℝ s (by omega)
    (fun _ : ℝ ↦ ξ) (fun _ : ℝ ↦ w) (fun _ : ℝ ↦ η) e 0 c
    (fun _ ↦ analyticAt_const) (fun _ ↦ analyticAt_const) (fun _ ↦ analyticAt_const)
    (analyticAt_pi_iff.mp he) he₀ hMass hc.ne' hG hG₁ hCore hExt
  have hG₀' : G 0 = (bareCoreFactorState s a 0 c H,0) := hG₀.trans (congrArg (fun r ↦ (r,0)) hChart)
  have hRegular := bareExternalRegularity ℝ s (by omega) ξ w η e 0 c he he₀ hc hMass hG hG₁ hCore
  have hraw := signedExternalCoupling s hs ξ w η g a c
    hξ hΔ hc hMass hξa hξg hga
  dsimp only at hraw
  rw [show canonicalMonicPolynomial s (Sum.elim ξ η) (bareFullWeights s w 0) = P from hFullP] at hraw
  have hQeq : canonicalMonicPolynomial s (Sum.elim ξ η)
      (twoRestartUnnormalizedNextWeight s (Sum.elim ξ η) (bareFullWeights s w 0)) = Q := hRawQ
  rw [hQeq] at hraw
  apply hraw hPa hQa hFullG' hRawG hCore (hExt g) hMom₀' _ _
    _ hGF hRegular
  · intro i
    change R (.inl i)/c * Q.eval (ξ i) = _
    rw [hRawMass]
    exact hMom₁' i
  · change (G 0).1.1 = a
    rw [hG₀']
    rfl
  · change (G 0).1.2 iU = 0
    rw [hG₀']
    rfl

end RestartedCG
