module
public import RestartedCG.BareExternalNormalColumn
public import RestartedCG.GenericFactorCoordinateDifferential
public import RestartedCG.GenericExternalFactorProjection
public import RestartedCG.SourceWeightedExpansion

/-! The full factor product of the normalized signed core after an external insertion.
Adapted from RestartedCG.BareExternalNormalColumn by Matthew J. Colbrook,
George Stepaniants and Alex Townsend. -/
@[expose] public section
namespace RestartedCG
open Polynomial Filter ProofProject
open scoped Topology

theorem signedExternalProductLine (s : ℕ) (hs : 4 ≤ s) (ξ w : Fin (s+2) → ℝ)
    (η : Fin 2 → ℝ) (g : Fin 2) :
    let nd := Sum.elim ξ η
    let Δ := Lagrange.nodal Finset.univ ξ
    let w₀ := bareFullWeights s w 0
    let z := (Sum.inr g : BareFullNodes s)
    let e (t : ℝ) (h : Fin 2) := if h = g then t else 0
    let W (t : ℝ) := bareFullWeights s w (e t)
    let W₁ (t : ℝ) := generalMonicSquaredWeightMap s nd (W t)
    let W₂ (t : ℝ) := generalMonicSquaredWeightMap s nd (W₁ t)
    let V (t : ℝ) := bareNormalizedCore s (W₂ t)
    let V₁ (t : ℝ) := generalMonicSquaredWeightMap s ξ (V t)
    let F (t : ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s) ξ w η (e t)
    let iU : Fin s := ⟨0,by omega⟩
    let G (t : ℝ) := genericNormalizedReturnedCore s nd w₀ z t
    let D (t : ℝ) := canonicalMonicPolynomial s nd (G t)
    let DPlus (t : ℝ) := canonicalMonicPolynomial s nd (twoRestartUnnormalizedNextWeight s nd (G t))
    Function.Injective ξ →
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
    ∀ᶠ t in 𝓝 (0 : ℝ), D t * DPlus t = C ((F t).1.2 ⟨1,by omega⟩) +
      Δ * twoRestartPhaseFactorStateH (by omega : 2 ≤ s) (F t).1 +
      C ((F t).1.2 iU) * corePolynomialDividedDifference Δ (F t).1.1 := by
  intro nd Δ w₀ z e W W₁ W₂ V V₁ F iU G D DPlus hξ hRegular
  let A (t : ℝ) := (F t).1.1
  let Ccurve (t : ℝ) := canonicalMonicEnergy s ξ (V₁ t)
  filter_upwards [hRegular] with t ht
  have ht' : canonicalMonicEnergy s nd (W t) ≠ 0 ∧
    canonicalMonicEnergy s nd (W₁ t) ≠ 0 ∧
    (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (W t))).det ≠ 0 ∧
    (finiteMomentGram s nd (W₁ t)).det ≠ 0 ∧
    0 < canonicalMonicEnergy s ξ (V t) ∧
    0 < canonicalMonicEnergy s ξ (V₁ t) ∧
    (finiteMomentGram s ξ (V t)).det ≠ 0 ∧
    (finiteMomentGram s ξ (V₁ t)).det ≠ 0 ∧
    (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (bareFullWeights s (V t) 0))).det ≠ 0 := ht
  obtain ⟨hE,hE₁,hRaw,hGram₁,hV,hV₁,hVD,hVD₁,hVrawD⟩ := ht'
  have hLine : bareFullWeights s (V t) 0 = G t :=
    bareExternalLineCoreIdentity s ξ w η g t hE hE₁ hRaw hGram₁
  obtain ⟨hVfullD,hDP,hVfullE,hVfullStep⟩ := bareZeroExtension s ξ (V t) η
  obtain ⟨hVfullD₁,hDPlusP,_,_⟩ := bareZeroExtension s ξ (V₁ t) η
  have hP : D t = canonicalMonicPolynomial s ξ (V t) := by
    change canonicalMonicPolynomial s nd (G t) = _
    rw [← hLine]
    exact hDP
  let R := twoRestartUnnormalizedNextWeight s nd (bareFullWeights s (V t) 0)
  let ν := canonicalMonicEnergy s nd (bareFullWeights s (V t) 0)
  have hν : ν ≠ 0 := by
    change canonicalMonicEnergy s (Sum.elim ξ η) (bareFullWeights s (V t) 0) ≠ 0
    rw [hVfullE]
    exact hV.ne'
  have hScale : bareFullWeights s (V₁ t) 0 = (fun j ↦ ν⁻¹ * R j) := by
    rw [← hVfullStep]
    funext j
    change R j / ν = ν⁻¹ * R j
    rw [div_eq_mul_inv,mul_comm]
  have hScaled : (finiteMomentGram s nd (fun j ↦ ν⁻¹ * R j)).det ≠ 0 := by
    rw [← hScale]
    rwa [hVfullD₁]
  have hQ : DPlus t = canonicalMonicPolynomial s ξ (V₁ t) := by
    change canonicalMonicPolynomial s nd (twoRestartUnnormalizedNextWeight s nd (G t)) = _
    rw [← hLine,← hDPlusP]
    change canonicalMonicPolynomial s nd R = _
    rw [hScale]
    unfold canonicalMonicPolynomial
    rw [generalMonicCoefficients_const_mul (inv_ne_zero hν) hVrawD hScaled]
  let P := canonicalMonicPolynomial s ξ (V t)
  let Q := canonicalMonicPolynomial s ξ (V₁ t)
  let a₁ := bareCoreRecoveryRoot s ξ (V₁ t)
  have hPdeg : IsMonicOfDegree P s := generalMonicPolynomial_isMonicOfDegree (by omega) _
  have hQdeg : IsMonicOfDegree Q s := generalMonicPolynomial_isMonicOfDegree (by omega) _
  have hMom₀ := bareCoreCanonicalMoment s ξ (V t) (by omega) hξ hVD hV
  have hMom₁ := bareCoreCanonicalMoment s ξ (V₁ t) (by omega) hξ hVD₁ hV₁
  have hWstep (i : Fin (s+2)) : V₁ t i = V t i * (P.eval (ξ i))^2 /
      canonicalMonicEnergy s ξ (V t) := rfl
  have hc := genericCoreDivision s ξ (V t) (V₁ t) P Q (A t) a₁
    (canonicalMonicEnergy s ξ (V t)) (Ccurve t) hs hξ hPdeg hQdeg hV hV₁ hMom₀ hWstep hMom₁
  have hH : IsMonicOfDegree (twoRestartPhaseFactorH Δ (A t) P Q) (s-2) := hc.2.2.1
  have hH' : twoRestartPhaseFactorStateH (by omega : 2 ≤ s) (F t).1 =
      twoRestartPhaseFactorH Δ (A t) P Q :=
    twoRestartPhaseFactorStateH_coordinates hs Δ (A t) P Q hH
  have hC' : (F t).1.2 ⟨1,by omega⟩ = Ccurve t := by
    change (((X-C (A t))*P*Q) %ₘ Δ).coeff 1 = _
    rw [hc.1]
    simp [mul_sub]
  rw [hP,hQ,hC',hH']
  exact hc.2.2.2.2.1


end RestartedCG