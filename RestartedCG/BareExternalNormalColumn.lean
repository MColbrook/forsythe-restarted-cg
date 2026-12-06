module

public import RestartedCG.BareExternalNormalColumnStatement
public import RestartedCG.BareCoreNormalCoordinateJet
public import RestartedCG.BareExternalLineCoreIdentity
public import RestartedCG.BareAdjacentCoreRemainders
public import RestartedCG.BareFullReturnAnalyticAtCore

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

private theorem bareExternalLineZeroExtension (s : ℕ) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) :
    let nodes := Sum.elim ξ η
    let W := bareFullWeights s w 0
    finiteMomentGram s nodes W = finiteMomentGram s ξ w ∧
      canonicalMonicPolynomial s nodes W = canonicalMonicPolynomial s ξ w ∧
      canonicalMonicEnergy s nodes W = canonicalMonicEnergy s ξ w ∧
      generalMonicSquaredWeightMap s nodes W =
        bareFullWeights s (generalMonicSquaredWeightMap s ξ w) 0 := by
  intro nodes W
  have hW₀ (i : Fin (s+2)) : W (.inl i) = w i := by simp [W, bareFullWeights]
  have hW₁ (j : Fin 2) : W (.inr j) = 0 := rfl
  have hG : finiteMomentGram s nodes W = finiteMomentGram s ξ w := by
    ext i j
    simp only [finiteMomentGram, Fintype.sum_sum_type, hW₀, hW₁, zero_mul, Finset.sum_const_zero, add_zero, nodes, Sum.elim_inl]
  have hTail : generalMonicMomentTail s nodes W = generalMonicMomentTail s ξ w := by
    funext j
    simp only [generalMonicMomentTail, Fintype.sum_sum_type, hW₀, hW₁, zero_mul, Finset.sum_const_zero,
      add_zero, nodes, Sum.elim_inl]
  have hP : canonicalMonicPolynomial s nodes W = canonicalMonicPolynomial s ξ w := by
    simp only [canonicalMonicPolynomial, generalMonicCoefficients, hG, hTail]
  have hE : canonicalMonicEnergy s nodes W = canonicalMonicEnergy s ξ w := by
    simp only [canonicalMonicEnergy, hP, Fintype.sum_sum_type, hW₀, hW₁, zero_mul, Finset.sum_const_zero,
      add_zero, nodes, Sum.elim_inl]
  refine ⟨hG, hP, hE, ?_⟩
  funext i
  cases i with
  | inl j => simp [generalMonicSquaredWeightMap, hP, hE, nodes, hW₀, bareFullWeights]
  | inr j => simp [generalMonicSquaredWeightMap, hW₁, bareFullWeights]

theorem bareExternalNormalColumn : BareExternalNormalColumn := by
  intro s hs ξ w η g a S Cg Ag nd Δ w₀ z e W W₁ W₂ V V₁ F iU G D DPlus
    hξ hΔ ha₀ hU₀ hF hS hSn hRegular
  let A (t : ℝ) := (F t).1.1
  let U (t : ℝ) := (F t).1.2 iU
  let Ccurve (t : ℝ) := canonicalMonicEnergy s ξ (V₁ t)
  have hA : AnalyticAt ℝ A 0 := analyticAt_fst.comp (analyticAt_fst.comp hF)
  have hU : DifferentiableAt ℝ U 0 :=
    ((analyticAt_pi_iff.mp (analyticAt_snd.comp (analyticAt_fst.comp hF))) iU).differentiableAt
  have hSn' (i : Fin (s+2)) : S.eval (ξ i) = Cg + Ag *
      (corePolynomialDividedDifference Δ (A 0)).eval (ξ i) := by rw [show A 0 = a from ha₀]; exact hSn i
  have hΔ' : Δ.eval (A 0) ≠ 0 := by rw [show A 0 = a from ha₀]; exact hΔ
  have hNodes : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (D t).eval (ξ i)*(DPlus t).eval (ξ i) =
      Ccurve t + U t*(corePolynomialDividedDifference Δ (A t)).eval (ξ i) := by
    filter_upwards [hRegular] with t ht
    intro i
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
    obtain ⟨hVfullD,hDP,hVfullE,hVfullStep⟩ := bareExternalLineZeroExtension s ξ (V t) η
    obtain ⟨hVfullD₁,hDPlusP,_,_⟩ := bareExternalLineZeroExtension s ξ (V₁ t) η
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
    have hd := (genericCoreDivision s ξ (V t) (V₁ t) P Q (A t) a₁
      (canonicalMonicEnergy s ξ (V t)) (Ccurve t) hs hξ hPdeg hQdeg hV hV₁ hMom₀ hWstep hMom₁).2.2.2.2.1
    have hn := congrArg (fun R : ℝ[X] ↦ R.eval (ξ i)) hd
    have hz : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    rw [hP,hQ]
    simp only [eval_mul,eval_add,eval_C] at hn
    have hz' : (Lagrange.nodal Finset.univ ξ).eval (ξ i) = 0 := hz
    rw [hz',zero_mul,add_zero] at hn
    exact hn

  exact bareCoreNormalCoordinateJet s ξ A U Ccurve D DPlus S Cg Ag hξ
    hΔ' hU₀ hA hU hS hSn' hNodes

end RestartedCG
