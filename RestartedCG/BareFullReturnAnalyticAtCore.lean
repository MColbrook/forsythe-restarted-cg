module

public import RestartedCG.BareFullReturnAnalyticAtCoreStatement
public import RestartedCG.BareFullFactorReturnAnalytic
public import RestartedCG.BareCoreFactorChartAnalytic

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

private theorem barePhaseEnergyOfConstantProduct
    {s : ℕ} (ξ y : Fin (s+2) → ℝ) (Q : ℝ[X]) (c : ℝ)
    (hs : 0 < s) (hMass : ∑ i, y i = 1)
    (hG : (finiteMomentGram s ξ y).det ≠ 0) (hQ : IsMonicOfDegree Q s)
    (hProduct : ∀ i, (canonicalMonicPolynomial s ξ y).eval (ξ i) * Q.eval (ξ i) = c) :
    canonicalMonicEnergy s ξ y = c := by
  let P := canonicalMonicPolynomial s ξ y
  have hP : IsMonicOfDegree P s := generalMonicPolynomial_isMonicOfDegree hs _
  have hOrth := canonicalMonicPolynomial_orthogonal_polynomial hG
    (hQ.natDegree_sub_lt hs.ne' hP)
  change (∑ i, y i * P.eval (ξ i) * (Q-P).eval (ξ i)) = 0 at hOrth
  simp only [eval_sub, mul_sub, Finset.sum_sub_distrib] at hOrth
  have hEnergy : canonicalMonicEnergy s ξ y = ∑ i, y i * P.eval (ξ i) * P.eval (ξ i) := by
    simp only [canonicalMonicEnergy, P, pow_two, mul_assoc]
  rw [hEnergy, ← sub_eq_zero.mp hOrth]
  calc
    _ = ∑ i, y i * c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, hProduct]
    _ = c := by rw [← Finset.sum_mul, hMass, one_mul]

theorem bareCoreTwoCycle : BareCoreTwoCycle := by
  intro s ξ w c wPlus P Q hs hc hMass hG hGPlus hProd
  have hP : IsMonicOfDegree P s := generalMonicPolynomial_isMonicOfDegree hs _
  have hQ : IsMonicOfDegree Q s := generalMonicPolynomial_isMonicOfDegree hs _
  have hEnergy : canonicalMonicEnergy s ξ w = c :=
    barePhaseEnergyOfConstantProduct ξ w Q c hs hMass hG hQ hProd
  have hMassPlus : ∑ i, wPlus i = 1 := by
    dsimp only [wPlus, generalMonicSquaredWeightMap]
    rw [← Finset.sum_div]
    change canonicalMonicEnergy s ξ w / canonicalMonicEnergy s ξ w = 1
    rw [hEnergy, div_self hc]
  have hEnergyPlus : canonicalMonicEnergy s ξ wPlus = c :=
    barePhaseEnergyOfConstantProduct ξ wPlus P c hs hMassPlus hGPlus hP
      (fun i ↦ (mul_comm _ _).trans (hProd i))
  refine ⟨hEnergy, hEnergyPlus, ?_⟩
  funext i
  change wPlus i * Q.eval (ξ i)^2 / canonicalMonicEnergy s ξ wPlus = _
  rw [hEnergyPlus]
  change (w i * P.eval (ξ i)^2 / canonicalMonicEnergy s ξ w) * Q.eval (ξ i)^2 / c = _
  rw [hEnergy]
  calc
    _ = w i * (P.eval (ξ i)*Q.eval (ξ i))^2 / c^2 := by ring
    _ = _ := by rw [hProd]; exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

/-- Extend a core measure by two zero masses. This preserves its moment
Gram, monic polynomial, energy and the resulting step. -/
theorem bareZeroExtension (s : ℕ) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) :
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

theorem bareExternalMassMultiplier_identity (s : ℕ) (hs : 2 ≤ s)
    (ξ w : Fin (s+2) → ℝ) (η e : Fin 2 → ℝ) (h : Fin 2) :
    (bareFullFactorReturn s hs ξ w η e).2 h = e h * bareExternalMassMultiplier s ξ w η e h := by
  simp only [bareFullFactorReturn, bareExternalMassMultiplier, generalMonicSquaredWeightMap]
  simp only [bareFullWeights, Sum.elim_inr, div_eq_mul_inv, mul_inv_rev]
  ring

theorem bareFullReturnAnalyticAtCore : BareFullReturnAnalyticAtCore := by
  intro E _ _ s hs ξ w η e p c wPlus P Q hξ hw hη he hzero hMass hc hG hGPlus hProd hExt
  let nodes (x : E) := Sum.elim (ξ x) (η x)
  let W (x : E) := bareFullWeights s (w x) (e x)
  let W₁ (x : E) := generalMonicSquaredWeightMap s (nodes x) (W x)
  let W₂ (x : E) := generalMonicSquaredWeightMap s (nodes x) (W₁ x)
  let V (x : E) := bareNormalizedCore s (W₂ x)
  obtain ⟨hE, hEPlus, hCycle⟩ := bareCoreTwoCycle s (ξ p) (w p) c (by omega) hc hMass hG hGPlus hProd
  obtain ⟨hG0, hP0, hE0, hStep0⟩ := bareZeroExtension s (ξ p) (w p) (η p)
  obtain ⟨hG1, hP1, hE1, hStep1⟩ := bareZeroExtension s (ξ p) wPlus (η p)
  have hW0 : W p = bareFullWeights s (w p) 0 := by simp [W, hzero]
  have hW₁0 : W₁ p = bareFullWeights s wPlus 0 := by
    change generalMonicSquaredWeightMap s (nodes p) (W p) = _
    rw [hW0]
    exact hStep0
  have hW₂0 : W₂ p = bareFullWeights s (w p) 0 := by
    change generalMonicSquaredWeightMap s (nodes p) (W₁ p) = _
    rw [hW₁0]
    exact hStep1.trans (congrArg (fun v ↦ bareFullWeights s v 0) hCycle)
  have hV0 : V p = w p := by
    funext i
    simp [V, bareNormalizedCore, hW₂0, bareFullWeights, hMass]
  have hFullG : (finiteMomentGram s (nodes p) (W p)).det ≠ 0 := by rw [hW0,hG0]; exact hG
  have hFullG1 : (finiteMomentGram s (nodes p) (W₁ p)).det ≠ 0 := by rw [hW₁0,hG1]; exact hGPlus
  have hFullE : canonicalMonicEnergy s (nodes p) (W p) = c := by rw [hW0,hE0]; exact hE
  have hFullE1 : canonicalMonicEnergy s (nodes p) (W₁ p) = c := by rw [hW₁0,hE1]; exact hEPlus
  have hEne : canonicalMonicEnergy s (nodes p) (W p) ≠ 0 := by rw [hFullE]; exact hc
  have hE1ne : canonicalMonicEnergy s (nodes p) (W₁ p) ≠ 0 := by rw [hFullE1]; exact hc
  have hCoreMass : (∑ j : Fin (s+2), W₂ p (.inl j)) ≠ 0 := by
    simp [hW₂0, bareFullWeights, hMass]
  have hVG : (finiteMomentGram s (ξ p) (V p)).det ≠ 0 := by rw [hV0]; exact hG
  have hVGPlus : (finiteMomentGram s (ξ p) (generalMonicSquaredWeightMap s (ξ p) (V p))).det ≠ 0 := by
    rw [hV0]; exact hGPlus
  have hVH : canonicalMonicEnergy s (ξ p) (V p) ≠ 0 := by rw [hV0, hE]; exact hc
  refine ⟨bareFullFactorReturnAnalytic E s hs ξ w η e p hξ hw hη he
      hFullG hEne hFullG1 hE1ne hCoreMass hVG hVGPlus hVH, ?_, ?_⟩
  · change (bareCoreFactorCoordinates s hs (ξ p) (V p), fun h ↦ W₂ p (.inr h)) = _
    simp [hV0, hW₂0, bareFullWeights]
    rfl
  · intro h
    have hNodes (i : BareFullNodes s) : AnalyticAt ℝ (fun x ↦ nodes x i) p := by
      cases i with
      | inl i => exact hξ i
      | inr j => exact hη j
    have hRemaining : AnalyticAt ℝ (fun x ↦ 1 - ∑ j, e x j) p :=
      analyticAt_const.sub (Finset.univ.analyticAt_fun_sum fun j _ ↦ he j)
    have hW (i : BareFullNodes s) : AnalyticAt ℝ (fun x ↦ W x i) p := by
      cases i with
      | inl i => exact hRemaining.mul (hw i)
      | inr j => exact he j
    have ⟨hEnergy, hFirst⟩ := bareMonicEnergyAndWeightAnalytic s nodes W p hNodes hW hFullG hEne
    have hFirstCoord := analyticAt_pi_iff.mp hFirst
    have ⟨hEnergy1, _⟩ := bareMonicEnergyAndWeightAnalytic s nodes W₁ p hNodes hFirstCoord hFullG1 hE1ne
    have hEvalP := analyticAt_canonicalMonicPolynomial_comp_eval s nodes W
      (fun x ↦ η x h) hNodes hW (hη h) hFullG
    have hEvalQ := analyticAt_canonicalMonicPolynomial_comp_eval s nodes W₁
      (fun x ↦ η x h) hNodes hFirstCoord (hη h) hFullG1
    refine ⟨((hEvalP.mul hEvalQ).pow 2).div (hEnergy.mul hEnergy1)
      (mul_ne_zero hEne hE1ne), ?_⟩
    change ((canonicalMonicPolynomial s (nodes p) (W p)).eval (η p h) *
      (canonicalMonicPolynomial s (nodes p) (W₁ p)).eval (η p h))^2 /
        (canonicalMonicEnergy s (nodes p) (W p) * canonicalMonicEnergy s (nodes p) (W₁ p)) = 1
    rw [hFullE,hFullE1,hW0,hW₁0,hP0,hP1,hExt]
    field_simp [hc]

/-- The zero-external face is the core-only two-step return. -/
theorem bareFullFactorReturn_zero (s : ℕ) (hs : 2 ≤ s)
    (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ)
    (hn : canonicalMonicEnergy s ξ (generalMonicSquaredWeightMap s ξ w) ≠ 0) :
    bareFullFactorReturn s hs ξ w η 0 =
      (bareCoreFactorCoordinates s hs ξ
        (generalMonicSquaredWeightMap s ξ (generalMonicSquaredWeightMap s ξ w)), 0) := by
  let w₁ := generalMonicSquaredWeightMap s ξ w
  let w₂ := generalMonicSquaredWeightMap s ξ w₁
  have hMass : ∑ i, w₂ i = 1 := by
    dsimp only [w₂, generalMonicSquaredWeightMap]
    rw [← Finset.sum_div]
    change canonicalMonicEnergy s ξ w₁ / canonicalMonicEnergy s ξ w₁ = 1
    exact div_self hn
  have hCore : bareNormalizedCore s (bareFullWeights s w₂ 0) = w₂ := by
    funext i
    simp [bareNormalizedCore, bareFullWeights, hMass]
  have h₀ := (bareZeroExtension s ξ w η).2.2.2
  have h₁ := (bareZeroExtension s ξ w₁ η).2.2.2
  dsimp only [bareFullFactorReturn]
  rw [h₀, h₁, hCore]
  rfl

/-- On the zero-external face the external multiplier uses the two
canonical core polynomials and their monic energies. -/
theorem bareExternalMassMultiplier_zero (s : ℕ) (ξ w : Fin (s+2) → ℝ)
    (η : Fin 2 → ℝ) (h : Fin 2) :
    bareExternalMassMultiplier s ξ w η 0 h =
      ((canonicalMonicPolynomial s ξ w).eval (η h) *
        (canonicalMonicPolynomial s ξ (generalMonicSquaredWeightMap s ξ w)).eval (η h))^2 /
      (canonicalMonicEnergy s ξ w * canonicalMonicEnergy s ξ (generalMonicSquaredWeightMap s ξ w)) := by
  let w₁ := generalMonicSquaredWeightMap s ξ w
  obtain ⟨_, hP, hE, hW₁⟩ := bareZeroExtension s ξ w η
  obtain ⟨_, hQ, hE₁, _⟩ := bareZeroExtension s ξ w₁ η
  dsimp only [bareExternalMassMultiplier]
  rw [hW₁,hP,hE,hQ,hE₁]

end RestartedCG
