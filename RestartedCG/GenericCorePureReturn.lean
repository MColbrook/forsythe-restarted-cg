module

public import RestartedCG.GenericCorePureReturnStatement
public import RestartedCG.GenericCoreDivision
public import RestartedCG.GenericCoreQuadraticCoefficients
public import RestartedCG.GenericCoreQuadraticFactorChange
public import RestartedCG.GenericCoreQuadraticScalarChange
public import ProofProject.CanonicalTranslation

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericCorePureReturn : GenericCorePureReturn := by
  intro s ξ w wPlus wNext d dPlus a aPlus aNext ν CPlus CNext Δ D DPlus DNext Q QPlus U UPlus H HPlus
    dd G b R T URem J E K A hs hξ hν hC hCNext hG hMass hFirst0 hFirst1 hFirst2 hMap0 hMap1 hOrth hEnergy1 hEnergy2
  have hD : IsMonicOfDegree D s := generalMonicPolynomial_isMonicOfDegree (by omega) _
  have hDPlus : IsMonicOfDegree DPlus s := generalMonicPolynomial_isMonicOfDegree (by omega) _
  have hDNext : IsMonicOfDegree DNext s := generalMonicPolynomial_isMonicOfDegree (by omega) _
  have hΔ : IsMonicOfDegree Δ (s + 2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  obtain ⟨_, _, _, _, hProd0, hShift0⟩ :=
    genericCoreDivision s ξ w wPlus D DPlus a aPlus ν CPlus hs hξ hD hDPlus hν hC hFirst0 hMap0 hFirst1
  obtain ⟨_, _, _, _, hProd1, hShift1⟩ :=
    genericCoreDivision s ξ wPlus wNext DPlus DNext aPlus aNext CPlus CNext
      hs hξ hDPlus hDNext hC hCNext hFirst1 hMap1 hFirst2
  have hErr (i : Fin (s + 2)) : D.eval (ξ i) * DPlus.eval (ξ i) - CPlus = U * dd.eval (ξ i) := by
    have hZero : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    change D * DPlus = C CPlus + Δ * H + C U * dd at hProd0
    rw [show D.eval (ξ i) * DPlus.eval (ξ i) = (D * DPlus).eval (ξ i) by rw [eval_mul], hProd0]
    simp [hZero]
  have hOrth1 (j : Fin s) : (∑ i, wPlus i * DPlus.eval (ξ i) * ξ i ^ (j : ℕ)) = 0 := by
    simpa only [eval_pow, eval_X] using hOrth (X ^ (j : ℕ)) (by rw [natDegree_X_pow]; exact j.isLt)
  have hCoeff : generalMonicCoefficients s ξ wNext - d = U^2 • G⁻¹.mulVec b :=
    genericCoreQuadraticCoefficients s ξ w wPlus wNext d DPlus a U ν CPlus hξ hν.ne' hC.ne'
      hG hFirst0 hMap0 hMap1 hOrth1 hErr
  have hDisplacement : DNext - D = U^2 • R := by
    apply Polynomial.funext
    intro t
    change (generalMonicPolynomial s (generalMonicCoefficients s ξ wNext) - generalMonicPolynomial s d).eval t = _
    rw [eval_sub, generalMonicPolynomial_eval, generalMonicPolynomial_eval, generalMonicEval_sub,
      hCoeff, eval_smul, smul_eq_mul]
    simp only [R, twoRestartLowerVariationPolynomial_eval, lowerPolynomialEval, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨hH, hU⟩ := genericCoreQuadraticFactorChange s Δ D DPlus DNext H HPlus R a aPlus U UPlus CPlus CNext
    hΔ hProd0 hProd1 hDisplacement
  have hMean : ∑ i, wPlus i * (DPlus.eval (ξ i) * DNext.eval (ξ i)) = CPlus := by
    have hLower : (DNext - DPlus).natDegree < s := hDNext.natDegree_sub_lt (by omega) hDPlus
    have hh := hOrth (DNext - DPlus) hLower
    simp only [eval_sub, mul_sub, Finset.sum_sub_distrib] at hh
    have hSqr : (∑ i, wPlus i * DPlus.eval (ξ i) * DPlus.eval (ξ i)) = CPlus := by
      rw [← hEnergy1]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hSqr] at hh
    have hReassoc : (∑ i, wPlus i * (DPlus.eval (ξ i) * DNext.eval (ξ i))) =
        ∑ i, wPlus i * DPlus.eval (ξ i) * DNext.eval (ξ i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hReassoc]
    exact sub_eq_zero.mp hh
  have hEnergy : CNext = (∑ i, wPlus i * (DPlus.eval (ξ i) * DNext.eval (ξ i))^2) / CPlus := by
    rw [← hEnergy2, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [hMap1]
    ring
  have ⟨hE, hA⟩ := genericCoreQuadraticScalarChange s ξ wPlus Δ D DPlus DNext R a aPlus aNext
    U UPlus CPlus CNext URem hC.ne' hCNext.ne' hMass hMean hEnergy hErr hDisplacement hU hShift0 hShift1
  exact ⟨hDisplacement, hH, hU, hE, hA⟩

end RestartedCG
