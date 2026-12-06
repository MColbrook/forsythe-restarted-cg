module

public import RestartedCG.GenericExternalReturnedFactorJetStatement
public import RestartedCG.GenericActualReturnedMonicJets
public import RestartedCG.GenericExternalMonicJets
public import RestartedCG.GenericExternalKernelFormula
public import RestartedCG.GenericExternalFactorProduct
public import ProofProject.CanonicalTranslation

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericExternalReturnedFactorJet : GenericExternalReturnedFactorJet := by
  intro s ξ w₀ η g a c nodes w z wRaw wQ P Q Δ h K_P K_Q p_g q_g S_g C_g A_g W
    hs hc hξ hMass hxa hxh hha hPa hQa hDetP hDetQ hCore hExt hWP hWQ
  have hPg : P.eval h ≠ 0 := by
    intro hh
    rw [hh, zero_mul] at hExt
    exact hc.ne' (by linarith only [hExt])
  have hQg : Q.eval h ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hExt
    exact hc.ne' (by linarith only [hExt])
  have hP : IsMonicOfDegree P s := generalMonicPolynomial_isMonicOfDegree hs _
  have hQ : IsMonicOfDegree Q s := generalMonicPolynomial_isMonicOfDegree hs _
  have hAllMass : ∑ i, w i = 1 := by
    rw [Fintype.sum_sum_type]
    simpa only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero] using hMass
  have hAllCore (i : Sum (Fin (s+2)) (Fin 2)) (hi : w i ≠ 0) :
      P.eval (nodes i) * Q.eval (nodes i) = c := by
    cases i with
    | inl j => exact hCore j
    | inr j => exact False.elim (hi rfl)
  have hPlusZero (j : Fin 2) : wRaw (Sum.inr j) = 0 := by
    simp only [wRaw, twoRestartUnnormalizedNextWeight, w, Sum.elim_inr, zero_mul]
  have hZero : w z = 0 := rfl
  obtain ⟨hPKdeg, hPK, hPMoment⟩ :=
    genericExternalKernelFormula s ξ w₀ P a h c hs hξ hP hxa hxh hha hPa hPg hc.ne' hWP
  obtain ⟨hQKdeg, hQK, hQMoment⟩ :=
    genericExternalKernelFormula s ξ wQ Q a h c hs hξ hQ hxa hxh hha hQa hQg hc.ne' hWQ
  have hAllPMoment (j : Fin s) : ∑ i, w i * K_P.eval (nodes i) * nodes i ^ (j : ℕ) = h ^ (j : ℕ) := by
    rw [Fintype.sum_sum_type]
    simpa only [w, nodes, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
      eval_pow, eval_X] using hPMoment (X ^ (j : ℕ)) (by rw [natDegree_X_pow]; exact j.isLt)
  let wQfull (i : Sum (Fin (s+2)) (Fin 2)) := wRaw i / c
  have hAllQMoment (j : Fin s) : ∑ i, wQfull i * K_Q.eval (nodes i) * nodes i ^ (j : ℕ) = h ^ (j : ℕ) := by
    rw [Fintype.sum_sum_type]
    have hz (j : Fin 2) : wQfull (Sum.inr j) = 0 := by dsimp only [wQfull]; rw [hPlusZero, zero_div]
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    change (∑ i, wQ i * K_Q.eval (ξ i) * ξ i ^ (j : ℕ)) = h ^ (j : ℕ)
    simpa only [eval_pow, eval_X] using hQMoment (X ^ (j : ℕ)) (by rw [natDegree_X_pow]; exact j.isLt)
  have hGram : (finiteMomentGram s nodes wQfull).det ≠ 0 := by
    have he : finiteMomentGram s nodes wQfull = c⁻¹ • finiteMomentGram s nodes wRaw := by
      ext i j
      simp only [finiteMomentGram, Matrix.smul_apply, smul_eq_mul, wQfull, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc.ne')) hDetQ
  obtain ⟨KP, KQ, hKPdeg, hKQdeg, hKPM, hKQM, hPjet, hQjet, hpOut, hqOut⟩ :=
    genericExternalMonicJets (Sum (Fin (s+2)) (Fin 2)) s nodes w z c hs hc hZero hDetP hDetQ hAllCore hExt
  have hpEq : KP = K_P := by
    have hh := twoRestartPolynomial_eq_smul_kernel_of_moments nodes w KP K_P h 1
      hDetP hKPdeg hPKdeg (fun j ↦ by rw [one_mul]; exact hKPM j) hAllPMoment
    simpa using hh
  have hqEq : KQ = K_Q := by
    have hh := twoRestartPolynomial_eq_smul_kernel_of_moments nodes wQfull KQ K_Q h 1
      hGram hKQdeg hQKdeg (fun j ↦ by rw [one_mul]; exact hKQM j) hAllQMoment
    simpa using hh
  rw [hpEq] at hpOut
  rw [hqEq] at hqOut
  obtain ⟨hW0, hW⟩ :=
    genericActualReturnedMonicJets (Sum (Fin (s+2)) (Fin 2)) s nodes w z c hc.ne' hZero hAllMass
      hDetP hDetQ hAllCore
  refine ⟨hW0, fun x ↦ ?_, genericExternalFactorProduct Δ P Q a h c hha hPa hQa hPg hQg hc.ne' hPK hQK⟩
  have hp := (hW x).1
  have hq := (hW x).2
  rw [hpOut] at hp
  rw [hqOut] at hq
  exact ⟨hp,hq⟩

end RestartedCG
