module

public import RestartedCG.GenericCoreQuadraticFactorChangeStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericCoreQuadraticFactorChange : GenericCoreQuadraticFactorChange := by
  intro s Δ D DPlus DNext H HPlus R a aPlus U UPlus CPlus CNext T hΔ hOld hNew hQuad
  have hddDeg (x : ℝ) : (corePolynomialDividedDifference Δ x).natDegree = s + 1 := by
    rw [corePolynomialDividedDifference, natDegree_divByMonic _ (monic_X_sub_C x), hΔ.natDegree_eq,
      natDegree_X_sub_C]
    omega
  have hddTop (x : ℝ) : (corePolynomialDividedDifference Δ x).coeff (s + 1) = 1 := by
    rw [← hddDeg x, ← leadingCoeff, corePolynomialDividedDifference,
      leadingCoeff_divByMonic_X_sub_C Δ ?_ x]
    · exact hΔ.monic
    · rw [degree_eq_natDegree hΔ.monic.ne_zero, hΔ.natDegree_eq]
      exact_mod_cast (show s + 2 ≠ 0 by omega)
  let rem (c u x : ℝ) : ℝ[X] := C c + C u * corePolynomialDividedDifference Δ x
  have hRemDeg (c u x : ℝ) : (rem c u x).degree < Δ.degree := by
    have hD : (rem c u x).natDegree ≤ s + 1 := by
      dsimp only [rem]
      exact (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (hddDeg x).le))
    rw [degree_eq_natDegree hΔ.monic.ne_zero, hΔ.natDegree_eq]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_of_le_of_lt hD (Nat.lt_succ_self (s + 1)))
  have hOldQR : (D * DPlus) /ₘ Δ = H ∧ (D * DPlus) %ₘ Δ = rem CPlus U a := by
    apply div_modByMonic_unique H (rem CPlus U a) hΔ.monic
    exact ⟨by dsimp only [rem]; rw [hOld]; ring, hRemDeg _ _ _⟩
  have hNewQR : (DPlus * DNext) /ₘ Δ = HPlus ∧ (DPlus * DNext) %ₘ Δ = rem CNext UPlus aPlus := by
    apply div_modByMonic_unique HPlus (rem CNext UPlus aPlus) hΔ.monic
    exact ⟨by dsimp only [rem]; rw [hNew]; ring, hRemDeg _ _ _⟩
  have hDiff : DPlus * DNext - D * DPlus = U^2 • T := by
    calc
      _ = DPlus * (DNext - D) := by ring
      _ = _ := by rw [hQuad, mul_smul_comm]
  have hRem : rem CNext UPlus aPlus - rem CPlus U a = U^2 • (T %ₘ Δ) := by
    rw [← hNewQR.2, ← hOldQR.2, ← sub_modByMonic, hDiff, smul_modByMonic]
  have hTop (c u x : ℝ) : (rem c u x).coeff (s + 1) = u := by
    simp only [rem, coeff_add, coeff_C_mul, hddTop, mul_one, coeff_C]
    simp
  have hU := congrArg (fun F : ℝ[X] ↦ F.coeff (s + 1)) hRem
  change (rem CNext UPlus aPlus - rem CPlus U a).coeff (s + 1) =
    (U^2 • (T %ₘ Δ)).coeff (s + 1) at hU
  rw [coeff_sub, hTop, hTop, coeff_smul, smul_eq_mul] at hU
  refine ⟨mul_left_cancel₀ hΔ.monic.ne_zero ?_, hU⟩
  have hOldDiv := modByMonic_add_div (D * DPlus) Δ
  have hNewDiv := modByMonic_add_div (DPlus * DNext) Δ
  rw [hOldQR.1, hOldQR.2] at hOldDiv
  rw [hNewQR.1, hNewQR.2] at hNewDiv
  calc
    Δ * (HPlus - H) =
        (DPlus * DNext - D * DPlus) - (rem CNext UPlus aPlus - rem CPlus U a) := by
      rw [← hOldDiv, ← hNewDiv]
      ring
    _ = Δ * (U^2 • (T /ₘ Δ)) := by
      have ht : T - T %ₘ Δ = Δ * (T /ₘ Δ) :=
        sub_eq_iff_eq_add.mpr ((modByMonic_add_div T Δ).symm.trans (add_comm _ _))
      rw [hDiff, hRem, ← smul_sub, ht, mul_smul_comm]

end RestartedCG
