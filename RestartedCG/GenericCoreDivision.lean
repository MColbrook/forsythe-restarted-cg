module

public import RestartedCG.GenericCoreDivisionStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericCoreDivision : genericCoreDivisionStatement := by
  intro s ξ w wPlus D DPlus a aPlus ν CPlus
  dsimp only
  intro hs hξ hD hDPlus hν hC hfirst hmap hnext
  let Δ := Lagrange.nodal Finset.univ ξ
  let F := twoRestartPhaseFactorProduct a D DPlus
  let Q := twoRestartPhaseFactorQuotient Δ a D DPlus
  let H := twoRestartPhaseFactorH Δ a D DPlus
  let U := twoRestartPhaseFactorU Δ a D DPlus
  let R := C CPlus * (X - C aPlus)
  have hΔ : IsMonicOfDegree Δ (s + 2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hΔ' (i : Fin (s + 2)) : Δ.derivative.eval (ξ i) ≠ 0 := by
    have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ) hξ.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
    intro hh
    change (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) = 0 at hh
    exact h (by rw [hh, inv_zero])
  have hnodal (i : Fin (s + 2)) : (ξ i - a) * D.eval (ξ i) * DPlus.eval (ξ i) = CPlus * (ξ i - aPlus) := by
    have h := hnext i
    rw [hmap i] at h
    have hstep : w i * D.eval (ξ i) ^ 2 / ν * DPlus.eval (ξ i) =
        (ξ i - a) * D.eval (ξ i) * DPlus.eval (ξ i) / Δ.derivative.eval (ξ i) := by
      calc
        _ = (w i * D.eval (ξ i)) * (D.eval (ξ i) * DPlus.eval (ξ i) / ν) := by ring
        _ = _ := by
          rw [hfirst i]
          change ν * (ξ i - a) / Δ.derivative.eval (ξ i) * _ = _
          field_simp [hΔ' i, hν.ne']
    exact (div_left_inj' (hΔ' i)).mp (hstep.symm.trans h)
  have hdecomp := twoRestartPhaseFactor_decomposition hΔ.monic a D DPlus
  have hrem : F %ₘ Δ = R := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hξ
    · intro i
      have hdiv := congrArg (fun W : ℝ[X] ↦ W.eval (ξ i)) hdecomp
      have hx : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
      simp only [twoRestartPhaseFactorProduct, twoRestartPhaseFactorRemainder,
        eval_mul, eval_add, eval_sub, eval_X, eval_C, hx, zero_mul, zero_add] at hdiv
      exact hdiv.symm.trans (by simpa [R] using hnodal i)
    · rw [Fintype.card_fin, max_lt_iff]
      constructor
      · have hΔne : Δ ≠ 1 := by
          intro h
          have hdegree := hΔ.natDegree_eq
          rw [h, natDegree_one] at hdegree
          omega
        exact (natDegree_modByMonic_lt F hΔ.monic hΔne).trans_eq hΔ.natDegree_eq
      · have h := natDegree_mul_le (p := (C CPlus : ℝ[X])) (q := X - C aPlus)
        simp only [natDegree_C, natDegree_X_sub_C, zero_add] at h
        exact lt_of_le_of_lt h (by omega)
  have hsplit : Q = (X - C a) * H + C U := twoRestartPhaseFactorQuotient_split Δ a D DPlus
  have hH := twoRestartPhaseFactorH_isMonicOfDegree hs hΔ hD hDPlus a
  have hdivDelta : (X - C a) * corePolynomialDividedDifference Δ a = Δ - C (Δ.eval a) := by
    apply eq_sub_iff_add_eq.mpr
    have h := modByMonic_add_div Δ (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    exact (add_comm _ _).trans h
  have hF : F = Δ * ((X - C a) * H + C U) + R := by
    change F = Δ * Q + F %ₘ Δ at hdecomp
    rwa [hsplit, hrem] at hdecomp
  have heval := congrArg (fun W : ℝ[X] ↦ W.eval a) hF
  have ha : CPlus * (aPlus - a) = U * Δ.eval a := by
    simp only [F, twoRestartPhaseFactorProduct, R, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul, zero_add] at heval
    linarith only [heval]
  have hlinear : R = (X - C a) * C CPlus - C U * C (Δ.eval a) := by
    rw [← C_mul, ← ha, C_mul, C_sub]
    dsimp only [R]
    ring
  refine ⟨hrem, hsplit, hH, hdivDelta, ?_, ?_⟩
  · change D * DPlus = C CPlus + Δ * H + C U * corePolynomialDividedDifference Δ a
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    calc
      _ = Δ * ((X - C a) * H + C U) + R := by
        simpa only [F, twoRestartPhaseFactorProduct, mul_assoc] using hF
      _ = Δ * ((X - C a) * H + C U) + ((X - C a) * C CPlus - C U * C (Δ.eval a)) := by rw [hlinear]
      _ = _ := by
        calc
          _ = (X - C a) * C CPlus + Δ * ((X - C a) * H) +
                C U * (Δ - C (Δ.eval a)) := by ring
          _ = _ := by rw [← hdivDelta]; ring
  · change aPlus - a = U * Δ.eval a / CPlus
    exact (eq_div_iff hC.ne').mpr (by simpa only [mul_comm] using ha)

end RestartedCG

#print axioms RestartedCG.genericCoreDivision
