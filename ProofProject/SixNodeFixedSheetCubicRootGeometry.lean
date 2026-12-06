module

public import ProofProject.SixNodeRootRectangle

@[expose] public section


/-!
# Root geometry of a fixed-sheet monic cubic

The fixed-sheet sign pattern gives one simple, labelled real root in each of
the three alternating node gaps.  Consequently, any monic quadratic factor
of the cubic consists of exactly two of those three roots.  This is the
algebraic root-allocation input for the quadratic-gcd (two tied lobe) stratum.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- A monic cubic with the six-node fixed-sheet signs has one root in each
of the three labelled gaps, and those roots give its exact factorization. -/
theorem monicCubic_factor_of_sixNodeFixedSheetCubicSigns
    {lam : Fin 6 → ℝ} {P : ℝ[X]}
    (hord : SixNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3)
    (hsign : SixNodeFixedSheetCubicSigns lam P) :
    ∃ a ∈ Ioo (lam 0) (lam 1),
      ∃ b ∈ Ioo (lam 2) (lam 3),
        ∃ c ∈ Ioo (lam 4) (lam 5),
          P = (X - C a) * (X - C b) * (X - C c) := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  obtain ⟨a, ha, hPa⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h01 hsign.1 hsign.2.1
  obtain ⟨b, hb, hPb⟩ :=
    polynomial_exists_root_Ioo_of_eval_pos_neg h23
      hsign.2.2.1 hsign.2.2.2.1
  obtain ⟨c, hc, hPc⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h45
      hsign.2.2.2.2.1 hsign.2.2.2.2.2
  have hab : a < b := lt_trans ha.2 (lt_trans h12 hb.1)
  have hbc : b < c := lt_trans hb.2 (lt_trans h34 hc.1)
  exact ⟨a, ha, b, hb, c, hc,
    monicCubic_eq_three_factors hP hab hbc hPa hPb hPc⟩

/-- If a fixed-sheet monic cubic is a monic quadratic times a monic linear
polynomial, then the quadratic is exactly one of the three possible pairs of
its labelled gap roots. -/
theorem monicQuadraticFactor_of_fixedSheetCubic
    {lam : Fin 6 → ℝ} {P G A : ℝ[X]}
    (hord : SixNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3)
    (hsign : SixNodeFixedSheetCubicSigns lam P)
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hfac : P = G * A) :
    ∃ a ∈ Ioo (lam 0) (lam 1),
      ∃ b ∈ Ioo (lam 2) (lam 3),
        ∃ c ∈ Ioo (lam 4) (lam 5),
          P = (X - C a) * (X - C b) * (X - C c) ∧
            (G = (X - C a) * (X - C b) ∨
              G = (X - C a) * (X - C c) ∨
              G = (X - C b) * (X - C c)) := by
  obtain ⟨a, ha, b, hb, c, hc, hPfactor⟩ :=
    monicCubic_factor_of_sixNodeFixedSheetCubicSigns hord hP hsign
  have hab : a < b := lt_trans ha.2 (lt_trans hord.2.1 hb.1)
  have hbc : b < c := lt_trans hb.2 (lt_trans hord.2.2.2.1 hc.1)
  have hac : a < c := lt_trans hab hbc
  have hPa : P.eval a = 0 := by simp [hPfactor]
  have hPb : P.eval b = 0 := by simp [hPfactor]
  have hPc : P.eval c = 0 := by simp [hPfactor]
  have hGaA : G.eval a * A.eval a = 0 := by
    simpa only [hfac, eval_mul] using hPa
  have hGbA : G.eval b * A.eval b = 0 := by
    simpa only [hfac, eval_mul] using hPb
  have hGcA : G.eval c * A.eval c = 0 := by
    simpa only [hfac, eval_mul] using hPc
  obtain ⟨d, hAform⟩ := Polynomial.isMonicOfDegree_one_iff.mp hA
  have hAeval (x : ℝ) : A.eval x = x + d := by
    rw [hAform]
    simp
  have hfactor {x y : ℝ} (hxy : x ≠ y)
      (hx : G.eval x = 0) (hy : G.eval y = 0) :
      G = (X - C x) * (X - C y) := by
    apply monicQuadratic_eq_of_returnedRootPair hG
    exact ⟨hx, hy, hxy⟩
  refine ⟨a, ha, b, hb, c, hc, hPfactor, ?_⟩
  by_cases hGa : G.eval a = 0
  · by_cases hGb : G.eval b = 0
    · exact Or.inl (hfactor (ne_of_lt hab) hGa hGb)
    · have hAb : A.eval b = 0 :=
        (mul_eq_zero.mp hGbA).resolve_left hGb
      have hGc : G.eval c = 0 := by
        by_contra hGc
        have hAc : A.eval c = 0 :=
          (mul_eq_zero.mp hGcA).resolve_left hGc
        rw [hAeval] at hAb hAc
        linarith
      exact Or.inr (Or.inl (hfactor (ne_of_lt hac) hGa hGc))
  · have hAa : A.eval a = 0 :=
      (mul_eq_zero.mp hGaA).resolve_left hGa
    have hGb : G.eval b = 0 := by
      by_contra hGb
      have hAb : A.eval b = 0 :=
        (mul_eq_zero.mp hGbA).resolve_left hGb
      rw [hAeval] at hAa hAb
      linarith
    have hGc : G.eval c = 0 := by
      by_contra hGc
      have hAc : A.eval c = 0 :=
        (mul_eq_zero.mp hGcA).resolve_left hGc
      rw [hAeval] at hAa hAc
      linarith
    exact Or.inr (Or.inr (hfactor (ne_of_lt hbc) hGb hGc))

end

end ProofProject
