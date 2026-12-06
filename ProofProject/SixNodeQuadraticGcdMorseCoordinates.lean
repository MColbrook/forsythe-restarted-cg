module

public import ProofProject.RankOnePairSquareDivision
public import ProofProject.SixNodeFixedSheetCubicRootGeometry
public import ProofProject.SixNodeNodalCriticalNondegeneracy

@[expose] public section


/-!
# Positive Morse coordinates at quadratic-gcd roots

This file joins the fixed-sheet common-root calculation to the explicit
one-variable polynomial Morse coordinate.  It keeps the allocation of the
two roots separate from the identical local construction at either root.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- A common root on a positive fixed sheet is a strict local minimum of the
six-node nodal polynomial. -/
theorem sixNode_commonRoot_fixedSheet_secondDerivative_pos
    {lam base : Fin 6 → ℝ} {P Q : Polynomial ℝ} {x : ℝ}
    (hfixed : P * Q = sixNodeNodalPolynomial lam +
      Polynomial.C (threeStepWeightEnergy lam base))
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hPx : P.eval x = 0) (hQx : Q.eval x = 0) :
    0 < (sixNodeNodalPolynomial lam).derivative.derivative.eval x := by
  have hcommon := sixNode_commonRoot_fixedSheet_critical_offNode
    hfixed henergy.ne' hPx hQx
  apply
    sixNodeNodalPolynomial_secondDerivative_eval_pos_of_critical_offNode_of_eval_neg
      hcommon.2.2 hcommon.2.1
  rw [hcommon.1]
  linarith

/-- Every common root on a positive fixed sheet has the explicit analytic
Morse coordinate `D(t)-D(x)=s(t)^2` with nonzero positive slope. -/
theorem exists_sixNode_commonRoot_positiveMorseCoordinate
    {lam base : Fin 6 → ℝ} {P Q : Polynomial ℝ} {x : ℝ}
    (hfixed : P * Q = sixNodeNodalPolynomial lam +
      Polynomial.C (threeStepWeightEnergy lam base))
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hPx : P.eval x = 0) (hQx : Q.eval x = 0) :
    ∃ H : Polynomial ℝ, ∃ s : ℝ → ℝ,
      sixNodeNodalPolynomial lam -
          Polynomial.C ((sixNodeNodalPolynomial lam).eval x) =
          (Polynomial.X - Polynomial.C x) ^ 2 * H ∧
        0 < H.eval x ∧
        AnalyticAt ℝ s x ∧
        s x = 0 ∧
        HasStrictDerivAt s (Real.sqrt (H.eval x)) x ∧
        Real.sqrt (H.eval x) ≠ 0 ∧
        ∀ᶠ t in nhds x,
          (sixNodeNodalPolynomial lam).eval t -
              (sixNodeNodalPolynomial lam).eval x = s t ^ 2 := by
  have hcommon := sixNode_commonRoot_fixedSheet_critical_offNode
    hfixed henergy.ne' hPx hQx
  exact exists_polynomial_positiveCritical_morseCoordinate
    hcommon.2.1
    (sixNode_commonRoot_fixedSheet_secondDerivative_pos
      hfixed henergy hPx hQx)

/-- Factorized quadratic-gcd specialization: any displayed root of the
common quadratic receives the same positive Morse coordinate. -/
theorem exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
    {lam base : Fin 6 → ℝ} {P Q G A B : Polynomial ℝ} {x : ℝ}
    (hfixed : P * Q = sixNodeNodalPolynomial lam +
      Polynomial.C (threeStepWeightEnergy lam base))
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hP : P = G * A) (hQ : Q = G * B) (hGx : G.eval x = 0) :
    ∃ H : Polynomial ℝ, ∃ s : ℝ → ℝ,
      sixNodeNodalPolynomial lam -
          Polynomial.C ((sixNodeNodalPolynomial lam).eval x) =
          (Polynomial.X - Polynomial.C x) ^ 2 * H ∧
        0 < H.eval x ∧
        AnalyticAt ℝ s x ∧
        s x = 0 ∧
        HasStrictDerivAt s (Real.sqrt (H.eval x)) x ∧
        Real.sqrt (H.eval x) ≠ 0 ∧
        ∀ᶠ t in nhds x,
          (sixNodeNodalPolynomial lam).eval t -
              (sixNodeNodalPolynomial lam).eval x = s t ^ 2 := by
  apply exists_sixNode_commonRoot_positiveMorseCoordinate
    hfixed henergy
  · rw [hP, eval_mul, hGx, zero_mul]
  · rw [hQ, eval_mul, hGx, zero_mul]

end

end ProofProject
