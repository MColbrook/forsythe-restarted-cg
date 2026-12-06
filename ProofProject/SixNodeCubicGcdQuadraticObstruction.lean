module

public import ProofProject.SixNodeCubicGcdInterpolationDeterminant

@[expose] public section


/-!
# The quadratic obstruction in the cubic-gcd half-second identity

After the common cubic and the recovered quadratic are fixed at the base,
the half-second factor identity has a degree-at-most-two remainder.  Its
values at the three roots of the common cubic are `-K(r) p(r)^2`.  Three
distinct evaluations therefore identify it with the negative Lagrange
interpolant, and evaluation at either root of `K` recovers the affine-normal
half jet.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Three distinct values determine a polynomial of degree at most two. -/
theorem polynomial_eq_zero_of_natDegree_le_two_of_three_eval_eq_zero
    {F : ℝ[X]} {r₀ r₁ r₂ : ℝ}
    (hdeg : F.natDegree ≤ 2)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (h₀ : F.eval r₀ = 0) (h₁ : F.eval r₁ = 0)
    (h₂ : F.eval r₂ = 0) :
    F = 0 := by
  let roots : Fin 3 → ℝ := ![r₀, r₁, r₂]
  have hroots : Function.Injective roots := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [roots]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    F hroots
  · intro i
    fin_cases i
    · simpa [roots] using h₀
    · simpa [roots] using h₁
    · simpa [roots] using h₂
  · simpa using hdeg.trans_lt (by omega)

/-- The cancellation which remains after subtracting the base square
`G^2 U₂` from the half-second factor identity. -/
def sixNodeCubicGcdQuadraticObstruction
    (G K p A₂ B₂ U₂ : ℝ[X]) : ℝ[X] :=
  G * (K * (A₂ + B₂) - G * U₂) - K * p ^ 2

/-- Rewriting the apparent degree-seven expression by the half-second
factor identity exposes its degree-at-most-two form. -/
theorem sixNodeCubicGcdQuadraticObstruction_eq_lowDegree
    {D G K p A₂ B₂ U₂ Knext₂ : ℝ[X]} {C₀ eta : ℝ}
    (hbase : D + C C₀ = G ^ 2)
    (hhalf :
      K * A₂ * G + K * G * B₂ - K * p ^ 2 =
        D * U₂ + C eta * K + C C₀ * Knext₂) :
    sixNodeCubicGcdQuadraticObstruction G K p A₂ B₂ U₂ =
      C (-C₀) * U₂ + C eta * K + C C₀ * Knext₂ := by
  rw [sixNodeCubicGcdQuadraticObstruction]
  have hD : D = G ^ 2 - C C₀ := by
    apply add_right_cancel (b := C C₀)
    simpa [sub_add_cancel] using hbase
  rw [hD] at hhalf
  calc
    G * (K * (A₂ + B₂) - G * U₂) - K * p ^ 2 =
        (K * A₂ * G + K * G * B₂ - K * p ^ 2) - G ^ 2 * U₂ := by
      ring
    _ = ((G ^ 2 - C C₀) * U₂ + C eta * K + C C₀ * Knext₂) -
        G ^ 2 * U₂ := by rw [hhalf]
    _ = C (-C₀) * U₂ + C eta * K + C C₀ * Knext₂ := by
      rw [map_neg]
      ring

theorem sixNodeCubicGcdQuadraticObstruction_natDegree_le_two
    {D G K p A₂ B₂ U₂ Knext₂ : ℝ[X]} {C₀ eta : ℝ}
    (hbase : D + C C₀ = G ^ 2)
    (hhalf :
      K * A₂ * G + K * G * B₂ - K * p ^ 2 =
        D * U₂ + C eta * K + C C₀ * Knext₂)
    (hU₂ : U₂.natDegree ≤ 1) (hK : K.natDegree ≤ 2)
    (hKnext₂ : Knext₂.natDegree ≤ 1) :
    (sixNodeCubicGcdQuadraticObstruction G K p A₂ B₂ U₂).natDegree ≤ 2 := by
  rw [sixNodeCubicGcdQuadraticObstruction_eq_lowDegree hbase hhalf]
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le (-C₀) U₂).trans
        (hU₂.trans (by omega))
    · exact (Polynomial.natDegree_C_mul_le eta K).trans hK
  · exact (Polynomial.natDegree_C_mul_le C₀ Knext₂).trans
      (hKnext₂.trans (by omega))

@[simp]
theorem sixNodeCubicGcdQuadraticObstruction_eval_cubicRoot
    (G K p A₂ B₂ U₂ : ℝ[X]) (r : ℝ)
    (hGr : G.eval r = 0) :
    (sixNodeCubicGcdQuadraticObstruction G K p A₂ B₂ U₂).eval r =
      -K.eval r * (p.eval r) ^ 2 := by
  simp [sixNodeCubicGcdQuadraticObstruction, hGr]

/-- The three cubic-root values identify the obstruction with the negative
of its degree-two interpolant. -/
theorem sixNodeCubicGcdQuadraticObstruction_eq_neg_interpolant
    {D G K p A₂ B₂ U₂ Knext₂ R : ℝ[X]} {C₀ eta r₀ r₁ r₂ : ℝ}
    (hbase : D + C C₀ = G ^ 2)
    (hhalf :
      K * A₂ * G + K * G * B₂ - K * p ^ 2 =
        D * U₂ + C eta * K + C C₀ * Knext₂)
    (hU₂ : U₂.natDegree ≤ 1) (hK : K.natDegree ≤ 2)
    (hKnext₂ : Knext₂.natDegree ≤ 1) (hR : R.natDegree ≤ 2)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hG₀ : G.eval r₀ = 0) (hG₁ : G.eval r₁ = 0)
    (hG₂ : G.eval r₂ = 0)
    (hR₀ : R.eval r₀ = K.eval r₀ * (p.eval r₀) ^ 2)
    (hR₁ : R.eval r₁ = K.eval r₁ * (p.eval r₁) ^ 2)
    (hR₂ : R.eval r₂ = K.eval r₂ * (p.eval r₂) ^ 2) :
    sixNodeCubicGcdQuadraticObstruction G K p A₂ B₂ U₂ = -R := by
  let E := sixNodeCubicGcdQuadraticObstruction G K p A₂ B₂ U₂
  have hE : E.natDegree ≤ 2 := by
    simpa only [E] using
      sixNodeCubicGcdQuadraticObstruction_natDegree_le_two
        hbase hhalf hU₂ hK hKnext₂
  have hsum : (E + R).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le E R).trans (max_le hE hR)
  have hsumZero : E + R = 0 := by
    apply polynomial_eq_zero_of_natDegree_le_two_of_three_eval_eq_zero
      hsum hr₀r₁ hr₀r₂ hr₁r₂
    · simp [E, hG₀, hR₀]
    · simp [E, hG₁, hR₁]
    · simp [E, hG₂, hR₂]
  apply eq_neg_of_add_eq_zero_left
  exact hsumZero

/-- Evaluation at a root of the recovered quadratic gives the normalized
interpolant value of the affine-normal half jet. -/
theorem sixNodeCubicGcd_affineHalfJet_eval_eq_normalizedObstruction
    {D G K p A₂ B₂ U₂ Knext₂ R : ℝ[X]}
    {C₀ eta r₀ r₁ r₂ kappa : ℝ}
    (hbase : D + C C₀ = G ^ 2)
    (hhalf :
      K * A₂ * G + K * G * B₂ - K * p ^ 2 =
        D * U₂ + C eta * K + C C₀ * Knext₂)
    (hU₂ : U₂.natDegree ≤ 1) (hK : K.natDegree ≤ 2)
    (hKnext₂ : Knext₂.natDegree ≤ 1) (hR : R.natDegree ≤ 2)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hG₀ : G.eval r₀ = 0) (hG₁ : G.eval r₁ = 0)
    (hG₂ : G.eval r₂ = 0)
    (hR₀ : R.eval r₀ = K.eval r₀ * (p.eval r₀) ^ 2)
    (hR₁ : R.eval r₁ = K.eval r₁ * (p.eval r₁) ^ 2)
    (hR₂ : R.eval r₂ = K.eval r₂ * (p.eval r₂) ^ 2)
    (hKkappa : K.eval kappa = 0) (hGkappa : G.eval kappa ≠ 0) :
    U₂.eval kappa =
      sixNodeCubicGcdNormalizedObstruction G R kappa := by
  have hE := sixNodeCubicGcdQuadraticObstruction_eq_neg_interpolant
    hbase hhalf hU₂ hK hKnext₂ hR hr₀r₁ hr₀r₂ hr₁r₂
      hG₀ hG₁ hG₂ hR₀ hR₁ hR₂
  have heval := congrArg (fun F : ℝ[X] ↦ F.eval kappa) hE
  simp only [sixNodeCubicGcdQuadraticObstruction, eval_sub, eval_mul,
    eval_add, eval_pow, eval_neg] at heval
  rw [hKkappa] at heval
  dsimp only [sixNodeCubicGcdNormalizedObstruction]
  field_simp [hGkappa]
  nlinarith

end

end ProofProject
