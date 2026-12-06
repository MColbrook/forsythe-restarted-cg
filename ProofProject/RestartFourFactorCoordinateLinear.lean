module

public import ProofProject.RestartFourActualFactorColumn

@[expose] public section


/-!
# Linear extraction of the restart-four factor coordinates

The source coordinates `(U, δC, δH₀, δH₁)` can be read from the first
variation of the three-phase factor identity by one division by the monic
completion polynomial. This module gives that extraction directly in
polynomial form. In particular, it turns the returned external
quartic jets into the certificate columns without passing through an
unrelated affine weight chart.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

/-- The product whose quotient and remainder by `Δ` encode the factor
coordinates of a pair of monic-quartic first variations. -/
def restartFourFactorJetProduct
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (pJet qJet : ℝ[X]) : ℝ[X] :=
  (X - C a) * (pJet * restartFourQ q + restartFourP * qJet)

/-- Quotient part of the linear factor-coordinate extraction. -/
def restartFourFactorJetQuotient
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (pJet qJet : ℝ[X]) : ℝ[X] :=
  restartFourFactorJetProduct d q a pJet qJet /ₘ restartFourDelta d q

/-- Remainder part of the linear factor-coordinate extraction. -/
def restartFourFactorJetRemainder
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (pJet qJet : ℝ[X]) : ℝ[X] :=
  restartFourFactorJetProduct d q a pJet qJet %ₘ restartFourDelta d q

/-- The intrinsic normal coordinate is the quotient evaluated at the
recovery root. -/
def restartFourFactorJetNormal
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (pJet qJet : ℝ[X]) : ℝ :=
  (restartFourFactorJetQuotient d q a pJet qJet).eval a

/-- The remaining quotient after removing its value at the recovery root.
For first variations this is the fixed-sheet `δH` polynomial. -/
def restartFourFactorJetH
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (pJet qJet : ℝ[X]) : ℝ[X] :=
  (restartFourFactorJetQuotient d q a pJet qJet -
      C (restartFourFactorJetNormal d q a pJet qJet)) /ₘ (X - C a)

/-- The three fixed-sheet coordinates, ordered as in the specified certificate:
`(δC, δH₀, δH₁)`. -/
def restartFourFactorJetTangent
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (pJet qJet : ℝ[X]) : Fin 3 → ℝ :=
  ![(restartFourFactorJetRemainder d q a pJet qJet).coeff 1,
    (restartFourFactorJetH d q a pJet qJet).coeff 0,
    (restartFourFactorJetH d q a pJet qJet).coeff 1]

private theorem restartFour_externalFactorJet_remainder_natDegree_le_one
    (d : RestartFourAlgebraicData) (q a A VC : ℝ) :
    (C VC * (X - C a) - C A * C ((restartFourDelta d q).eval a)).natDegree ≤ 1 := by
  calc
    (C VC * (X - C a) -
        C A * C ((restartFourDelta d q).eval a)).natDegree
        ≤ max (C VC * (X - C a)).natDegree
            (C A * C ((restartFourDelta d q).eval a)).natDegree :=
          natDegree_sub_le _ _
    _ ≤ 1 := by
      apply max_le
      · exact (natDegree_mul_le.trans
          (Nat.add_le_add (natDegree_C VC).le
            (natDegree_X_sub_C_le a))).trans (by omega)
      · exact (natDegree_mul_le.trans
          (Nat.add_le_add (natDegree_C A).le
            (natDegree_C ((restartFourDelta d q).eval a)).le)).trans (by omega)

/-- Polynomial division extracts exactly the named normal and fixed-sheet
coordinates from any pair of quartic jets satisfying the differentiated
factor identity. -/
theorem restartFourFactorJet_div_mod_of_factorIdentity
    (d : RestartFourAlgebraicData) (q a A VC VH0 VH1 : ℝ)
    (pJet qJet : ℝ[X])
    (hfactor :
      pJet * restartFourQ q + restartFourP * qJet =
        C VC + C A * restartFourLPolynomial d q a +
          restartFourDelta d q * (C VH0 + C VH1 * X)) :
    restartFourFactorJetQuotient d q a pJet qJet =
        C A + (X - C a) * (C VH0 + C VH1 * X) ∧
      restartFourFactorJetRemainder d q a pJet qJet =
        C VC * (X - C a) -
          C A * C ((restartFourDelta d q).eval a) := by
  let D := restartFourDelta d q
  let S : ℝ[X] := X - C a
  let quotient : ℝ[X] := C A + S * (C VH0 + C VH1 * X)
  let remainder : ℝ[X] := C VC * S - C A * C (D.eval a)
  have hdecomp :
      remainder + D * quotient =
        restartFourFactorJetProduct d q a pJet qJet := by
    rw [restartFourFactorJetProduct, hfactor]
    dsimp only [D, S, quotient, remainder]
    linear_combination
      -C A * restartFourLPolynomial_identity d q a
  have hdegree : remainder.degree < D.degree := by
    have hD := restartFourDelta_isMonicOfDegree d q
    by_cases hr : remainder = 0
    · rw [hr, degree_zero]
      dsimp only [D]
      rw [degree_eq_natDegree hD.monic.ne_zero, hD.natDegree_eq]
      exact WithBot.bot_lt_coe 6
    · rw [degree_eq_natDegree hr]
      change (remainder.natDegree : WithBot ℕ) <
        (restartFourDelta d q).degree
      rw [degree_eq_natDegree hD.monic.ne_zero, hD.natDegree_eq]
      exact_mod_cast Nat.lt_of_le_of_lt
        (restartFour_externalFactorJet_remainder_natDegree_le_one
          d q a A VC) (by omega : 1 < 6)
  have hunique := Polynomial.div_modByMonic_unique quotient remainder
    (restartFourDelta_isMonicOfDegree d q).monic ⟨hdecomp, hdegree⟩
  simpa [restartFourFactorJetQuotient, restartFourFactorJetRemainder,
    quotient, remainder, D] using hunique

/-- The actual external derivative column has quotient `A_g + (t-a)V_H`
and the corresponding affine remainder. -/
theorem restartFourActualReturnedExternalJet_factorQuotientRemainder
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourFactorJetQuotient d q (d.alpha q)
        (restartFourActualReturnedCoreExternalJet d q g)
        (restartFourActualReturnedPartnerExternalJet d q g) =
      C (restartFourNormalCoeff d q (d.alpha q) g) +
        (X - C (d.alpha q)) *
          (C (d.tangent q (d.alpha q) g 1) +
            C (d.tangent q (d.alpha q) g 2) * X) ∧
    restartFourFactorJetRemainder d q (d.alpha q)
        (restartFourActualReturnedCoreExternalJet d q g)
        (restartFourActualReturnedPartnerExternalJet d q g) =
      C (d.tangent q (d.alpha q) g 0) * (X - C (d.alpha q)) -
        C (restartFourNormalCoeff d q (d.alpha q) g) *
          C ((restartFourDelta d q).eval (d.alpha q)) := by
  exact restartFourFactorJet_div_mod_of_factorIdentity
    d q (d.alpha q)
      (restartFourNormalCoeff d q (d.alpha q) g)
      (d.tangent q (d.alpha q) g 0)
      (d.tangent q (d.alpha q) g 1)
      (d.tangent q (d.alpha q) g 2)
      (restartFourActualReturnedCoreExternalJet d q g)
      (restartFourActualReturnedPartnerExternalJet d q g)
      (restartFourActualReturnedExternalJet_factorIdentity_of_certificate
        hd hq g)

/-- Consequently the actual-map external derivative has exactly the
normal and three tangent coordinates stored in the certificate. -/
theorem restartFourActualReturnedExternalJet_factorCoordinates
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourFactorJetNormal d q (d.alpha q)
        (restartFourActualReturnedCoreExternalJet d q g)
        (restartFourActualReturnedPartnerExternalJet d q g) =
        restartFourNormalCoeff d q (d.alpha q) g ∧
      restartFourFactorJetTangent d q (d.alpha q)
        (restartFourActualReturnedCoreExternalJet d q g)
        (restartFourActualReturnedPartnerExternalJet d q g) =
        d.tangent q (d.alpha q) g := by
  have hqr := restartFourActualReturnedExternalJet_factorQuotientRemainder
    hd hq g
  have hnormal :
      restartFourFactorJetNormal d q (d.alpha q)
          (restartFourActualReturnedCoreExternalJet d q g)
          (restartFourActualReturnedPartnerExternalJet d q g) =
        restartFourNormalCoeff d q (d.alpha q) g := by
    rw [restartFourFactorJetNormal, hqr.1]
    simp
  have hH :
      restartFourFactorJetH d q (d.alpha q)
          (restartFourActualReturnedCoreExternalJet d q g)
          (restartFourActualReturnedPartnerExternalJet d q g) =
        C (d.tangent q (d.alpha q) g 1) +
          C (d.tangent q (d.alpha q) g 2) * X := by
    rw [restartFourFactorJetH, hqr.1, hnormal]
    rw [show
      C (restartFourNormalCoeff d q (d.alpha q) g) +
            (X - C (d.alpha q)) *
              (C (d.tangent q (d.alpha q) g 1) +
                C (d.tangent q (d.alpha q) g 2) * X) -
            C (restartFourNormalCoeff d q (d.alpha q) g) =
          (X - C (d.alpha q)) *
            (C (d.tangent q (d.alpha q) g 1) +
              C (d.tangent q (d.alpha q) g 2) * X) by ring]
    exact Polynomial.mul_divByMonic_cancel_left _
      (monic_X_sub_C (d.alpha q))
  refine ⟨hnormal, ?_⟩
  funext j
  fin_cases j
  · rw [restartFourFactorJetTangent]
    simp only [Matrix.cons_val_zero]
    rw [hqr.2]
    simp
  · rw [restartFourFactorJetTangent]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hH]
    simp
  · rw [restartFourFactorJetTangent]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hH]
    simp

end

end ProofProject
