module

public import ProofProject.RestartFourPhaseCoefficientChart
public import ProofProject.RestartFourCertifiedFixedSheet

@[expose] public section


/-!
# The intrinsic phase coordinates on the restart-four fixed sheet

At the displayed scalar fixed sheet the partner of `P` is `Q`, and
the quotient/remainder coordinates of linearized factor identity are exactly
`U = 0`, `C = restartFourC`, and `H = restartFourH`.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- On the fixed sheet the minimal partner raw weight is the
displayed `Q`-phase weight. -/
theorem restartFourPhasePartnerRawWeight_P_eq_weightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    restartFourPhasePartnerRawWeight d q a restartFourP =
      restartFourWeightQ d q a := by
  funext i
  have hprod := restartFour_coreRoot_product_eq_C hfactor i
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hP : restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hD := restartFourDelta_derivative_coreRoot_ne_zero hcore i
  simp only [restartFourPhasePartnerRawWeight,
    restartFourPhaseCoefficientRawWeight, restartFourWeightQ]
  field_simp [hP, hD]

/-- The displayed quartic `Q` is the canonical partner polynomial on the
six-node fixed sheet. -/
theorem restartFourPhasePartnerPolynomial_P_eq_Q
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhasePartnerPolynomial d q a restartFourP =
      restartFourQ q := by
  have hraw := restartFourPhasePartnerRawWeight_P_eq_weightQ
    (a := a) hfactor hcore
  symm
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (by norm_num) (by simpa only [hraw] using hdetQ)
    (restartFourQ_isMonicOfDegree q)
  intro j
  let R : ℝ[X] := (X - C a) * X ^ (j : ℕ)
  have hR : IsMonicOfDegree R (1 + (j : ℕ)) :=
    (isMonicOfDegree_X_sub_one a).mul
      (isMonicOfDegree_X_pow ℝ (j : ℕ))
  have hRdegree : R.natDegree < 5 := by
    rw [hR.natDegree_eq]
    omega
  have hlag := sum_eval_div_nodal_derivative_eq_zero
    (restartFourCoreRoot d q) hcore hRdegree
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  rw [hraw]
  calc
    (∑ i : Fin 6,
        restartFourWeightQ d q a i *
          (restartFourQ q).eval (restartFourCoreRoot d q i) *
            restartFourCoreRoot d q i ^ (j : ℕ)) =
        restartFourC *
          ∑ i : Fin 6,
            (restartFourCoreRoot d q i - a) *
                restartFourCoreRoot d q i ^ (j : ℕ) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      have hprod := restartFour_coreRoot_product_eq_C hfactor i
      simp only [restartFourWeightQ]
      rw [show
        ((restartFourCoreRoot d q i - a) *
              restartFourP.eval (restartFourCoreRoot d q i) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i)) *
              (restartFourQ q).eval (restartFourCoreRoot d q i) *
              restartFourCoreRoot d q i ^ (j : ℕ) =
            (restartFourCoreRoot d q i - a) *
              (restartFourP.eval (restartFourCoreRoot d q i) *
                (restartFourQ q).eval (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ (j : ℕ) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) by ring,
        hprod]
      ring
    _ = 0 := by
      have hlag' :
          (∑ i : Fin 6,
            (restartFourCoreRoot d q i - a) *
                restartFourCoreRoot d q i ^ (j : ℕ) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i)) = 0 := by
        simpa [R, restartFourDelta, Lagrange.nodal, eval_mul,
          eval_sub, eval_X, eval_C, eval_pow] using hlag
      rw [hlag', mul_zero]

/-- Exact quotient and remainder of the fixed-sheet factor product. -/
theorem restartFourPhaseFactor_fixedSheet_quotient_remainder
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q) :
    restartFourPhaseFactorQuotient d q a restartFourP (restartFourQ q) =
        (X - C a) * restartFourH d q ∧
      restartFourPhaseFactorRemainder d q a restartFourP (restartFourQ q) =
        C restartFourC * (X - C a) := by
  let D := restartFourDelta d q
  let S : ℝ[X] := X - C a
  let quotient := S * restartFourH d q
  let remainder := C restartFourC * S
  have hpq : restartFourP * restartFourQ q =
      C restartFourC + restartFourH d q * D := by
    rw [← hfactor]
    unfold restartFourFminus
    ring
  have hdecomp :
      remainder + D * quotient =
        restartFourPhaseFactorProduct a restartFourP (restartFourQ q) := by
    dsimp only [remainder, quotient, D, S]
    rw [restartFourPhaseFactorProduct,
      show (X - C a) * restartFourP * restartFourQ q =
        (X - C a) * (restartFourP * restartFourQ q) by ring,
      hpq]
    ring
  have hdegree : remainder.degree < D.degree := by
    have hD := restartFourDelta_isMonicOfDegree d q
    have hDdegree : D.degree = (6 : WithBot ℕ) := by
      dsimp only [D]
      rw [degree_eq_natDegree hD.monic.ne_zero, hD.natDegree_eq]
      rfl
    have hr : remainder.natDegree ≤ 1 := by
      dsimp only [remainder, S]
      exact (natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C restartFourC).le
          (natDegree_X_sub_C_le a))).trans (by omega)
    by_cases hz : remainder = 0
    · rw [hz, degree_zero, hDdegree]
      exact WithBot.bot_lt_coe 6
    · rw [degree_eq_natDegree hz, hDdegree]
      exact_mod_cast hr.trans_lt (by omega : 1 < 6)
  have hu := Polynomial.div_modByMonic_unique quotient remainder
    (restartFourDelta_isMonicOfDegree d q).monic ⟨hdecomp, hdegree⟩
  simpa [restartFourPhaseFactorQuotient,
    restartFourPhaseFactorRemainder, quotient, remainder, D, S] using hu

/-- The intrinsic factor coordinates take their advertised fixed-sheet
values. -/
theorem restartFourPhaseFactor_fixedSheet_coordinates
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q) :
    restartFourPhaseFactorU d q a restartFourP (restartFourQ q) = 0 ∧
      restartFourPhaseFactorC d q a restartFourP (restartFourQ q) =
        restartFourC ∧
      restartFourPhaseFactorH d q a restartFourP (restartFourQ q) =
        restartFourH d q ∧
      restartFourPhaseNextRecoveryRoot d q a restartFourP (restartFourQ q) = a := by
  have hqr := restartFourPhaseFactor_fixedSheet_quotient_remainder
    (d := d) (q := q) (a := a) hfactor
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hU : restartFourPhaseFactorU d q a restartFourP
      (restartFourQ q) = 0 := by
    rw [restartFourPhaseFactorU, hqr.1]
    simp
  have hCcoord : restartFourPhaseFactorC d q a restartFourP
      (restartFourQ q) = restartFourC := by
    rw [restartFourPhaseFactorC, hqr.2]
    simp
  have hH : restartFourPhaseFactorH d q a restartFourP
      (restartFourQ q) = restartFourH d q := by
    rw [restartFourPhaseFactorH, hqr.1]
    exact Polynomial.mul_divByMonic_cancel_left _ (monic_X_sub_C a)
  have hnext : restartFourPhaseNextRecoveryRoot d q a restartFourP
      (restartFourQ q) = a := by
    rw [restartFourPhaseNextRecoveryRoot, hqr.2, hCcoord,
      coeff_C_mul]
    simp [hC]
  exact ⟨hU, hCcoord, hH, hnext⟩

end

end ProofProject
