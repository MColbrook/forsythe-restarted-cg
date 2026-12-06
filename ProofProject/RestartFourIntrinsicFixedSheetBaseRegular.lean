module

public import ProofProject.RestartFourIntrinsicFixedSheetGeneral

@[expose] public section


/-!
# Regularity of both displayed restart-four phases

The general fixed-sheet involution is specialized here to the displayed
`P,Q` pair.  These symmetric identities supply the nonzero base values from
which the full local fixed-sheet germ is obtained by openness.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 800000

/-- The coefficient state representing the displayed `Q` phase. -/
def restartFourPhaseCoefficientQState (q a : ℝ) :
    RestartFourPhaseCoefficientState :=
  (a, fun j : Fin 4 ↦ (restartFourQ q).coeff (j : ℕ))

@[simp]
theorem restartFourPhaseCoefficientQState_polynomial (q a : ℝ) :
    generalMonicPolynomial 4 (restartFourPhaseCoefficientQState q a).2 =
      restartFourQ q := by
  exact generalMonicPolynomial_lowerCoefficients_eq
    (by norm_num) (restartFourQ_isMonicOfDegree q)

/-- The coefficient chart based on `Q` is exactly the displayed `Q`-phase
weight, with the same scalar normalizer `C`. -/
theorem restartFourPhaseCoefficientWeight_Q_eq_weightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    restartFourPhaseCoefficientNormalizer d q a (restartFourQ q) =
        restartFourC ∧
      restartFourPhaseCoefficientWeight d q a (restartFourQ q) =
        restartFourWeightQ d q a := by
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hprod (i : Fin 6) := restartFour_coreRoot_product_eq_C hfactor i
  have hQne (i : Fin 6) :
      (restartFourQ q).eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hzero
    have hp := hprod i
    rw [hzero, mul_zero] at hp
    exact hC hp.symm
  have hraw (i : Fin 6) :
      restartFourC *
          restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) i =
        restartFourWeightQ d q a i := by
    simp only [restartFourPhaseCoefficientRawWeight, restartFourWeightQ]
    rw [← hprod i]
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      (restartFourP.eval (restartFourCoreRoot d q i) *
            (restartFourQ q).eval (restartFourCoreRoot d q i)) *
          ((restartFourCoreRoot d q i - a) *
            (((restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i))⁻¹ *
              ((restartFourQ q).eval (restartFourCoreRoot d q i))⁻¹)) =
        ((restartFourQ q).eval (restartFourCoreRoot d q i) *
            ((restartFourQ q).eval (restartFourCoreRoot d q i))⁻¹) *
          ((restartFourCoreRoot d q i - a) *
            restartFourP.eval (restartFourCoreRoot d q i) *
              ((restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i))⁻¹) := by ring
      _ = (restartFourCoreRoot d q i - a) *
          restartFourP.eval (restartFourCoreRoot d q i) *
            ((restartFourDelta d q).derivative.eval
              (restartFourCoreRoot d q i))⁻¹ := by
        rw [mul_inv_cancel₀ (hQne i), one_mul]
  have hsumQ := restartFourWeightQ_sum_eq_one (a := a) hcore
  have hsumRaw : restartFourC *
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) i) =
      1 := by
    rw [Finset.mul_sum]
    simpa only [hraw] using hsumQ
  have hsumRawValue :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) i) =
      restartFourC⁻¹ := by
    apply mul_left_cancel₀ hC
    rw [hsumRaw]
    exact (mul_inv_cancel₀ hC).symm
  have hnormalizer :
      restartFourPhaseCoefficientNormalizer d q a (restartFourQ q) =
        restartFourC := by
    rw [restartFourPhaseCoefficientNormalizer, hsumRawValue]
    exact inv_inv restartFourC
  refine ⟨hnormalizer, ?_⟩
  funext i
  rw [restartFourPhaseCoefficientWeight, hnormalizer]
  exact hraw i

/-- The raw squared partner of `Q` is the displayed `P` weight. -/
theorem restartFourPhasePartnerRawWeight_Q_eq_weightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    restartFourPhasePartnerRawWeight d q a (restartFourQ q) =
      restartFourWeightP d q a := by
  funext i
  let xi := restartFourCoreRoot d q i
  let pv := restartFourP.eval xi
  let qv := (restartFourQ q).eval xi
  let dv := (restartFourDelta d q).derivative.eval xi
  have hpq : pv * qv = restartFourC := by
    simpa [pv, qv, xi] using restartFour_coreRoot_product_eq_C hfactor i
  have hp : pv ≠ 0 := by
    intro hpzero
    rw [hpzero, zero_mul] at hpq
    norm_num [restartFourC] at hpq
  have hqv : qv ≠ 0 := by
    intro hqzero
    rw [hqzero, mul_zero] at hpq
    norm_num [restartFourC] at hpq
  have hdv : dv ≠ 0 := by
    simpa [dv, xi] using restartFourDelta_derivative_coreRoot_ne_zero hcore i
  change ((xi - a) / (qv * dv)) * qv ^ 2 = (xi - a) * qv / dv
  field_simp [hqv, hdv]

/-- Consequently the canonical partner of the displayed `Q` phase is `P`. -/
theorem restartFourPhasePartnerPolynomial_Q_eq_P
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0) :
    restartFourPhasePartnerPolynomial d q a (restartFourQ q) =
      restartFourP := by
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    norm_num [restartFourC] at hprod
  have hcanonical := restartFourPhasePolynomial_eq_canonicalMonicPolynomial
    hcore restartFourP_isMonicOfDegree hPeval
      (by
        rw [(restartFourPhaseCoefficientWeight_P_eq_weightP
          (a := a) hfactor hcore).2]
        exact hdetP)
  unfold restartFourPhasePartnerPolynomial
  rw [restartFourPhasePartnerRawWeight_Q_eq_weightP hfactor hcore]
  rw [(restartFourPhaseCoefficientWeight_P_eq_weightP
    (a := a) hfactor hcore).2] at hcanonical
  exact hcanonical.symm

/-- Swapping `P,Q` leaves all intrinsic fixed-sheet factor coordinates
unchanged. -/
theorem restartFourPhaseFactor_swappedFixedSheet_coordinates
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q) :
    restartFourPhaseFactorU d q a (restartFourQ q) restartFourP = 0 ∧
      restartFourPhaseFactorC d q a (restartFourQ q) restartFourP =
        restartFourC ∧
      restartFourPhaseFactorH d q a (restartFourQ q) restartFourP =
        restartFourH d q ∧
      restartFourPhaseNextRecoveryRoot d q a (restartFourQ q) restartFourP =
        a := by
  have hfixed := restartFourPhaseFactor_fixedSheet_coordinates
    (d := d) (q := q) (a := a) hfactor
  have hproduct : restartFourPhaseFactorProduct a (restartFourQ q)
      restartFourP =
      restartFourPhaseFactorProduct a restartFourP (restartFourQ q) := by
    unfold restartFourPhaseFactorProduct
    ring
  have hquotient : restartFourPhaseFactorQuotient d q a (restartFourQ q)
      restartFourP =
      restartFourPhaseFactorQuotient d q a restartFourP (restartFourQ q) := by
    unfold restartFourPhaseFactorQuotient
    rw [hproduct]
  have hremainder : restartFourPhaseFactorRemainder d q a (restartFourQ q)
      restartFourP =
      restartFourPhaseFactorRemainder d q a restartFourP (restartFourQ q) := by
    unfold restartFourPhaseFactorRemainder
    rw [hproduct]
  simpa [restartFourPhaseFactorU, restartFourPhaseFactorC,
    restartFourPhaseFactorH, restartFourPhaseNextRecoveryRoot,
    hquotient, hremainder] using hfixed

/-! ## The two displayed coefficient states and all of their denominators -/

theorem restartFour_finiteMomentGram_const_mul_eq_smul
    {J : Type*} [Fintype J]
    (r : ℕ) (nu v : J → ℝ) (c : ℝ) :
    finiteMomentGram r nu (fun i ↦ c * v i) =
      c • finiteMomentGram r nu v := by
  ext j k
  unfold finiteMomentGram
  change (∑ i, c * v i * nu i ^ ((j : ℕ) + (k : ℕ))) =
    c * ∑ i, v i * nu i ^ ((j : ℕ) + (k : ℕ))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem restartFour_finiteMomentGram_const_mul_det_ne_zero
    {J : Type*} [Fintype J]
    {r : ℕ} {nu v : J → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hdet : (finiteMomentGram r nu v).det ≠ 0) :
    (finiteMomentGram r nu (fun i ↦ c * v i)).det ≠ 0 := by
  rw [restartFour_finiteMomentGram_const_mul_eq_smul, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hdet

theorem restartFourPhaseCoefficientRawWeight_P_eq_invC_mul_weightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    restartFourPhaseCoefficientRawWeight d q a restartFourP =
      fun i ↦ restartFourC⁻¹ * restartFourWeightP d q a i := by
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a) hfactor hcore).2
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a) hfactor hcore).1
  funext i
  have hi := congrFun hweight i
  rw [restartFourPhaseCoefficientWeight, hnormalizer] at hi
  change restartFourC *
      restartFourPhaseCoefficientRawWeight d q a restartFourP i =
        restartFourWeightP d q a i at hi
  calc
    restartFourPhaseCoefficientRawWeight d q a restartFourP i =
        restartFourC⁻¹ *
          (restartFourC *
            restartFourPhaseCoefficientRawWeight d q a restartFourP i) := by
              field_simp [hC]
    _ = restartFourC⁻¹ * restartFourWeightP d q a i := by rw [hi]

theorem restartFourPhaseCoefficientRawWeight_Q_eq_invC_mul_weightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) =
      fun i ↦ restartFourC⁻¹ * restartFourWeightQ d q a i := by
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hweight :=
    (restartFourPhaseCoefficientWeight_Q_eq_weightQ
      (a := a) hfactor hcore).2
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_Q_eq_weightQ
      (a := a) hfactor hcore).1
  funext i
  have hi := congrFun hweight i
  rw [restartFourPhaseCoefficientWeight, hnormalizer] at hi
  change restartFourC *
      restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) i =
        restartFourWeightQ d q a i at hi
  calc
    restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) i =
        restartFourC⁻¹ *
          (restartFourC *
            restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) i) := by
              field_simp [hC]
    _ = restartFourC⁻¹ * restartFourWeightQ d q a i := by rw [hi]

theorem restartFourPhaseCoefficientRawWeight_P_sum_ne
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q a restartFourP i) ≠ 0 := by
  intro hzero
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a) hfactor hcore).1
  rw [restartFourPhaseCoefficientNormalizer, hzero, inv_zero] at hnormalizer
  norm_num [restartFourC] at hnormalizer

theorem restartFourPhaseCoefficientRawWeight_Q_sum_ne
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q a (restartFourQ q) i) ≠ 0 := by
  intro hzero
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_Q_eq_weightQ
      (a := a) hfactor hcore).1
  rw [restartFourPhaseCoefficientNormalizer, hzero, inv_zero] at hnormalizer
  norm_num [restartFourC] at hnormalizer

theorem restartFourP_eval_core_ne
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q) (i : Fin 6) :
    restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
  intro hzero
  have hprod := restartFour_coreRoot_product_eq_C hfactor i
  rw [hzero, zero_mul] at hprod
  norm_num [restartFourC] at hprod

theorem restartFourQ_eval_core_ne
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q) (i : Fin 6) :
    (restartFourQ q).eval (restartFourCoreRoot d q i) ≠ 0 := by
  intro hzero
  have hprod := restartFour_coreRoot_product_eq_C hfactor i
  rw [hzero, mul_zero] at hprod
  norm_num [restartFourC] at hprod

theorem restartFourPhaseSuccessorState_base_eq_QState
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseSuccessorState d q
        (restartFourPhaseCoefficientBase a) =
      restartFourPhaseCoefficientQState q a := by
  have hpartner := restartFourPhasePartnerPolynomial_P_eq_Q
    (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hfixed := restartFourPhaseFactor_fixedSheet_coordinates
    (d := d) (q := q) (a := a) hfactor
  apply Prod.ext
  · change restartFourPhaseNextRecoveryRoot d q a
      (generalMonicPolynomial 4 (restartFourPhaseCoefficientBase a).2)
      (restartFourPhasePartnerPolynomial d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2)) = a
    rw [restartFourPhaseCoefficientBase_polynomial, hpartner]
    exact hfixed.2.2.2
  · funext j
    change (restartFourPhasePartnerPolynomial d q a
      (generalMonicPolynomial 4
        (restartFourPhaseCoefficientBase a).2)).coeff (j : ℕ) =
      (restartFourQ q).coeff (j : ℕ)
    rw [restartFourPhaseCoefficientBase_polynomial, hpartner]

theorem restartFourPhaseSuccessorState_QState_eq_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0) :
    restartFourPhaseSuccessorState d q
        (restartFourPhaseCoefficientQState q a) =
      restartFourPhaseCoefficientBase a := by
  have hpartner := restartFourPhasePartnerPolynomial_Q_eq_P
    (d := d) (q := q) (a := a) hfactor hcore hdetP
  have hfixed := restartFourPhaseFactor_swappedFixedSheet_coordinates
    (d := d) (q := q) (a := a) hfactor
  apply Prod.ext
  · change restartFourPhaseNextRecoveryRoot d q a
      (generalMonicPolynomial 4 (restartFourPhaseCoefficientQState q a).2)
      (restartFourPhasePartnerPolynomial d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientQState q a).2)) = a
    rw [restartFourPhaseCoefficientQState_polynomial, hpartner]
    exact hfixed.2.2.2
  · funext j
    change (restartFourPhasePartnerPolynomial d q a
      (generalMonicPolynomial 4
        (restartFourPhaseCoefficientQState q a).2)).coeff (j : ℕ) =
      restartFourP.coeff (j : ℕ)
    rw [restartFourPhaseCoefficientQState_polynomial, hpartner]

end

end ProofProject
