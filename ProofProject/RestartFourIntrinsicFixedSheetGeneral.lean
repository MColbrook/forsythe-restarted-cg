module

public import ProofProject.RestartFourIntrinsicFixedSheetReturn
public import ProofProject.RestartFourPhasePartnerFactor
public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


/-!
# The full intrinsic fixed sheet at restart four

This file proves the nonlinear factor identities before imposing a
particular local chart. A coefficient state is advanced to the recovery
root and monic polynomial of its canonical squared-weight partner. On the
zero-intrinsic-normal locus the partner operation is an involution, so the
two-block core return is the identity. The result is stated first
on the natural regular locus; openness will later turn it into a germ at the
certified fixed sheet.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 1200000

/-- The coefficient state after one canonical core block. -/
def restartFourPhaseSuccessorState
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) :
    RestartFourPhaseCoefficientState :=
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhasePartnerPolynomial d q c.1 A
  (restartFourPhaseNextRecoveryRoot d q c.1 A B,
    fun j : Fin 4 ↦ B.coeff (j : ℕ))

@[simp]
theorem restartFourPhaseSuccessorState_polynomial
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) :
    generalMonicPolynomial 4 (restartFourPhaseSuccessorState d q c).2 =
      restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2) := by
  exact generalMonicPolynomial_lowerCoefficients_eq
    (by norm_num)
    (restartFourPhasePartnerPolynomial_isMonicOfDegree d q c.1
      (generalMonicPolynomial 4 c.2))

/-- The partner raw weight is the outgoing coefficient raw weight multiplied
by the exact factor-coordinate scalar. -/
theorem restartFourPhasePartnerRawWeight_eq_factorC_mul_successorRawWeight
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))).det ≠ 0)
    (hC : restartFourPhaseFactorC d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) ≠ 0)
    (hBeval : ∀ i : Fin 6,
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)).eval
          (restartFourCoreRoot d q i) ≠ 0) :
    ∀ i : Fin 6,
      restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i =
        restartFourPhaseFactorC d q c.1
            (generalMonicPolynomial 4 c.2)
            (restartFourPhasePartnerPolynomial d q c.1
              (generalMonicPolynomial 4 c.2)) *
          restartFourPhaseCoefficientRawWeight d q
            (restartFourPhaseSuccessorState d q c).1
            (generalMonicPolynomial 4
              (restartFourPhaseSuccessorState d q c).2) i := by
  intro i
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhasePartnerPolynomial d q c.1 A
  let xi := restartFourCoreRoot d q i
  let dv := (restartFourDelta d q).derivative.eval xi
  let Cc := restartFourPhaseFactorC d q c.1 A B
  let a' := restartFourPhaseNextRecoveryRoot d q c.1 A B
  have hdv : dv ≠ 0 := by
    simpa [dv, xi] using
      restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hBi : B.eval xi ≠ 0 := by
    simpa [B, A, xi] using hBeval i
  have hidentity := restartFourPhasePartner_coordinate_identity
    (d := d) (q := q) (a := c.1) (A := A)
      hcore (by simpa [A] using hAeval) (by simpa [A] using hdetRaw)
        (by simpa [A, B, Cc] using hC)
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval xi) hidentity
  have hdelta : (restartFourDelta d q).eval xi = 0 := by
    rw [restartFourDelta, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [xi]
  have hfactor :
      (xi - c.1) * A.eval xi * B.eval xi = Cc * (xi - a') := by
    simpa [restartFourPhaseFactorProduct, eval_mul, eval_add, eval_sub,
      eval_X, eval_C, hdelta, A, B, Cc, a', xi] using heval
  rw [restartFourPhaseSuccessorState_polynomial]
  change ((xi - c.1) / (A.eval xi * dv)) * A.eval xi ^ 2 =
    Cc * ((xi - a') / (B.eval xi * dv))
  have hAi : A.eval xi ≠ 0 := by
    simpa [A, xi] using hAeval i
  field_simp [hAi, hBi, hdv]
  nlinarith

/-- One monic squared-weight block advances the coefficient chart to the
partner state. All hypotheses are exactly the regular denominators
of the two coefficient presentations. -/
theorem restartFourPhase_monicSquaredWeightMap_eq_successorWeight
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hraw :
      (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q c.1
        (generalMonicPolynomial 4 c.2) i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c)).det ≠ 0)
    (hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))).det ≠ 0)
    (hC : restartFourPhaseFactorC d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) ≠ 0)
    (hBeval : ∀ i : Fin 6,
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)).eval
          (restartFourCoreRoot d q i) ≠ 0)
    (hrawNext :
      (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q
        (restartFourPhaseSuccessorState d q c).1
        (generalMonicPolynomial 4
          (restartFourPhaseSuccessorState d q c).2) i) ≠ 0)
    (henergy : canonicalMonicEnergy 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q c) ≠ 0) :
    generalMonicSquaredWeightMap 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c) =
      restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseSuccessorState d q c) := by
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhasePartnerPolynomial d q c.1 A
  let nu := restartFourPhaseCoefficientNormalizer d q c.1 A
  let Cc := restartFourPhaseFactorC d q c.1 A B
  let c' := restartFourPhaseSuccessorState d q c
  let nextRaw := restartFourPhaseCoefficientRawWeight d q c'.1
    (generalMonicPolynomial 4 c'.2)
  have hcanonical : A = canonicalMonicPolynomial 4
      (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q c) := by
    exact restartFourPhasePolynomial_eq_canonicalMonicPolynomial
      hcore (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
        (by simpa [A] using hAeval) hdet
  have hpartner (i : Fin 6) :
      restartFourPhasePartnerRawWeight d q c.1 A i = Cc * nextRaw i := by
    simpa only [A, B, Cc, c', nextRaw] using
      restartFourPhasePartnerRawWeight_eq_factorC_mul_successorRawWeight
        hcore hAeval hdetRaw hC hBeval i
  have henergyEq : canonicalMonicEnergy 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q c) =
        nu * ∑ i : Fin 6,
          restartFourPhasePartnerRawWeight d q c.1 A i := by
    unfold canonicalMonicEnergy
    rw [← hcanonical, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    change (nu * restartFourPhaseCoefficientRawWeight d q c.1 A i) *
        A.eval (restartFourCoreRoot d q i) ^ 2 =
      nu * restartFourPhasePartnerRawWeight d q c.1 A i
    rw [restartFourPhasePartnerRawWeight]
    ring
  have hpartnerSum :
      (∑ i : Fin 6,
        restartFourPhasePartnerRawWeight d q c.1 A i) =
        Cc * ∑ i : Fin 6, nextRaw i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    exact hpartner i
  have hnu : nu ≠ 0 := by
    exact inv_ne_zero hraw
  have hCc : Cc ≠ 0 := by simpa [Cc, B, A] using hC
  have hnextRaw : (∑ i : Fin 6, nextRaw i) ≠ 0 := by
    simpa [nextRaw, c'] using hrawNext
  have hscalar : nu /
        canonicalMonicEnergy 4 (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientChartToWeight d q c) * Cc =
      restartFourPhaseCoefficientNormalizer d q c'.1
        (generalMonicPolynomial 4 c'.2) := by
    rw [henergyEq, hpartnerSum]
    unfold restartFourPhaseCoefficientNormalizer
    change nu / (nu * (Cc * ∑ i : Fin 6, nextRaw i)) * Cc =
      (∑ i : Fin 6, nextRaw i)⁻¹
    field_simp [hnu, hCc, hnextRaw]
  funext i
  unfold generalMonicSquaredWeightMap
  rw [← hcanonical]
  change (nu * restartFourPhaseCoefficientRawWeight d q c.1 A i) *
      A.eval (restartFourCoreRoot d q i) ^ 2 /
        canonicalMonicEnergy 4 (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientChartToWeight d q c) =
    restartFourPhaseCoefficientNormalizer d q c'.1
        (generalMonicPolynomial 4 c'.2) * nextRaw i
  calc
    _ = (nu /
          canonicalMonicEnergy 4 (restartFourCoreRoot d q)
            (restartFourPhaseCoefficientChartToWeight d q c)) *
          (restartFourPhaseCoefficientRawWeight d q c.1 A i *
            A.eval (restartFourCoreRoot d q i) ^ 2) := by ring
    _ = (nu /
          canonicalMonicEnergy 4 (restartFourCoreRoot d q)
            (restartFourPhaseCoefficientChartToWeight d q c)) *
          restartFourPhasePartnerRawWeight d q c.1 A i := by rfl
    _ = (nu /
          canonicalMonicEnergy 4 (restartFourCoreRoot d q)
            (restartFourPhaseCoefficientChartToWeight d q c)) *
          (Cc * nextRaw i) := by rw [hpartner i]
    _ = _ := by rw [← hscalar]; ring

/-- Vanishing intrinsic normal means that the recovery root is unchanged by
one phase block. -/
theorem restartFourPhaseSuccessorState_fst_eq_of_factorU_zero
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))).det ≠ 0)
    (hC : restartFourPhaseFactorC d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) ≠ 0)
    (hU : restartFourPhaseFactorU d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) = 0) :
    (restartFourPhaseSuccessorState d q c).1 = c.1 := by
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhasePartnerPolynomial d q c.1 A
  let Cc := restartFourPhaseFactorC d q c.1 A B
  let a' := restartFourPhaseNextRecoveryRoot d q c.1 A B
  have hidentity := restartFourPhasePartner_coordinate_identity
    (d := d) (q := q) (a := c.1) (A := A)
      hcore (by simpa [A] using hAeval) (by simpa [A] using hdetRaw)
        (by simpa [A, B, Cc] using hC)
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval c.1) hidentity
  have hscalar : Cc * (c.1 - a') = 0 := by
    simpa [restartFourPhaseFactorProduct, eval_mul, eval_add, eval_sub,
      eval_X, eval_C, A, B, Cc, a', hU] using heval
  have ha' : a' = c.1 := by
    have hzero : c.1 - a' = 0 :=
      (mul_eq_zero.mp hscalar).resolve_left
        (by simpa [Cc, B, A] using hC)
    exact (sub_eq_zero.mp hzero).symm
  simpa [restartFourPhaseSuccessorState, A, B, a'] using ha'

/-- On the zero-normal sheet, the raw weight defining the second partner is
the original coefficient raw weight multiplied by the first factor scalar. -/
theorem restartFourPhase_secondPartnerRawWeight_eq_factorC_mul_incomingRaw
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hdetPartnerRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))).det ≠ 0)
    (hC : restartFourPhaseFactorC d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) ≠ 0)
    (hU : restartFourPhaseFactorU d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) = 0)
    (hBeval : ∀ i : Fin 6,
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)).eval
          (restartFourCoreRoot d q i) ≠ 0) :
    restartFourPhasePartnerRawWeight d q
        (restartFourPhaseSuccessorState d q c).1
        (generalMonicPolynomial 4
          (restartFourPhaseSuccessorState d q c).2) =
      fun i ↦ restartFourPhaseFactorC d q c.1
          (generalMonicPolynomial 4 c.2)
          (restartFourPhasePartnerPolynomial d q c.1
            (generalMonicPolynomial 4 c.2)) *
        restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i := by
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhasePartnerPolynomial d q c.1 A
  let Cc := restartFourPhaseFactorC d q c.1 A B
  let c' := restartFourPhaseSuccessorState d q c
  have hc' : c'.1 = c.1 := by
    simpa [c', A, B] using
      restartFourPhaseSuccessorState_fst_eq_of_factorU_zero
        hcore hAeval hdetPartnerRaw hC hU
  have ha' : restartFourPhaseNextRecoveryRoot d q c.1 A B = c.1 := by
    simpa [c', restartFourPhaseSuccessorState, A, B] using hc'
  have hidentity := restartFourPhasePartner_coordinate_identity
    (d := d) (q := q) (a := c.1) (A := A)
      hcore (by simpa [A] using hAeval)
        (by simpa [A] using hdetPartnerRaw)
        (by simpa [A, B, Cc] using hC)
  funext i
  let xi := restartFourCoreRoot d q i
  let dv := (restartFourDelta d q).derivative.eval xi
  have hAi : A.eval xi ≠ 0 := by simpa [A, xi] using hAeval i
  have hBi : B.eval xi ≠ 0 := by simpa [B, A, xi] using hBeval i
  have hdv : dv ≠ 0 := by
    simpa [dv, xi] using
      restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval xi) hidentity
  have hdelta : (restartFourDelta d q).eval xi = 0 := by
    rw [restartFourDelta, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [xi]
  have hfactor :
      (xi - c.1) * A.eval xi * B.eval xi = Cc * (xi - c.1) := by
    simpa [restartFourPhaseFactorProduct, eval_mul, eval_add, eval_sub,
      eval_X, eval_C, hdelta, A, B, Cc, ha', hU, c', xi] using heval
  rw [restartFourPhaseSuccessorState_polynomial]
  change ((xi - c'.1) / (B.eval xi * dv)) * B.eval xi ^ 2 =
    Cc * ((xi - c.1) / (A.eval xi * dv))
  rw [hc']
  field_simp [hAi, hBi, hdv]
  nlinarith

/-- On the zero-normal sheet the canonical partner of the successor phase is
the original monic phase polynomial. -/
theorem restartFourPhaseSuccessor_partner_eq_original_of_factorU_zero
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hraw :
      (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q c.1
        (generalMonicPolynomial 4 c.2) i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c)).det ≠ 0)
    (hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))).det ≠ 0)
    (hdetPartnerRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))).det ≠ 0)
    (hC : restartFourPhaseFactorC d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) ≠ 0)
    (hU : restartFourPhaseFactorU d q c.1
      (generalMonicPolynomial 4 c.2)
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)) = 0)
    (hBeval : ∀ i : Fin 6,
      (restartFourPhasePartnerPolynomial d q c.1
        (generalMonicPolynomial 4 c.2)).eval
          (restartFourCoreRoot d q i) ≠ 0)
    (hdetSecondRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q
          (restartFourPhaseSuccessorState d q c).1
          (generalMonicPolynomial 4
            (restartFourPhaseSuccessorState d q c).2))).det ≠ 0) :
    restartFourPhasePartnerPolynomial d q
        (restartFourPhaseSuccessorState d q c).1
        (generalMonicPolynomial 4
          (restartFourPhaseSuccessorState d q c).2) =
      generalMonicPolynomial 4 c.2 := by
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhasePartnerPolynomial d q c.1 A
  let Cc := restartFourPhaseFactorC d q c.1 A B
  let c' := restartFourPhaseSuccessorState d q c
  let raw := restartFourPhaseCoefficientRawWeight d q c.1 A
  let secondRaw := restartFourPhasePartnerRawWeight d q c'.1 B
  have hsecondEq : secondRaw = fun i ↦ Cc * raw i := by
    simpa only [secondRaw, c', B, Cc, raw, A,
      restartFourPhaseSuccessorState_polynomial] using
        restartFourPhase_secondPartnerRawWeight_eq_factorC_mul_incomingRaw
          hcore hAeval hdetPartnerRaw hC hU hBeval
  have hnu : restartFourPhaseCoefficientNormalizer d q c.1 A ≠ 0 := by
    exact inv_ne_zero hraw
  have hweightEq : restartFourPhaseCoefficientChartToWeight d q c =
      fun i ↦ restartFourPhaseCoefficientNormalizer d q c.1 A * raw i := by
    rfl
  have hcanonicalWeight : A = canonicalMonicPolynomial 4
      (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q c) := by
    exact restartFourPhasePolynomial_eq_canonicalMonicPolynomial
      hcore (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
        (by simpa [A] using hAeval) hdet
  have hdetScaled :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (fun i ↦ restartFourPhaseCoefficientNormalizer d q c.1 A *
          raw i)).det ≠ 0 := by
    rw [← hweightEq]
    exact hdet
  have hcanonicalRaw : A = canonicalMonicPolynomial 4
      (restartFourCoreRoot d q) raw := by
    rw [hcanonicalWeight, hweightEq,
      canonicalMonicPolynomial_commonScale hnu hdetRaw hdetScaled]
  have hCc : Cc ≠ 0 := by simpa [Cc, B, A] using hC
  have hcanonicalSecond : canonicalMonicPolynomial 4
      (restartFourCoreRoot d q) secondRaw =
      canonicalMonicPolynomial 4 (restartFourCoreRoot d q) raw := by
    rw [hsecondEq]
    exact canonicalMonicPolynomial_commonScale hCc hdetRaw
      (by
        rw [← hsecondEq]
        rw [restartFourPhaseSuccessorState_polynomial] at hdetSecondRaw
        simpa only [secondRaw, c', B, A] using hdetSecondRaw)
  unfold restartFourPhasePartnerPolynomial
  rw [restartFourPhaseSuccessorState_polynomial]
  exact hcanonicalSecond.trans hcanonicalRaw.symm

/-- Recovery-root preservation and return of the original monic partner make
the phase successor an exact involution. -/
theorem restartFourPhaseSuccessorState_involutive_of_root_and_partner
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hroot : (restartFourPhaseSuccessorState d q c).1 = c.1)
    (hpartner :
      restartFourPhasePartnerPolynomial d q
          (restartFourPhaseSuccessorState d q c).1
          (generalMonicPolynomial 4
            (restartFourPhaseSuccessorState d q c).2) =
        generalMonicPolynomial 4 c.2) :
    restartFourPhaseSuccessorState d q
        (restartFourPhaseSuccessorState d q c) = c := by
  let c' := restartFourPhaseSuccessorState d q c
  let A := generalMonicPolynomial 4 c.2
  let B := generalMonicPolynomial 4 c'.2
  have hB : B = restartFourPhasePartnerPolynomial d q c.1 A := by
    simpa [B, c', A] using restartFourPhaseSuccessorState_polynomial d q c
  have hpartner' : restartFourPhasePartnerPolynomial d q c'.1 B = A := by
    simpa [c', B, A] using hpartner
  have hproduct : restartFourPhaseFactorProduct c.1 B A =
      restartFourPhaseFactorProduct c.1 A B := by
    unfold restartFourPhaseFactorProduct
    ring
  have hremainder : restartFourPhaseFactorRemainder d q c.1 B A =
      restartFourPhaseFactorRemainder d q c.1 A B := by
    unfold restartFourPhaseFactorRemainder
    rw [hproduct]
  apply Prod.ext
  · change restartFourPhaseNextRecoveryRoot d q c'.1 B
        (restartFourPhasePartnerPolynomial d q c'.1 B) = c.1
    rw [hpartner', hroot]
    unfold restartFourPhaseNextRecoveryRoot restartFourPhaseFactorC
    rw [hremainder]
    have hc' : c'.1 = restartFourPhaseNextRecoveryRoot d q c.1 A B := by
      change restartFourPhaseNextRecoveryRoot d q c.1 A
          (restartFourPhasePartnerPolynomial d q c.1 A) =
        restartFourPhaseNextRecoveryRoot d q c.1 A B
      rw [hB]
    have hnext : restartFourPhaseNextRecoveryRoot d q c.1 A B = c.1 :=
      hc'.symm.trans hroot
    simpa [restartFourPhaseNextRecoveryRoot,
      restartFourPhaseFactorC] using hnext
  · funext j
    change (restartFourPhasePartnerPolynomial d q c'.1 B).coeff (j : ℕ) =
      c.2 j
    rw [hpartner']
    exact generalMonicPolynomial_coeff_fin c.2 j

/-- The regular denominators needed for one exact coefficient-chart block. -/
structure RestartFourPhaseStepRegular
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) : Prop where
  core_injective : Function.Injective (restartFourCoreRoot d q)
  incoming_eval_ne : ∀ i : Fin 6,
    (generalMonicPolynomial 4 c.2).eval
      (restartFourCoreRoot d q i) ≠ 0
  incoming_raw_sum_ne :
    (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q c.1
      (generalMonicPolynomial 4 c.2) i) ≠ 0
  incoming_weight_det_ne :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q c)).det ≠ 0
  partner_raw_det_ne :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhasePartnerRawWeight d q c.1
        (generalMonicPolynomial 4 c.2))).det ≠ 0
  factorC_ne : restartFourPhaseFactorC d q c.1
    (generalMonicPolynomial 4 c.2)
    (restartFourPhasePartnerPolynomial d q c.1
      (generalMonicPolynomial 4 c.2)) ≠ 0
  partner_eval_ne : ∀ i : Fin 6,
    (restartFourPhasePartnerPolynomial d q c.1
      (generalMonicPolynomial 4 c.2)).eval
        (restartFourCoreRoot d q i) ≠ 0
  successor_raw_sum_ne :
    (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q
      (restartFourPhaseSuccessorState d q c).1
      (generalMonicPolynomial 4
        (restartFourPhaseSuccessorState d q c).2) i) ≠ 0
  incoming_energy_ne : canonicalMonicEnergy 4 (restartFourCoreRoot d q)
    (restartFourPhaseCoefficientChartToWeight d q c) ≠ 0

/-- One-step regularity in packaged form. -/
theorem RestartFourPhaseStepRegular.monicSquaredWeightMap_eq_successorWeight
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (h : RestartFourPhaseStepRegular d q c) :
    generalMonicSquaredWeightMap 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c) =
      restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseSuccessorState d q c) := by
  exact restartFourPhase_monicSquaredWeightMap_eq_successorWeight
    h.core_injective h.incoming_eval_ne h.incoming_raw_sum_ne
      h.incoming_weight_det_ne h.partner_raw_det_ne h.factorC_ne
      h.partner_eval_ne h.successor_raw_sum_ne h.incoming_energy_ne

/-- Regularity for both blocks, plus the one extra unnormalised Gram matrix
needed to identify the returned partner, on the zero-normal sheet. -/
structure RestartFourPhaseZeroNormalTwoStepRegular
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) : Prop where
  first : RestartFourPhaseStepRegular d q c
  second : RestartFourPhaseStepRegular d q
    (restartFourPhaseSuccessorState d q c)
  incoming_raw_det_ne :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientRawWeight d q c.1
        (generalMonicPolynomial 4 c.2))).det ≠ 0
  normal_zero : restartFourPhaseFactorU d q c.1
    (generalMonicPolynomial 4 c.2)
    (restartFourPhasePartnerPolynomial d q c.1
      (generalMonicPolynomial 4 c.2)) = 0

/-- The coefficient-chart monic squared-weight map is exactly two-periodic
on the full local zero-normal sheet. -/
theorem RestartFourPhaseZeroNormalTwoStepRegular.monicSquaredWeightReturn
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (h : RestartFourPhaseZeroNormalTwoStepRegular d q c) :
    generalMonicSquaredWeightMap 4 (restartFourCoreRoot d q)
        (generalMonicSquaredWeightMap 4 (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientChartToWeight d q c)) =
      restartFourPhaseCoefficientChartToWeight d q c := by
  have hroot : (restartFourPhaseSuccessorState d q c).1 = c.1 :=
    restartFourPhaseSuccessorState_fst_eq_of_factorU_zero
      h.first.core_injective h.first.incoming_eval_ne
        h.first.partner_raw_det_ne h.first.factorC_ne h.normal_zero
  have hpartner :
      restartFourPhasePartnerPolynomial d q
          (restartFourPhaseSuccessorState d q c).1
          (generalMonicPolynomial 4
            (restartFourPhaseSuccessorState d q c).2) =
        generalMonicPolynomial 4 c.2 :=
    restartFourPhaseSuccessor_partner_eq_original_of_factorU_zero
      h.first.core_injective h.first.incoming_eval_ne
        h.first.incoming_raw_sum_ne h.first.incoming_weight_det_ne
        h.incoming_raw_det_ne h.first.partner_raw_det_ne
        h.first.factorC_ne h.normal_zero h.first.partner_eval_ne
        h.second.partner_raw_det_ne
  have hinvolutive : restartFourPhaseSuccessorState d q
      (restartFourPhaseSuccessorState d q c) = c :=
    restartFourPhaseSuccessorState_involutive_of_root_and_partner
      hroot hpartner
  rw [h.first.monicSquaredWeightMap_eq_successorWeight,
    h.second.monicSquaredWeightMap_eq_successorWeight, hinvolutive]

/-- The same exact fixed-sheet identity for the normalized-residual
presentation used by the canonical return. -/
theorem RestartFourPhaseZeroNormalTwoStepRegular.squaredWeightReturn
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (h : RestartFourPhaseZeroNormalTwoStepRegular d q c)
    (hzero : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q c)).eval 0 ≠ 0)
    (hzeroNext : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseSuccessorState d q c))).eval 0 ≠ 0) :
    generalSquaredWeightMap 4 (restartFourCoreRoot d q)
        (generalSquaredWeightMap 4 (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientChartToWeight d q c)) =
      restartFourPhaseCoefficientChartToWeight d q c := by
  rw [generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c) hzero,
    h.first.monicSquaredWeightMap_eq_successorWeight,
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q
          (restartFourPhaseSuccessorState d q c)) hzeroNext]
  have hreturn := h.monicSquaredWeightReturn
  rw [h.first.monicSquaredWeightMap_eq_successorWeight] at hreturn
  exact hreturn

/-! ## Passing between the six-node core and the selected eight-node face -/

/-- Insert a six-node core weight into the selected eight-node face. -/
def restartFourEmbedCoreWeight (w : Fin 6 → ℝ) : Fin 8 → ℝ :=
  ![w 0, w 1, w 2, w 3, w 4, w 5, 0, 0]

theorem restartFour_finiteMomentGram_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) =
      finiteMomentGram 4 (restartFourCoreRoot d q) w := by
  apply Matrix.ext
  intro j k
  simp [finiteMomentGram, restartFourEmbedCoreWeight,
    restartFourSelectedSpectrum, Fin.sum_univ_succ]

theorem restartFour_generalMonicMomentTail_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    generalMonicMomentTail 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) =
      generalMonicMomentTail 4 (restartFourCoreRoot d q) w := by
  funext j
  simp [generalMonicMomentTail, restartFourEmbedCoreWeight,
    restartFourSelectedSpectrum, Fin.sum_univ_succ]

theorem restartFour_canonicalMonicPolynomial_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) =
      canonicalMonicPolynomial 4 (restartFourCoreRoot d q) w := by
  unfold canonicalMonicPolynomial generalMonicCoefficients
  rw [restartFour_finiteMomentGram_embedCoreWeight,
    restartFour_generalMonicMomentTail_embedCoreWeight]

theorem restartFour_canonicalResidualPolynomial_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    canonicalResidualPolynomial 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) =
      canonicalResidualPolynomial 4 (restartFourCoreRoot d q) w := by
  unfold canonicalResidualPolynomial
  rw [restartFour_canonicalMonicPolynomial_embedCoreWeight]

theorem restartFour_canonicalResidualEnergy_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    canonicalResidualEnergy 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) =
      canonicalResidualEnergy 4 (restartFourCoreRoot d q) w := by
  unfold canonicalResidualEnergy
  rw [restartFour_canonicalResidualPolynomial_embedCoreWeight]
  simp [restartFourEmbedCoreWeight, restartFourSelectedSpectrum,
    Fin.sum_univ_succ]

/-- A canonical squared-weight block preserves the selected zero-external
face and agrees there with the six-node core block. -/
theorem restartFour_generalSquaredWeightMap_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) =
      restartFourEmbedCoreWeight
        (generalSquaredWeightMap 4 (restartFourCoreRoot d q) w) := by
  funext i
  unfold generalSquaredWeightMap
  rw [restartFour_canonicalResidualPolynomial_embedCoreWeight,
    restartFour_canonicalResidualEnergy_embedCoreWeight]
  fin_cases i <;>
    simp [restartFourEmbedCoreWeight, restartFourSelectedSpectrum]

/-- Therefore the selected two-block return restricts to the core
two-block return on the zero-external face. -/
theorem restartFourSelectedSquaredWeightReturn_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    restartFourSelectedSquaredWeightReturn d q
        (restartFourEmbedCoreWeight w) =
      restartFourEmbedCoreWeight
        (generalSquaredWeightMap 4 (restartFourCoreRoot d q)
          (generalSquaredWeightMap 4 (restartFourCoreRoot d q) w)) := by
  unfold restartFourSelectedSquaredWeightReturn
  rw [restartFour_generalSquaredWeightMap_embedCoreWeight,
    restartFour_generalSquaredWeightMap_embedCoreWeight]

/-- With both external masses zero, the intrinsic chart is exactly the
generic embedding of its normalized coefficient-chart core. -/
theorem restartFourIntrinsicChartToWeight_zeroExternal
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    {z : Fin 7 → ℝ} (hz5 : z 5 = 0) (hz6 : z 6 = 0) :
    restartFourIntrinsicChartToWeight hq hfactor hcore hdetQ q z =
      restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q
          (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ
            (restartFourIntrinsicPhaseState z))) := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicChartToWeight,
      restartFourIntrinsicCoreChartToWeight,
      restartFourEmbedCoreWeight, hz5, hz6]

/-- Conditional exact identity of the intrinsic chart return on the
entire zero-normal, zero-external fixed sheet. -/
theorem restartFourIntrinsicExactChartReturn_fixedSheet_general
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    {z : Fin 7 → ℝ}
    (hz5 : z 5 = 0) (hz6 : z 6 = 0)
    (hy : restartFourIntrinsicPhaseState z ∈
      (restartFourPhaseCoordinateHomeomorph
        hq hfactor hcore hdetQ).target)
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q
      (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ
        (restartFourIntrinsicPhaseState z)))
    (hzero : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ
          (restartFourIntrinsicPhaseState z)))).eval 0 ≠ 0)
    (hzeroNext : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseSuccessorState d q
          (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ
            (restartFourIntrinsicPhaseState z))))).eval 0 ≠ 0) :
    restartFourExactChartReturn d q
        (restartFourIntrinsicChartToWeight hq hfactor hcore hdetQ q)
        (restartFourIntrinsicWeightToChart d q q) z = z := by
  let c := restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ
    (restartFourIntrinsicPhaseState z)
  have hchart : restartFourIntrinsicChartToWeight
      hq hfactor hcore hdetQ q z =
        restartFourEmbedCoreWeight
          (restartFourPhaseCoefficientChartToWeight d q c) := by
    simpa only [c] using restartFourIntrinsicChartToWeight_zeroExternal
      hq hfactor hcore hdetQ hz5 hz6
  have hreturn : restartFourSelectedSquaredWeightReturn d q
      (restartFourIntrinsicChartToWeight hq hfactor hcore hdetQ q z) =
        restartFourIntrinsicChartToWeight hq hfactor hcore hdetQ q z := by
    rw [hchart, restartFourSelectedSquaredWeightReturn_embedCoreWeight,
      hregular.squaredWeightReturn hzero hzeroNext]
  unfold restartFourExactChartReturn
  rw [hreturn]
  exact restartFourIntrinsicWeightToChart_chartToWeight
    hq hfactor hcore hdetQ hcore hy
      (by simp [hz5, hz6])
      hregular.first.incoming_eval_ne
      hregular.first.incoming_raw_sum_ne
      hregular.first.incoming_weight_det_ne

end

end ProofProject
