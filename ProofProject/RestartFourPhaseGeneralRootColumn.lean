module

public import ProofProject.RestartFourPhaseGeneralPureNormalReturnJet

@[expose] public section


/-!
# The recovery-root column at an arbitrary fixed-sheet phase

The distinguished `P,Q` proof that a recovery-root displacement changes
only the displayed recovery-root coordinate is needed on the full nearby
zero-normal sheet.  This file proves the base-independent version directly
from the factor identity and canonical orthogonality.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 8000000

/-- On an arbitrary regular zero-normal phase, the two monic phase
polynomials have the fixed-sheet factor product `Delta * H + C`. -/
theorem restartFourGeneral_fixedSheet_factorPolynomial
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q c) :
    let A := generalMonicPolynomial 4 c.2
    let B := restartFourPhaseCoefficientPartner d q c
    let H := restartFourPhaseFactorH d q c.1 A B
    let C₀ := restartFourGeneralFactorC d q c
    A * B = restartFourDelta d q * H + C C₀ := by
  dsimp only
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let H := restartFourPhaseFactorH d q c.1 A B
  let C₀ := restartFourGeneralFactorC d q c
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := q) (a := c.1) (A := A)
      (by simpa only [A] using hregular.first.incoming_eval_ne)
      (by simpa only [A, B, restartFourPhaseCoefficientPartner] using
        hregular.first.partner_raw_det_ne)
  have hid := restartFourPhaseFactor_coordinate_identity
    (d := d) (q := q) (a := c.1) (A := A) (B := B)
      hregular.first.core_injective hmom
      (by simpa only [C₀, B, A, restartFourGeneralFactorC,
        restartFourPhaseCoefficientPartner] using hregular.first.factorC_ne)
  have hnext : restartFourPhaseNextRecoveryRoot d q c.1 A B = c.1 := by
    simpa only [restartFourPhaseSuccessorState, A, B,
      restartFourPhaseCoefficientPartner] using
        (restartFourPhaseSuccessorState_fst_eq_of_factorU_zero
          hregular.first.core_injective hregular.first.incoming_eval_ne
            hregular.first.partner_raw_det_ne hregular.first.factorC_ne
              hregular.normal_zero)
  have hU : restartFourPhaseFactorU d q c.1 A B = 0 := by
    simpa only [A, B, restartFourPhaseCoefficientPartner] using
      hregular.normal_zero
  have hCeq : restartFourPhaseFactorC d q c.1 A B = C₀ := by
    rfl
  have hfactored : (X - C c.1) * (A * B) =
      (X - C c.1) * (restartFourDelta d q * H + C C₀) := by
    calc
      (X - C c.1) * (A * B) =
          restartFourPhaseFactorProduct c.1 A B := by
            rw [restartFourPhaseFactorProduct]
            ring
      _ = restartFourDelta d q *
              ((X - C c.1) * H + C 0) +
            C C₀ * (X - C c.1) := by
              rw [hid, hU, hnext, hCeq]
      _ = (X - C c.1) * (restartFourDelta d q * H + C C₀) := by
            simp
            ring
  exact mul_left_cancel₀ (monic_X_sub_C c.1).ne_zero hfactored

/-- Once `A*B = Delta*H+C`, changing only the recovery root has the same
quotient `H`, scalar `C`, and zero normal coordinate. -/
theorem restartFourGeneral_fixedProduct_quotient_remainder
    {d : RestartFourAlgebraicData} {q a' C₀ : ℝ}
    {A B H : ℝ[X]}
    (hAB : A * B = restartFourDelta d q * H + C C₀) :
    restartFourPhaseFactorQuotient d q a' A B = (X - C a') * H ∧
      restartFourPhaseFactorRemainder d q a' A B =
        C C₀ * (X - C a') := by
  let D := restartFourDelta d q
  let S : ℝ[X] := X - C a'
  let quotient := S * H
  let remainder := C C₀ * S
  have hdecomp : remainder + D * quotient =
      restartFourPhaseFactorProduct a' A B := by
    dsimp only [remainder, quotient, D, S]
    rw [restartFourPhaseFactorProduct,
      show (X - C a') * A * B = (X - C a') * (A * B) by ring,
      hAB]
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
        (Nat.add_le_add (natDegree_C C₀).le
          (natDegree_X_sub_C_le a'))).trans (by omega)
    by_cases hz : remainder = 0
    · rw [hz, degree_zero, hDdegree]
      exact WithBot.bot_lt_coe 6
    · rw [degree_eq_natDegree hz, hDdegree]
      exact_mod_cast hr.trans_lt (by omega : 1 < 6)
  have hu := Polynomial.div_modByMonic_unique quotient remainder
    (restartFourDelta_isMonicOfDegree d q).monic ⟨hdecomp, hdegree⟩
  simpa [restartFourPhaseFactorQuotient,
    restartFourPhaseFactorRemainder, quotient, remainder, D, S] using hu

/-- The factor coordinates of the same fixed product are independent of
the chosen recovery root. -/
theorem restartFourGeneral_fixedProduct_coordinates
    {d : RestartFourAlgebraicData} {q a' C₀ : ℝ}
    {A B H : ℝ[X]}
    (hAB : A * B = restartFourDelta d q * H + C C₀)
    (hC₀ : C₀ ≠ 0) :
    restartFourPhaseFactorU d q a' A B = 0 ∧
      restartFourPhaseFactorC d q a' A B = C₀ ∧
      restartFourPhaseFactorH d q a' A B = H ∧
      restartFourPhaseNextRecoveryRoot d q a' A B = a' := by
  have hqr := restartFourGeneral_fixedProduct_quotient_remainder
    (d := d) (q := q) (a' := a') hAB
  have hU : restartFourPhaseFactorU d q a' A B = 0 := by
    rw [restartFourPhaseFactorU, hqr.1]
    simp
  have hC : restartFourPhaseFactorC d q a' A B = C₀ := by
    rw [restartFourPhaseFactorC, hqr.2]
    simp
  have hH : restartFourPhaseFactorH d q a' A B = H := by
    rw [restartFourPhaseFactorH, hqr.1]
    exact Polynomial.mul_divByMonic_cancel_left _ (monic_X_sub_C a')
  have hnext : restartFourPhaseNextRecoveryRoot d q a' A B = a' := by
    rw [restartFourPhaseNextRecoveryRoot, hqr.2, hC, coeff_C_mul]
    simp [hC₀]
  exact ⟨hU, hC, hH, hnext⟩

/-- At a zero-normal phase, the canonical partner polynomial is unchanged
when only the recovery root is changed (where the shifted Gram matrix is
regular). -/
theorem restartFourPhaseCoefficientPartner_root_change_eq_of_fixedSheet
    {d : RestartFourAlgebraicData} {q a' : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q c)
    (hdet : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhasePartnerRawWeight d q a'
        (generalMonicPolynomial 4 c.2))).det ≠ 0) :
    restartFourPhasePartnerPolynomial d q a'
        (generalMonicPolynomial 4 c.2) =
      restartFourPhaseCoefficientPartner d q c := by
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let H := restartFourPhaseFactorH d q c.1 A B
  let C₀ := restartFourGeneralFactorC d q c
  have hAB : A * B = restartFourDelta d q * H + C C₀ := by
    simpa only [A, B, H, C₀] using
      restartFourGeneral_fixedSheet_factorPolynomial hregular
  have hprod (i : Fin 6) :
      A.eval (restartFourCoreRoot d q i) *
          B.eval (restartFourCoreRoot d q i) = C₀ := by
    have heval := congrArg
      (fun P : ℝ[X] ↦ P.eval (restartFourCoreRoot d q i)) hAB
    simpa only [eval_mul, eval_add, eval_C,
      restartFourDelta_eval_coreRoot, zero_mul, zero_add] using heval
  have hcanonical : B = canonicalMonicPolynomial 4
      (restartFourCoreRoot d q)
      (restartFourPhasePartnerRawWeight d q a' A) := by
    apply eq_canonicalMonicPolynomial_of_monic_orthogonal
      (by norm_num) (by simpa only [A] using hdet)
      (by simpa only [B, restartFourPhaseCoefficientPartner] using
        restartFourPhasePartnerPolynomial_isMonicOfDegree d q c.1 A)
    intro j
    let R : ℝ[X] := (X - C a') * X ^ (j : ℕ)
    have hR : IsMonicOfDegree R (1 + (j : ℕ)) :=
      (isMonicOfDegree_X_sub_one a').mul
        (isMonicOfDegree_X_pow ℝ (j : ℕ))
    have hRdegree : R.natDegree < 5 := by
      rw [hR.natDegree_eq]
      omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hregular.first.core_injective hRdegree
    have hlag' :
        (∑ i : Fin 6,
          (restartFourCoreRoot d q i - a') *
              restartFourCoreRoot d q i ^ (j : ℕ) /
            (restartFourDelta d q).derivative.eval
              (restartFourCoreRoot d q i)) = 0 := by
      simpa [R, restartFourDelta, Lagrange.nodal, eval_mul,
        eval_sub, eval_X, eval_C, eval_pow] using hlag
    calc
      (∑ i : Fin 6,
          restartFourPhasePartnerRawWeight d q a' A i *
            B.eval (restartFourCoreRoot d q i) *
              restartFourCoreRoot d q i ^ (j : ℕ)) =
          C₀ * ∑ i : Fin 6,
            (restartFourCoreRoot d q i - a') *
                restartFourCoreRoot d q i ^ (j : ℕ) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        let xi := restartFourCoreRoot d q i
        let av := A.eval xi
        let bv := B.eval xi
        let dv := (restartFourDelta d q).derivative.eval xi
        have hav : av ≠ 0 := by
          simpa only [av, A, xi] using hregular.first.incoming_eval_ne i
        have hdv : dv ≠ 0 := by
          simpa only [dv, xi] using
            restartFourDelta_derivative_coreRoot_ne_zero
              hregular.first.core_injective i
        have hab : av * bv = C₀ := by
          simpa only [av, bv, xi] using hprod i
        change (((xi - a') / (av * dv)) * av ^ 2) * bv *
            xi ^ (j : ℕ) =
          C₀ * ((xi - a') * xi ^ (j : ℕ) / dv)
        rw [← hab]
        field_simp [hav, hdv]
      _ = 0 := by rw [hlag', mul_zero]
  unfold restartFourPhasePartnerPolynomial
  exact hcanonical.symm

/-- At every regular shifted root with the same incoming monic polynomial,
the phase chart retains all four non-root fixed-sheet coordinates. -/
theorem restartFourPhaseCoordinateMap_root_change_eq_of_fixedSheet
    {d : RestartFourAlgebraicData} {q a' : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q c)
    (hshift : RestartFourPhaseStepRegular d q (a', c.2)) :
    restartFourPhaseCoordinateMap d q (a', c.2) =
      (a', (restartFourPhaseCoordinateMap d q c).2) := by
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let H := restartFourPhaseFactorH d q c.1 A B
  let C₀ := restartFourGeneralFactorC d q c
  have hC₀ : C₀ ≠ 0 := by
    simpa only [C₀, A, B, restartFourGeneralFactorC,
      restartFourPhaseCoefficientPartner] using hregular.first.factorC_ne
  have hAB : A * B = restartFourDelta d q * H + C C₀ := by
    simpa only [A, B, H, C₀] using
      restartFourGeneral_fixedSheet_factorPolynomial hregular
  have hpartner : restartFourPhaseCoefficientPartner d q (a', c.2) = B := by
    simpa only [restartFourPhaseCoefficientPartner, A, B] using
      restartFourPhaseCoefficientPartner_root_change_eq_of_fixedSheet
        hregular (by simpa only [A] using hshift.partner_raw_det_ne)
  have hmomBase := restartFourPhasePartner_factor_moments
    (d := d) (q := q) (a := c.1) (A := A)
      (by simpa only [A] using hregular.first.incoming_eval_ne)
      (by simpa only [A, B, restartFourPhaseCoefficientPartner] using
        hregular.first.partner_raw_det_ne)
  have hremBase := restartFourPhaseFactorRemainder_natDegree_le_one
    hregular.first.core_injective hmomBase
  have hexpBase := restartFourPhaseExplicitCoordinates_eq_factorCoordinates
    (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
    (restartFourPhasePartnerPolynomial_isMonicOfDegree d q c.1 A)
    hremBase
  have hexpBase' : restartFourPhaseExplicitCoordinates d q c.1 A B =
      ![restartFourPhaseFactorU d q c.1 A B,
        restartFourPhaseFactorC d q c.1 A B,
        (restartFourPhaseFactorH d q c.1 A B).coeff 0,
        (restartFourPhaseFactorH d q c.1 A B).coeff 1] := by
    simpa only [A, B, restartFourPhaseCoefficientPartner] using hexpBase
  have hcoordsBase := restartFourGeneral_fixedProduct_coordinates
    (a' := c.1) hAB hC₀
  have hbase : (restartFourPhaseCoordinateMap d q c).2 =
      ![0, C₀, H.coeff 0, H.coeff 1] := by
    change restartFourPhaseExplicitCoordinates d q c.1 A B = _
    rw [hexpBase']
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;>
      simp [hcoordsBase.1, hcoordsBase.2.1, hcoordsBase.2.2.1]
  have hmomShift := restartFourPhasePartner_factor_moments
    (d := d) (q := q) (a := a') (A := A)
      (by simpa only [A] using hshift.incoming_eval_ne)
      (by simpa only [A] using hshift.partner_raw_det_ne)
  have hremShift := restartFourPhaseFactorRemainder_natDegree_le_one
    hshift.core_injective hmomShift
  have hexpShift := restartFourPhaseExplicitCoordinates_eq_factorCoordinates
    (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
    (restartFourPhasePartnerPolynomial_isMonicOfDegree d q a' A)
    hremShift
  have hpartnerPoly :
      restartFourPhasePartnerPolynomial d q a' A = B := by
    simpa only [restartFourPhaseCoefficientPartner, A] using hpartner
  have hexpShift' : restartFourPhaseExplicitCoordinates d q a' A B =
      ![restartFourPhaseFactorU d q a' A B,
        restartFourPhaseFactorC d q a' A B,
        (restartFourPhaseFactorH d q a' A B).coeff 0,
        (restartFourPhaseFactorH d q a' A B).coeff 1] := by
    simpa only [A, hpartnerPoly] using hexpShift
  have hcoordsShift := restartFourGeneral_fixedProduct_coordinates
    (a' := a') hAB hC₀
  apply Prod.ext
  · rfl
  · change restartFourPhaseExplicitCoordinates d q a'
        A (restartFourPhaseCoefficientPartner d q (a', c.2)) =
      (restartFourPhaseCoordinateMap d q c).2
    rw [hbase, hpartner, hexpShift']
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;>
      simp [hcoordsShift.1, hcoordsShift.2.1, hcoordsShift.2.2.1]

set_option maxHeartbeats 6000000 in
/-- The phase-coordinate derivative sends the recovery-root coefficient
column to itself at every arbitrary nearby regular zero-normal phase. -/
theorem restartFourPhaseCoordinateMap_fderiv_rootOnly_general
    {d : RestartFourAlgebraicData} {q k : ℝ}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {c : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q c)
    (hopen : ∀ᶠ qc in nhds (q, c),
      RestartFourPhaseOpenTripleData d qc) :
    (fderiv ℝ (restartFourPhaseCoordinateMap d q) c)
        (k, (0 : Fin 4 → ℝ)) =
      (k, (0 : Fin 4 → ℝ)) := by
  let phi := restartFourPhaseCoordinateMap d q
  let rootLine : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    (c.1 + k * s, c.2)
  let target : RestartFourPhaseCoefficientState :=
    (k, (0 : Fin 4 → ℝ))
  let explicit : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    (c.1 + k * s, (phi c).2)
  have hrootScalar : HasDerivAt (fun s : ℝ ↦ c.1 + k * s) k 0 := by
    simpa only [add_comm] using
      (hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const c.1
  have hcoeffConst : HasDerivAt (fun _ : ℝ ↦ c.2)
      (0 : Fin 4 → ℝ) 0 := hasDerivAt_const 0 _
  have hrootLine : HasDerivAt rootLine target 0 := by
    simpa only [rootLine, target] using hrootScalar.prodMk hcoeffConst
  have hrootLineZero : rootLine 0 = c := by simp [rootLine]
  have hphiAnalytic : AnalyticAt ℝ phi c := by
    simpa only [phi] using
      restartFourPhaseCoordinateMap_analyticAt_of_stepRegular
        hroot hregular.first.core_injective hregular.first
  have hphiRoot : HasDerivAt (phi ∘ rootLine)
      ((fderiv ℝ phi c) target) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hrootLine hrootLineZero.symm
  have hjoint : Tendsto (fun s ↦ (q, rootLine s)) (nhds 0)
      (nhds (q, c)) := by
    have hconst : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have ht := (hconst.prodMk hrootLine.continuousAt).tendsto
    simpa only [hrootLineZero] using ht
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, rootLine s) :=
    hjoint.eventually hopen
  have ephi : (phi ∘ rootLine) =ᶠ[nhds 0] explicit := by
    filter_upwards [eregular] with s hs
    simpa only [Function.comp_apply, phi, explicit, rootLine] using
      restartFourPhaseCoordinateMap_root_change_eq_of_fixedSheet
        hregular (hs.twoStepRegular hd).first
  have hexplicit : HasDerivAt explicit target 0 := by
    have hfixed : HasDerivAt (fun _ : ℝ ↦ (phi c).2)
        (0 : Fin 4 → ℝ) 0 := hasDerivAt_const 0 _
    simpa only [explicit, target] using hrootScalar.prodMk hfixed
  have hphiExplicit : HasDerivAt (phi ∘ rootLine) target 0 :=
    hexplicit.congr_of_eventuallyEq ephi
  have hu := hphiRoot.unique hphiExplicit
  simpa only [phi, target] using hu

/-- Packaged exact coefficient-state involution on the arbitrary regular
zero-normal sheet. -/
theorem RestartFourPhaseZeroNormalTwoStepRegular.successorStateReturn
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (h : RestartFourPhaseZeroNormalTwoStepRegular d q c) :
    restartFourPhaseSuccessorState d q
        (restartFourPhaseSuccessorState d q c) = c := by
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
  exact restartFourPhaseSuccessorState_involutive_of_root_and_partner
    hroot hpartner

set_option maxHeartbeats 8000000 in
/-- Pure normal return in phase coordinates at an arbitrary nearby
zero-normal coefficient state.  All four non-root phase coordinates return;
the recovery root carries the explicit harmless shear. -/
theorem hasDerivAt_restartFourGeneralPureNormal_twoSuccessorPhase
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q u : ℝ} {c₀ v : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hroot_ne : ∀ i : Fin 6,
      restartFourCoreRoot d q i ≠ c₀.1)
    (hopen : ∀ᶠ qc in nhds (q, c₀),
      RestartFourPhaseOpenTripleData d qc)
    (hzero : (restartFourPhaseCoordinateMap d q c₀).2 0 = 0)
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d q) c₀) v =
        (0, ![u, 0, 0, 0])) :
    let C₀ := restartFourGeneralFactorC d q c₀
    let k := 2 * (restartFourDelta d q).eval c₀.1 * u / C₀
    HasDerivAt
      ((restartFourPhaseCoordinateMap d q) ∘ fun s : ℝ ↦
        restartFourPhaseSuccessorState d q
          (restartFourPhaseSuccessorState d q (c₀ + s • v)))
      (k, ![u, 0, 0, 0]) 0 := by
  dsimp only
  let phi := restartFourPhaseCoordinateMap d q
  let C₀ := restartFourGeneralFactorC d q c₀
  let k := 2 * (restartFourDelta d q).eval c₀.1 * u / C₀
  let returnCoeff : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    restartFourPhaseSuccessorState d q
      (restartFourPhaseSuccessorState d q (c₀ + s • v))
  have htriple := hopen.self_of_nhds
  have hfixed : RestartFourPhaseFixedSheetRegularData d (q, c₀) := by
    exact restartFourPhaseFixedSheetRegularData_of_openNonzero
      hd htriple.parameter_mem htriple.first htriple.second
        htriple.returned hzero
  have hcoeff : HasDerivAt returnCoeff (k, v.2) 0 := by
    simpa only [returnCoeff, k, C₀] using
      hasDerivAt_restartFourGeneralPureNormal_twoSuccessorState
        hd hroot hroot_ne hopen hzero hv
  have hreturnZero : returnCoeff 0 = c₀ := by
    simpa only [returnCoeff, zero_smul, add_zero] using
      hfixed.regular.successorStateReturn
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi] using
      restartFourPhaseCoordinateMap_analyticAt_of_stepRegular
        hroot hfixed.regular.first.core_injective hfixed.regular.first
  have hcomposed : HasDerivAt (phi ∘ returnCoeff)
      ((fderiv ℝ phi c₀) (k, v.2)) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcoeff hreturnZero.symm
  let rootDirection : RestartFourPhaseCoefficientState :=
    (k, (0 : Fin 4 → ℝ))
  have hrootColumn :
      (fderiv ℝ phi c₀) rootDirection = rootDirection := by
    simpa only [phi, rootDirection] using
      restartFourPhaseCoordinateMap_fderiv_rootOnly_general
        hd hroot hfixed.regular hopen
  have hva : v.1 = 0 :=
    (restartFourPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      hroot hfixed.regular.first.core_injective hfixed.regular.first
        (by simpa only [phi] using hv)).1
  have hdecomp : (k, v.2) = v + rootDirection := by
    apply Prod.ext
    · simp [rootDirection, hva]
    · simp [rootDirection]
  have hout : (fderiv ℝ phi c₀) (k, v.2) =
      (k, ![u, 0, 0, 0]) := by
    rw [hdecomp, map_add, hrootColumn]
    rw [show (fderiv ℝ phi c₀) v = (0, ![u, 0, 0, 0]) by
      simpa only [phi] using hv]
    apply Prod.ext
    · simp [rootDirection]
    · funext j
      fin_cases j <;> simp [rootDirection]
  exact hcomposed.congr_deriv hout

end

end ProofProject
