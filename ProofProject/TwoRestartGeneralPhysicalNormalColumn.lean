module

public import ProofProject.TwoRestartGeneralPureNormalDecodedReturn
public import ProofProject.TwoRestartDecodedTwoBlockFixedPoint
public import ProofProject.TwoRestartConcretePhysicalReturnAnalyticity
public import ProofProject.TwoRestartCurrentFixedSheet

@[expose] public section


/-!
# The arbitrary-restart physical pure-normal column

This module transports the coefficient-chart calculation to the full-spectrum current return. The first lemma makes explicit that the
full squared-weight map restricts on the zero-external face to the monic
core map used by the factor calculation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

local notation "CoreWeight" => (fun r : ℕ ↦ (Fin (r + 2) → ℝ))

/-- On the zero-external face the full two-block map is exactly the
two-block monic core map, with zero external coordinates retained. -/
theorem twoRestartExactSquaredWeightReturn_coreFace
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : CoreWeight r) :
    spectralExactSquaredWeightReturn source q
        (source.coreFaceWeight w ∘ twoRestartWeightIndexEquiv r) =
      source.coreFaceWeight
          (generalSquaredWeightMap r (source.germ.coreRoot q)
            (generalSquaredWeightMap r (source.germ.coreRoot q) w)) ∘
        twoRestartWeightIndexEquiv r := by
  let e := twoRestartWeightIndexEquiv r
  unfold spectralExactSquaredWeightReturn
  rw [show source.spectrumAt q = source.uncastSpectrumAt q ∘ e by rfl,
    generalSquaredWeightMap_comp_equiv e,
    generalSquaredWeightMap_comp_equiv e]
  change generalSquaredWeightMap r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (generalSquaredWeightMap r
        (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
        (appendZeroWeight 2 w)) =
    appendZeroWeight 2
      (generalSquaredWeightMap r (source.germ.coreRoot q)
        (generalSquaredWeightMap r (source.germ.coreRoot q) w))
  rw [generalSquaredWeightMap_appendZeroWeight,
    generalSquaredWeightMap_appendZeroWeight]

/-- On the two-step regular coefficient locus, the preceding core-face
identity is the monic two-block return used by the nonlinear factor chart. -/
theorem twoRestartExactSquaredWeightReturn_coreFace_monic
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (h : TwoRestartPhaseTwoStepRegularData source q c) :
    spectralExactSquaredWeightReturn source q
        (source.coreFaceWeight
          (twoRestartPhaseCoefficientChartToWeight source q c) ∘
            twoRestartWeightIndexEquiv r) =
      source.coreFaceWeight
          (twoRestartPhaseMonicTwoBlockReturn source q c) ∘
        twoRestartWeightIndexEquiv r := by
  let lam := source.germ.coreRoot q
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  let c' := twoRestartPhaseSuccessorState source q c
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  have hA : A = canonicalMonicPolynomial r lam w := by
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical
      h.parameter_mem
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A, lam] using h.incoming_eval_ne)
      (by simpa only [w, lam,
        twoRestartPhaseCoefficientChartToWeight] using
          h.incoming_weight_det_ne)
  have hfirstMonic : generalMonicSquaredWeightMap r lam w =
      twoRestartPhaseCoefficientChartToWeight source q c' := by
    simpa only [lam, w, c'] using
      twoRestartPhase_monicSquaredWeightMap_eq_successorWeight
        h.parameter_mem h.incoming_eval_ne h.incoming_raw_sum_ne
          h.incoming_weight_det_ne h.partner_raw_det_ne h.factorC_ne
          h.partner_eval_ne h.successor_raw_sum_ne
  have hzeroFirst : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0 := by
    rw [← hA]
    simpa only [A] using h.incoming_zero_ne
  have hgeneralFirst : generalSquaredWeightMap r lam w =
      generalMonicSquaredWeightMap r lam w :=
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      r lam w hzeroFirst
  have hB : B = canonicalMonicPolynomial r lam
      (twoRestartPhaseCoefficientChartToWeight source q c') := by
    have hc'poly : generalMonicPolynomial r c'.2 = B := by
      simpa only [c', A, B] using
        twoRestartPhaseSuccessorState_polynomial source q c
    rw [← hc'poly]
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical
      h.parameter_mem
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c'.2)
      (by rw [hc'poly]; simpa only [A, B] using h.partner_eval_ne)
      (by simpa only [c', lam,
        twoRestartPhaseCoefficientChartToWeight] using
          h.successor_weight_det_ne)
  have hzeroSecond :
      (canonicalMonicPolynomial r lam
        (generalSquaredWeightMap r lam w)).eval 0 ≠ 0 := by
    rw [hgeneralFirst, hfirstMonic, ← hB]
    simpa only [B, A] using h.partner_zero_ne
  rw [twoRestartExactSquaredWeightReturn_coreFace]
  rw [hgeneralFirst,
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      r lam (generalMonicSquaredWeightMap r lam w) (by
        simpa only [hgeneralFirst] using hzeroSecond)]
  rfl

/-- Encoding a raw factor point which lies in the local inverse chart and
has zero external coordinates gives precisely its coefficient-chart core
weight on the zero-external face. -/
theorem twoRestartCurrentIntrinsicChartToWeight_rawPhase_zeroExternal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hc : (q, c) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentIntrinsicChartToWeight source hcoprime q
        (twoRestartCurrentRawPhaseToScalar source q
          (twoRestartPhaseCoordinateMap source q c) 0) =
      source.coreFaceWeight
          (twoRestartPhaseCoefficientChartToWeight source q c) ∘
        twoRestartWeightIndexEquiv r := by
  have hinverse :
      twoRestartCurrentPhaseCoordinateInverse source hcoprime q
          (twoRestartPhaseCoordinateMap source q c) = c := by
    exact twoRestartCurrentPhaseCoordinateInverse_apply_map
      source hcoprime hc
  unfold twoRestartCurrentIntrinsicChartToWeight
    twoRestartCurrentIntrinsicChartToUncastWeight
    twoRestartCurrentIntrinsicCoreChartToWeight
  rw [twoRestartCurrentScalarToRawPhase_rawPhaseToScalar, hinverse]
  apply congrArg (fun w ↦ w ∘ twoRestartWeightIndexEquiv r)
  funext i
  refine Fin.addCases (fun j : Fin (r + 2) ↦ ?_) (fun g : Fin 2 ↦ ?_) i
  ·
    simp [twoRestartPhysicalRemainingMass,
      twoRestartCurrentRawPhaseToScalar_external,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight]
  · simp [twoRestartPhysicalRemainingMass,
      twoRestartCurrentRawPhaseToScalar_external,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight]

/-- Decoding a specified zero-external face is definitionally the nonlinear
coefficient decoder followed by the raw-factor-to-scalar translation. -/
theorem twoRestartCurrentIntrinsicWeightToChart_coreFace
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : CoreWeight r) :
    twoRestartCurrentIntrinsicWeightToChart source q
        (source.coreFaceWeight w ∘ twoRestartWeightIndexEquiv r) =
      twoRestartCurrentRawPhaseToScalar source q
        (twoRestartPhaseCoordinateMap source q
          (twoRestartPhaseWeightToCoefficientChart source q w)) 0 := by
  unfold twoRestartCurrentIntrinsicWeightToChart
    twoRestartCurrentIntrinsicUncastWeightToChart
    twoRestartCurrentIntrinsicCoreWeightToChart
  rw [show
      (source.coreFaceWeight w ∘ twoRestartWeightIndexEquiv r) ∘
          (twoRestartWeightIndexEquiv r).symm =
        source.coreFaceWeight w by
    funext i
    simp]
  have hnormal : twoRestartCurrentNormalizeUncastCoreWeight
      (source.coreFaceWeight w) = w := by
    funext i
    simp [twoRestartCurrentNormalizeUncastCoreWeight,
      twoRestartUncastCoreWeight,
      twoRestartUncastExternalWeight,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight]
  have hexternal : twoRestartUncastExternalWeight
      (source.coreFaceWeight w) = 0 := by
    funext g
    simp [twoRestartUncastExternalWeight,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight]
  rw [hnormal, hexternal]

/-- Exact physical-return formula in raw factor coordinates on the local
zero-external coefficient chart. -/
theorem twoRestartCurrentIntrinsicPhysicalReturn_rawPhase_zeroExternal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hc : (q, c) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source)
    (hregular : TwoRestartPhaseTwoStepRegularData source q c) :
    twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q
        (twoRestartCurrentRawPhaseToScalar source q
          (twoRestartPhaseCoordinateMap source q c) 0) =
      twoRestartCurrentRawPhaseToScalar source q
        (twoRestartPhaseCoordinateMap source q
          (twoRestartPhaseWeightToCoefficientChart source q
            (twoRestartPhaseMonicTwoBlockReturn source q c))) 0 := by
  unfold twoRestartCurrentIntrinsicPhysicalReturn
  rw [twoRestartCurrentIntrinsicChartToWeight_rawPhase_zeroExternal
      source hcoprime hc,
    twoRestartExactSquaredWeightReturn_coreFace_monic hregular,
    twoRestartCurrentIntrinsicWeightToChart_coreFace]

/-- At an arbitrary regular zero-normal phase the two monic phase factors
have a recovery-root-independent product. -/
theorem twoRestartGeneral_fixedSheet_factorPolynomial
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hregular : TwoRestartPhaseTwoStepRegularData source q c)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c.1
      (generalMonicPolynomial r c.2)
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)) = 0) :
    let A := generalMonicPolynomial r c.2
    let B := twoRestartPhasePartnerPolynomial source q c.1 A
    let H := twoRestartPhaseFactorH
      (scalarHopfDelta source.germ.coreRoot q) c.1 A B
    let C₀ := twoRestartGeneralFactorC source q c
    A * B = scalarHopfDelta source.germ.coreRoot q * H + C C₀ := by
  dsimp only
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let H := twoRestartPhaseFactorH Delta c.1 A B
  let C₀ := twoRestartGeneralFactorC source q c
  have hid := twoRestartPhasePartner_coordinate_identity
    (source := source) (q := q) (a := c.1) (A := A)
      hregular.parameter_mem
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A] using hregular.incoming_eval_ne)
      (by simpa only [A] using hregular.partner_raw_det_ne)
      (by simpa only [A, B, C₀, Delta,
        twoRestartGeneralFactorC] using hregular.factorC_ne)
  have hnext : twoRestartPhaseNextRecoveryRoot
      source q c.1 A B = c.1 := by
    simpa only [twoRestartPhaseSuccessorState, A, B] using
      twoRestartPhaseSuccessorState_fst_eq_of_factorU_zero
        hregular.parameter_mem hregular.incoming_eval_ne
          hregular.partner_raw_det_ne hregular.factorC_ne hU
  have hfactored : (X - C c.1) * (A * B) =
      (X - C c.1) * (Delta * H + C C₀) := by
    calc
      (X - C c.1) * (A * B) =
          twoRestartPhaseFactorProduct c.1 A B := by
            rw [twoRestartPhaseFactorProduct]
            ring
      _ = Delta * ((X - C c.1) * H + C 0) +
            C C₀ * (X - C c.1) := by
              simpa only [Delta, A, B, H, C₀,
                twoRestartGeneralFactorC, hU, hnext] using hid
      _ = (X - C c.1) * (Delta * H + C C₀) := by
            simp
            ring
  exact mul_left_cancel₀ (monic_X_sub_C c.1).ne_zero hfactored

/-- A fixed product `A*B = Delta*H+C` has zero `U`, the same `C,H`, and
the displayed recovery root at every choice of that root. -/
theorem twoRestartGeneral_fixedProduct_coordinates
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a' C₀ : ℝ} {A B H : ℝ[X]}
    (hq : q ∈ source.parameterDomain)
    (hAB : A * B =
      scalarHopfDelta source.germ.coreRoot q * H + C C₀)
    (hC₀ : C₀ ≠ 0) :
    twoRestartPhaseFactorU
          (scalarHopfDelta source.germ.coreRoot q) a' A B = 0 ∧
      twoRestartPhaseFactorC
          (scalarHopfDelta source.germ.coreRoot q) a' A B = C₀ ∧
      twoRestartPhaseFactorH
          (scalarHopfDelta source.germ.coreRoot q) a' A B = H ∧
      twoRestartPhaseNextRecoveryRoot source q a' A B = a' := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let S : ℝ[X] := X - C a'
  let quotient := S * H
  let remainder := C C₀ * S
  have hDelta : IsMonicOfDegree Delta (r + 2) := by
    dsimp only [Delta]
    rw [← twoRestartScalarFactorAt_delta source hq]
    exact (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
      source.restart_ge_two
  have hdecomp : remainder + Delta * quotient =
      twoRestartPhaseFactorProduct a' A B := by
    dsimp only [remainder, quotient, Delta, S]
    rw [twoRestartPhaseFactorProduct,
      show (X - C a') * A * B = (X - C a') * (A * B) by ring,
      hAB]
    ring
  have hdegree : remainder.degree < Delta.degree := by
    have hr : remainder.natDegree ≤ 1 := by
      dsimp only [remainder, S]
      exact (natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C C₀).le
          (natDegree_X_sub_C_le a'))).trans (by omega)
    rw [degree_eq_natDegree hDelta.monic.ne_zero, hDelta.natDegree_eq]
    by_cases hz : remainder = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hz]
      exact_mod_cast hr.trans_lt (by omega : 1 < r + 2)
  have hqr := Polynomial.div_modByMonic_unique quotient remainder
    hDelta.monic ⟨hdecomp, hdegree⟩
  have hquotient : twoRestartPhaseFactorQuotient Delta a' A B =
      quotient := by
    simpa only [twoRestartPhaseFactorQuotient] using hqr.1
  have hremainder : twoRestartPhaseFactorRemainder Delta a' A B =
      remainder := by
    simpa only [twoRestartPhaseFactorRemainder] using hqr.2
  have hU : twoRestartPhaseFactorU Delta a' A B = 0 := by
    rw [twoRestartPhaseFactorU, hquotient]
    simp [quotient, S]
  have hC : twoRestartPhaseFactorC Delta a' A B = C₀ := by
    rw [twoRestartPhaseFactorC, hremainder]
    simp [remainder, S]
  have hH : twoRestartPhaseFactorH Delta a' A B = H := by
    rw [twoRestartPhaseFactorH, hquotient]
    exact Polynomial.mul_divByMonic_cancel_left _ (monic_X_sub_C a')
  have hnext : twoRestartPhaseNextRecoveryRoot
      source q a' A B = a' := by
    rw [twoRestartPhaseNextRecoveryRoot, hU, hC]
    simp [hC₀]
  exact ⟨hU, hC, hH, hnext⟩

set_option maxHeartbeats 8000000 in
/-- On a regular zero-normal sheet, the canonical partner polynomial is
independent of the displayed recovery root.  This is the arbitrary-restart
version of the root-column rigidity argument: the fixed factor product
turns canonical orthogonality for the shifted weight into the top
Lagrange-coefficient identity. -/
theorem twoRestartPhasePartner_root_change_eq_of_fixedSheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a' : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hregular : TwoRestartPhaseTwoStepRegularData source q c)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c.1
      (generalMonicPolynomial r c.2)
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)) = 0)
    (hdet : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePartnerRawWeight source q a'
        (generalMonicPolynomial r c.2))).det ≠ 0) :
    twoRestartPhasePartnerPolynomial source q a'
        (generalMonicPolynomial r c.2) =
      twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2) := by
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let H := twoRestartPhaseFactorH
    (scalarHopfDelta source.germ.coreRoot q) c.1 A B
  let C₀ := twoRestartGeneralFactorC source q c
  have hAB : A * B =
      scalarHopfDelta source.germ.coreRoot q * H + C C₀ := by
    simpa only [A, B, H, C₀] using
      twoRestartGeneral_fixedSheet_factorPolynomial hregular hU
  have hprod (i : Fin (r + 2)) :
      A.eval (source.germ.coreRoot q i) *
          B.eval (source.germ.coreRoot q i) = C₀ := by
    have heval := congrArg
      (fun P : ℝ[X] ↦ P.eval (source.germ.coreRoot q i)) hAB
    have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval
        (source.germ.coreRoot q i) = 0 := by
      unfold scalarHopfDelta
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    simpa only [eval_mul, eval_add, eval_C, hdelta, zero_mul, zero_add]
      using heval
  have hcanonical : B = canonicalMonicPolynomial r
      (source.germ.coreRoot q)
      (twoRestartPhasePartnerRawWeight source q a' A) := by
    apply eq_canonicalMonicPolynomial_of_monic_orthogonal
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (by simpa only [A] using hdet)
      (by simpa only [B] using
        (twoRestartPhasePartnerPolynomial_isMonicOfDegree
          source q c.1 A))
    intro j
    let R : ℝ[X] := (X - C a') * X ^ (j : ℕ)
    have hR : IsMonicOfDegree R (1 + (j : ℕ)) :=
      (isMonicOfDegree_X_sub_one a').mul
        (isMonicOfDegree_X_pow ℝ (j : ℕ))
    have hRdegree : R.natDegree < r + 1 := by
      rw [hR.natDegree_eq]
      omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (source.germ.coreRoot q)
      (source.coreRoot_injective_on q hregular.parameter_mem) hRdegree
    have hlag' :
        (∑ i : Fin (r + 2),
          (source.germ.coreRoot q i - a') *
              source.germ.coreRoot q i ^ (j : ℕ) /
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i)) = 0 := by
      simpa [R, scalarHopfDelta, Lagrange.nodal, eval_mul,
        eval_sub, eval_X, eval_C, eval_pow] using hlag
    calc
      (∑ i : Fin (r + 2),
          twoRestartPhasePartnerRawWeight source q a' A i *
            B.eval (source.germ.coreRoot q i) *
              source.germ.coreRoot q i ^ (j : ℕ)) =
          C₀ * ∑ i : Fin (r + 2),
            (source.germ.coreRoot q i - a') *
                source.germ.coreRoot q i ^ (j : ℕ) /
              (scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        let xi := source.germ.coreRoot q i
        let av := A.eval xi
        let bv := B.eval xi
        let dv := (scalarHopfDelta source.germ.coreRoot q).derivative.eval xi
        have hav : av ≠ 0 := by
          simpa only [av, A, xi] using hregular.incoming_eval_ne i
        have hdv : dv ≠ 0 := by
          simpa only [dv, xi] using
            source.core_delta_derivative_ne_zero hregular.parameter_mem i
        have hab : av * bv = C₀ := by
          simpa only [av, bv, xi] using hprod i
        change (((xi - a') / (av * dv)) * av ^ 2) * bv *
            xi ^ (j : ℕ) =
          C₀ * ((xi - a') * xi ^ (j : ℕ) / dv)
        rw [← hab]
        field_simp [hav, hdv]
      _ = 0 := by rw [hlag', mul_zero]
  change canonicalMonicPolynomial r (source.germ.coreRoot q)
      (twoRestartPhasePartnerRawWeight source q a' A) = B
  exact hcanonical.symm

/-- Changing only the recovery root on a regular zero-normal sheet changes
only the displayed root coordinate of the nonlinear phase chart.
The determinant hypothesis is precisely the shifted partner-chart domain
condition; all factor coordinates are rigid because the product is fixed. -/
theorem twoRestartPhaseCoordinateMap_root_change_eq_of_fixedSheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a' : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hregular : TwoRestartPhaseTwoStepRegularData source q c)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c.1
      (generalMonicPolynomial r c.2)
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)) = 0)
    (hshiftDet : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePartnerRawWeight source q a'
        (generalMonicPolynomial r c.2))).det ≠ 0) :
    twoRestartPhaseCoordinateMap source q (a', c.2) =
      (a', (twoRestartPhaseCoordinateMap source q c).2) := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let H := twoRestartPhaseFactorH Delta c.1 A B
  let C₀ := twoRestartGeneralFactorC source q c
  have hC₀ : C₀ ≠ 0 := by
    simpa only [C₀, A, B, Delta,
      twoRestartGeneralFactorC] using hregular.factorC_ne
  have hAB : A * B = Delta * H + C C₀ := by
    simpa only [Delta, A, B, H, C₀] using
      twoRestartGeneral_fixedSheet_factorPolynomial hregular hU
  have hpartner :
      twoRestartPhasePartnerPolynomial source q a' A = B := by
    simpa only [A, B] using
      twoRestartPhasePartner_root_change_eq_of_fixedSheet
        hregular hU hshiftDet
  have hcoordsBase := twoRestartGeneral_fixedProduct_coordinates
    (source := source) (q := q) (a' := c.1) hregular.parameter_mem hAB hC₀
  have hcoordsShift := twoRestartGeneral_fixedProduct_coordinates
    (source := source) (q := q) (a' := a') hregular.parameter_mem hAB hC₀
  apply Prod.ext
  · rfl
  · change twoRestartPhaseFactorCoordinates source.restart_ge_two
        Delta a' A (twoRestartPhasePartnerPolynomial source q a' A) =
      twoRestartPhaseFactorCoordinates source.restart_ge_two
        Delta c.1 A B
    rw [hpartner]
    funext j
    simp only [twoRestartPhaseFactorCoordinates]
    split_ifs with h0 h1
    · rw [hcoordsShift.1, hcoordsBase.1]
    · rw [hcoordsShift.2.1, hcoordsBase.2.1]
    · rw [hcoordsShift.2.2.1, hcoordsBase.2.2.1]

set_option maxHeartbeats 6000000 in
/-- The recovery-root column of the nonlinear phase chart is the
identity at every regular zero-normal phase. -/
theorem twoRestartPhaseCoordinateMap_fderiv_rootOnly_general
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q k : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hregular : TwoRestartPhaseTwoStepRegularData source q c)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c.1
      (generalMonicPolynomial r c.2)
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)) = 0)
    (hopen : ∀ᶠ c' in nhds c,
      TwoRestartPhaseTwoStepRegularData source q c') :
    (fderiv ℝ (twoRestartPhaseCoordinateMap source q) c)
        (k, (0 : Fin r → ℝ)) =
      (k, (0 : Fin r → ℝ)) := by
  let phi := twoRestartPhaseCoordinateMap source q
  let rootLine : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    (c.1 + k * s, c.2)
  let target : TwoRestartPhaseCoefficientState r :=
    (k, (0 : Fin r → ℝ))
  let explicit : ℝ → TwoRestartPhaseFactorState r := fun s ↦
    (c.1 + k * s, (phi c).2)
  have hrootScalar : HasDerivAt (fun s : ℝ ↦ c.1 + k * s) k 0 := by
    simpa only [add_comm] using
      (hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const c.1
  have hcoeffConst : HasDerivAt (fun _ : ℝ ↦ c.2)
      (0 : Fin r → ℝ) 0 := hasDerivAt_const 0 _
  have hrootLine : HasDerivAt rootLine target 0 := by
    simpa only [rootLine, target] using hrootScalar.prodMk hcoeffConst
  have hrootLineZero : rootLine 0 = c := by simp [rootLine]
  have hphiAnalytic : AnalyticAt ℝ phi c := by
    simpa only [phi] using
      twoRestartPhaseCoordinateMap_analyticAt_of_regular source
        hregular.parameter_mem c hregular.incoming_eval_ne
          hregular.partner_raw_det_ne
  have hphiRoot : HasDerivAt (phi ∘ rootLine)
      ((fderiv ℝ phi c) target) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hrootLine hrootLineZero.symm
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      TwoRestartPhaseTwoStepRegularData source q (rootLine s) :=
    (by
      have ht := hrootLine.continuousAt.tendsto
      rw [hrootLineZero] at ht
      exact ht.eventually hopen)
  have ephi : (phi ∘ rootLine) =ᶠ[nhds 0] explicit := by
    filter_upwards [eregular] with s hs
    simpa only [Function.comp_apply, phi, explicit, rootLine] using
      twoRestartPhaseCoordinateMap_root_change_eq_of_fixedSheet
        hregular hU hs.partner_raw_det_ne
  have hexplicit : HasDerivAt explicit target 0 := by
    have hfixed : HasDerivAt (fun _ : ℝ ↦ (phi c).2)
        (0 : Fin r → ℝ) 0 := hasDerivAt_const 0 _
    simpa only [explicit, target] using hrootScalar.prodMk hfixed
  have hphiExplicit : HasDerivAt (phi ∘ rootLine) target 0 :=
    hexplicit.congr_of_eventuallyEq ephi
  have hu := hphiRoot.unique hphiExplicit
  simpa only [phi, target] using hu

set_option maxHeartbeats 8000000 in
/-- The decoded two-block return, followed by the nonlinear factor
chart, has the source pure-normal column at every regular zero-normal
phase. The outgoing root contains the harmless shear `k`; the intrinsic
normal coordinate itself returns with derivative `u`. -/
theorem hasDerivAt_twoRestartGeneralPureNormal_twoBlockPhase
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q u : ℝ} {c₀ v : TwoRestartPhaseCoefficientState r}
    (hopen : ∀ᶠ c in nhds c₀,
      TwoRestartPhaseTwoStepRegularData source q c)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c₀.1
      (generalMonicPolynomial r c₀.2)
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c₀.1)
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q) c₀) v =
      twoRestartPureNormalFactorDirection u) :
    let C₀ := twoRestartGeneralFactorC source q c₀
    let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
    HasDerivAt
      ((twoRestartPhaseCoordinateMap source q) ∘ fun s : ℝ ↦
        twoRestartPhaseWeightToCoefficientChart source q
          (twoRestartPhaseMonicTwoBlockReturn source q (c₀ + s • v)))
      (k, (twoRestartPureNormalFactorDirection (r := r) u).2) 0 := by
  dsimp only
  let phi := twoRestartPhaseCoordinateMap source q
  let C₀ := twoRestartGeneralFactorC source q c₀
  let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
  let returnCoeff : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    twoRestartPhaseWeightToCoefficientChart source q
      (twoRestartPhaseMonicTwoBlockReturn source q (c₀ + s • v))
  have hregular := hopen.self_of_nhds
  have hcoeff : HasDerivAt returnCoeff (k, v.2) 0 := by
    simpa only [returnCoeff, k, C₀] using
      hasDerivAt_twoRestartGeneralPureNormal_decodedTwoBlockReturn
        hopen hU hroot_ne hv
  have hreturnZero : returnCoeff 0 = c₀ := by
    simpa only [returnCoeff, zero_smul, add_zero] using
      hregular.decodedMonicTwoBlockReturn_eq hU hroot_ne
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi] using
      twoRestartPhaseCoordinateMap_analyticAt_of_regular source
        hregular.parameter_mem c₀ hregular.incoming_eval_ne
          hregular.partner_raw_det_ne
  have hcomposed : HasDerivAt (phi ∘ returnCoeff)
      ((fderiv ℝ phi c₀) (k, v.2)) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcoeff hreturnZero.symm
  let rootDirection : TwoRestartPhaseCoefficientState r :=
    (k, (0 : Fin r → ℝ))
  have hrootColumn :
      (fderiv ℝ phi c₀) rootDirection = rootDirection := by
    simpa only [phi, rootDirection] using
      twoRestartPhaseCoordinateMap_fderiv_rootOnly_general
        hregular hU hopen
  have hva : v.1 = 0 :=
    (twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      source hregular.parameter_mem c₀ hregular.incoming_eval_ne
        hregular.partner_raw_det_ne u (by simpa only [phi] using hv)).1
  have hdecomp : (k, v.2) = v + rootDirection := by
    apply Prod.ext
    · simp [rootDirection, hva]
    · simp [rootDirection]
  have hout : (fderiv ℝ phi c₀) (k, v.2) =
      (k, (twoRestartPureNormalFactorDirection (r := r) u).2) := by
    rw [hdecomp, map_add, hrootColumn]
    rw [show (fderiv ℝ phi c₀) v =
        twoRestartPureNormalFactorDirection u by
      simpa only [phi] using hv]
    apply Prod.ext
    · simp [rootDirection, twoRestartPureNormalFactorDirection]
    · funext j
      simp [rootDirection, twoRestartPureNormalFactorDirection]
  exact hcomposed.congr_deriv hout

/-- Rearrange a raw factor-state direction into the four scalar blocks. -/
def twoRestartCurrentRawPhaseDirectionBlocks
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    : TwoRestartPhaseFactorState r →L[ℝ]
      ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦
        ((d.1,
          d.2 (twoRestartNormalUIndex source.restart_ge_two)),
          ((fun j ↦ d.2
            (twoRestartNormalBIndex source.restart_ge_two j)), 0))
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Prod.ext <;> simp
        · apply Prod.ext
          · funext j
            simp
          · funext g
            simp
      map_smul' := by
        intro s x
        apply Prod.ext
        · apply Prod.ext <;> simp
        · apply Prod.ext
          · funext j
            simp
          · funext g
            simp }

/-- The linear scalar-state direction represented by a raw factor-state
direction.  The fixed `C,H` base offsets disappear on differentiation. -/
def twoRestartCurrentRawPhaseDirectionToScalarCLM
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    TwoRestartPhaseFactorState r →L[ℝ] (Fin (r + 3) → ℝ) :=
  (scalarHopfStateJoinCLM source.restart_ge_two).comp
    (twoRestartCurrentRawPhaseDirectionBlocks source)

def twoRestartCurrentRawPhaseDirectionToScalar
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (d : TwoRestartPhaseFactorState r) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two d.1
    (d.2 (twoRestartNormalUIndex source.restart_ge_two))
    (fun j ↦ d.2
      (twoRestartNormalBIndex source.restart_ge_two j)) 0

@[simp] theorem twoRestartCurrentRawPhaseDirectionToScalar_apply
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (d : TwoRestartPhaseFactorState r) :
    twoRestartCurrentRawPhaseDirectionToScalar source d =
      scalarHopfStateJoin source.restart_ge_two d.1
        (d.2 (twoRestartNormalUIndex source.restart_ge_two))
        (fun j ↦ d.2
          (twoRestartNormalBIndex source.restart_ge_two j)) 0 := rfl

@[simp] theorem twoRestartCurrentRawPhaseDirectionToScalarCLM_apply
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (d : TwoRestartPhaseFactorState r) :
    twoRestartCurrentRawPhaseDirectionToScalarCLM source d =
      twoRestartCurrentRawPhaseDirectionToScalar source d := rfl

@[simp] theorem twoRestartCurrentRawPhaseDirectionToScalar_pureNormal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) (u : ℝ) :
    twoRestartCurrentRawPhaseDirectionToScalar source
        (twoRestartPureNormalFactorDirection u) =
      scalarHopfStateJoin source.restart_ge_two 0 u 0 0 := by
  unfold twoRestartCurrentRawPhaseDirectionToScalar
    twoRestartPureNormalFactorDirection
  congr 1

@[simp] theorem twoRestartCurrentRawPhaseDirectionToScalar_rootNormal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (k u : ℝ) :
    twoRestartCurrentRawPhaseDirectionToScalar source
        (k, (twoRestartPureNormalFactorDirection (r := r) u).2) =
      scalarHopfStateJoin source.restart_ge_two k u 0 0 := by
  unfold twoRestartCurrentRawPhaseDirectionToScalar
    twoRestartPureNormalFactorDirection
  congr 1

/-- The raw-factor-to-scalar translation is affine in the raw factor
state; this exact line identity records its linear part. -/
theorem twoRestartCurrentRawPhaseToScalar_affineLine
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q s : ℝ) (y d : TwoRestartPhaseFactorState r) :
    twoRestartCurrentRawPhaseToScalar source q (y + s • d) 0 =
      twoRestartCurrentRawPhaseToScalar source q y 0 +
        s • twoRestartCurrentRawPhaseDirectionToScalar source d := by
  apply scalarHopfState_ext source.restart_ge_two
  · change scalarHopfStateA
        (twoRestartCurrentRawPhaseToScalar source q (y + s • d) 0) =
      scalarHopfStateA
          (twoRestartCurrentRawPhaseToScalar source q y 0) +
        s * scalarHopfStateA
          (twoRestartCurrentRawPhaseDirectionToScalar source d)
    rw [twoRestartCurrentRawPhaseToScalar_a,
      twoRestartCurrentRawPhaseToScalar_a]
    simp [twoRestartCurrentRawPhaseDirectionToScalar]
  · rw [← twoRestartNormalVector_zero source.restart_ge_two]
    rw [twoRestartCurrentRawPhaseToScalar_normal]
    rw [show scalarHopfStateU
        (twoRestartCurrentRawPhaseToScalar source q y 0 +
          s • twoRestartCurrentRawPhaseDirectionToScalar source d) =
        scalarHopfStateU
          (twoRestartCurrentRawPhaseToScalar source q y 0) +
          s * scalarHopfStateU
            (twoRestartCurrentRawPhaseDirectionToScalar source d) by rfl]
    rw [← twoRestartNormalVector_zero source.restart_ge_two]
    rw [twoRestartCurrentRawPhaseToScalar_normal]
    simp [twoRestartCurrentRawPhaseDirectionToScalar,
      twoRestartPhaseIntrinsicBase]
    ring
  · funext j
    rw [← twoRestartNormalVector_succ source.restart_ge_two]
    rw [twoRestartCurrentRawPhaseToScalar_normal]
    rw [show scalarHopfStateB
        (twoRestartCurrentRawPhaseToScalar source q y 0 +
          s • twoRestartCurrentRawPhaseDirectionToScalar source d) j =
        scalarHopfStateB
          (twoRestartCurrentRawPhaseToScalar source q y 0) j +
          s * scalarHopfStateB
            (twoRestartCurrentRawPhaseDirectionToScalar source d) j by rfl]
    rw [← twoRestartNormalVector_succ source.restart_ge_two]
    rw [twoRestartCurrentRawPhaseToScalar_normal]
    simp [twoRestartCurrentRawPhaseDirectionToScalar,
      twoRestartPhaseIntrinsicBase]
    ring
  · funext g
    rw [show scalarHopfStatePhi
        (twoRestartCurrentRawPhaseToScalar source q y 0 +
          s • twoRestartCurrentRawPhaseDirectionToScalar source d) g =
        scalarHopfStatePhi
          (twoRestartCurrentRawPhaseToScalar source q y 0) g +
          s * scalarHopfStatePhi
            (twoRestartCurrentRawPhaseDirectionToScalar source d) g by rfl]
    simp [twoRestartCurrentRawPhaseDirectionToScalar]

/-- Chain-rule form of the preceding affine translation identity. -/
theorem hasDerivAt_twoRestartCurrentRawPhaseToScalar_comp
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) {curve : ℝ → TwoRestartPhaseFactorState r}
    {y d : TwoRestartPhaseFactorState r}
    (hcurve : HasDerivAt curve d 0) (hcurve0 : curve 0 = y) :
    HasDerivAt
      (fun s ↦ twoRestartCurrentRawPhaseToScalar source q (curve s) 0)
      (twoRestartCurrentRawPhaseDirectionToScalar source d) 0 := by
  let raw := fun y : TwoRestartPhaseFactorState r ↦
    twoRestartCurrentRawPhaseToScalar source q y 0
  let L := twoRestartCurrentRawPhaseDirectionToScalarCLM source
  have hlinear : HasDerivAt (fun s ↦ L (curve s - y)) (L d) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (hcurve.sub_const y)
  have haffine : HasDerivAt (fun s ↦ raw y + L (curve s - y))
      (L d) 0 := hlinear.const_add (raw y)
  have heq : (∀ s, raw (curve s) = raw y + L (curve s - y)) := by
    intro s
    have hline := twoRestartCurrentRawPhaseToScalar_affineLine
      source q 1 y (curve s - y)
    calc
      raw (curve s) = raw (y + (1 : ℝ) • (curve s - y)) := by
        congr 2
        simp only [one_smul]
        abel
      _ = raw y + (1 : ℝ) •
          twoRestartCurrentRawPhaseDirectionToScalar source
            (curve s - y) := by
        simpa only [raw] using hline
      _ = raw y + L (curve s - y) := by
        simp only [one_smul, L,
          twoRestartCurrentRawPhaseDirectionToScalarCLM_apply]
  have hresult : HasDerivAt (fun s ↦ raw (curve s)) (L d) 0 :=
    haffine.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  change HasDerivAt (fun s ↦
    twoRestartCurrentRawPhaseToScalar source q (curve s) 0)
      (twoRestartCurrentRawPhaseDirectionToScalarCLM source d) 0
    at hresult
  rw [twoRestartCurrentRawPhaseDirectionToScalarCLM_apply] at hresult
  exact hresult

set_option maxHeartbeats 10000000 in
/-- The current physical return has the source normal column
at every regular zero-normal coefficient phase contained in the nonlinear
chart. This statement is local and hypothesis-driven: it is
the column identity used later on the open regular collar. -/
theorem twoRestartCurrentIntrinsicPhysicalReturn_fderiv_pureNormal
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q u : ℝ} {c₀ v : TwoRestartPhaseCoefficientState r}
    (hopen : ∀ᶠ c in nhds c₀,
      TwoRestartPhaseTwoStepRegularData source q c)
    (hsource : ∀ᶠ c in nhds c₀,
      (q, c) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).source)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c₀.1
      (generalMonicPolynomial r c₀.2)
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c₀.1)
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q) c₀) v =
      twoRestartPureNormalFactorDirection u)
    (hreturnDiff : DifferentiableAt ℝ
      (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q)
      (twoRestartCurrentRawPhaseToScalar source q
        (twoRestartPhaseCoordinateMap source q c₀) 0)) :
    let C₀ := twoRestartGeneralFactorC source q c₀
    let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
    (fderiv ℝ
      (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q)
      (twoRestartCurrentRawPhaseToScalar source q
        (twoRestartPhaseCoordinateMap source q c₀) 0))
      (scalarHopfStateJoin source.restart_ge_two 0 u 0 0) =
        scalarHopfStateJoin source.restart_ge_two k u 0 0 := by
  dsimp only
  let phi := twoRestartPhaseCoordinateMap source q
  let line : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    c₀ + s • v
  let phaseIn : ℝ → TwoRestartPhaseFactorState r := fun s ↦
    phi (line s)
  let input : ℝ → (Fin (r + 3) → ℝ) := fun s ↦
    twoRestartCurrentRawPhaseToScalar source q (phaseIn s) 0
  let returnCoeff : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    twoRestartPhaseWeightToCoefficientChart source q
      (twoRestartPhaseMonicTwoBlockReturn source q (line s))
  let phaseOut : ℝ → TwoRestartPhaseFactorState r := fun s ↦
    phi (returnCoeff s)
  let output : ℝ → (Fin (r + 3) → ℝ) := fun s ↦
    twoRestartCurrentRawPhaseToScalar source q (phaseOut s) 0
  let C₀ := twoRestartGeneralFactorC source q c₀
  let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
  have hregular := hopen.self_of_nhds
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hline0 : line 0 = c₀ := by simp [line]
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi] using
      twoRestartPhaseCoordinateMap_analyticAt_of_regular source
        hregular.parameter_mem c₀ hregular.incoming_eval_ne
          hregular.partner_raw_det_ne
  have hphaseInRaw : HasDerivAt phaseIn ((fderiv ℝ phi c₀) v) 0 := by
    change HasDerivAt (phi ∘ line) ((fderiv ℝ phi c₀) v) 0
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hphaseIn : HasDerivAt phaseIn
      (twoRestartPureNormalFactorDirection u) 0 :=
    hphaseInRaw.congr_deriv hv
  have hphaseIn0 : phaseIn 0 = phi c₀ := by simp [phaseIn, line]
  have hinputRaw :=
    hasDerivAt_twoRestartCurrentRawPhaseToScalar_comp
      source q hphaseIn hphaseIn0
  have hinput : HasDerivAt input
      (scalarHopfStateJoin source.restart_ge_two 0 u 0 0) 0 := by
    simpa only [input,
      twoRestartCurrentRawPhaseDirectionToScalar_pureNormal]
      using hinputRaw
  have hphaseOut : HasDerivAt phaseOut
      (k, (twoRestartPureNormalFactorDirection (r := r) u).2) 0 := by
    change HasDerivAt (phi ∘ returnCoeff)
      (k, (twoRestartPureNormalFactorDirection (r := r) u).2) 0
    simpa only [phi, returnCoeff, line, k, C₀] using
      hasDerivAt_twoRestartGeneralPureNormal_twoBlockPhase
        hopen hU hroot_ne hv
  have hreturnZero : returnCoeff 0 = c₀ := by
    simpa only [returnCoeff, line, zero_smul, add_zero] using
      hregular.decodedMonicTwoBlockReturn_eq hU hroot_ne
  have hphaseOut0 : phaseOut 0 = phi c₀ := by
    simp only [phaseOut, hreturnZero]
  have houtputRaw :=
    hasDerivAt_twoRestartCurrentRawPhaseToScalar_comp
      source q hphaseOut hphaseOut0
  have houtput : HasDerivAt output
      (scalarHopfStateJoin source.restart_ge_two k u 0 0) 0 := by
    simpa only [output,
      twoRestartCurrentRawPhaseDirectionToScalar_rootNormal]
      using houtputRaw
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      TwoRestartPhaseTwoStepRegularData source q (line s) := by
    have ht := hline.continuousAt.tendsto
    rw [hline0] at ht
    exact ht.eventually hopen
  have esource : ∀ᶠ s in nhds (0 : ℝ),
      (q, line s) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).source := by
    have ht := hline.continuousAt.tendsto
    rw [hline0] at ht
    exact ht.eventually hsource
  have eexact :
      (fun s ↦ twoRestartCurrentIntrinsicPhysicalReturn
        source hcoprime q (input s)) =ᶠ[nhds 0] output := by
    filter_upwards [eregular, esource] with s hs hc
    simpa only [input, output, phaseIn, phaseOut, phi, returnCoeff, line] using
      twoRestartCurrentIntrinsicPhysicalReturn_rawPhase_zeroExternal
        source hcoprime hc hs
  have hphysical : HasDerivAt
      (fun s ↦ twoRestartCurrentIntrinsicPhysicalReturn
        source hcoprime q (input s))
      (scalarHopfStateJoin source.restart_ge_two k u 0 0) 0 :=
    houtput.congr_of_eventuallyEq eexact
  have hinput0 : input 0 =
      twoRestartCurrentRawPhaseToScalar source q (phi c₀) 0 := by
    simp [input, phaseIn, line]
  have hchain : HasDerivAt
      (fun s ↦ twoRestartCurrentIntrinsicPhysicalReturn
        source hcoprime q (input s))
      ((fderiv ℝ
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q)
        (twoRestartCurrentRawPhaseToScalar source q (phi c₀) 0))
        (scalarHopfStateJoin source.restart_ge_two 0 u 0 0)) 0 :=
    hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hinput hinput0.symm
  have hu := hchain.unique hphysical
  simpa only [phi, k, C₀] using hu

end

end ProofProject
