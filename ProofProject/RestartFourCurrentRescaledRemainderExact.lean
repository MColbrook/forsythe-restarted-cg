module

public import ProofProject.RestartFourCurrentRescaledRemainderExtension

@[expose] public section


/-!
# Exact identification of the analytic remainder extension

This file identifies the analytic quotient assembled from the four named
Taylor defects with the `n`-indexed remainder. The proof keeps
the displaced parameter explicit.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)
local notation "RestartFourScaleParameter" =>
  ((ℝ × ℝ) × RestartFourWeightedDisplacement)
local notation "RestartFourRescaledParameter" =>
  ((ℝ × RestartFourState) × ℝ)

set_option maxHeartbeats 5000000

private theorem restartFour_exp_sub_two_log_nat
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.exp (x - 2 * Real.log (n : ℝ)) =
      (n : ℝ)⁻¹ ^ 2 * Real.exp x := by
  have hnpos : 0 < (n : ℝ) := by positivity
  rw [Real.exp_sub]
  rw [show 2 * Real.log (n : ℝ) =
    Real.log (n : ℝ) + Real.log (n : ℝ) by ring]
  rw [Real.exp_add]
  simp only [Real.exp_log hnpos]
  field_simp

/-- The logarithmic chart scale has exactly the physical weighted
displacement encoded by `restartFourCurrentRescaledWeightedInput`. -/
theorem restartFourCurrentPhysicalWeightedScaleInput_rescaled
    (d : RestartFourAlgebraicData) (q : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (z : RestartFourState) :
    restartFourCurrentPhysicalWeightedScaleInput d
        (restartFourCurrentRescaledWeightedInput d
          ((q, z), (n : ℝ)⁻¹)) =
      ((q, z 0),
        restartFourCurrentLogPhysicalDisplacement d q
          (restartFourLogChartScale d q n z)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  apply Prod.ext
  · simp [restartFourCurrentPhysicalWeightedScaleInput,
      restartFourCurrentQAFromOffset,
      restartFourCurrentRescaledWeightedInput,
      restartFourCurrentRescaledPassive]
  · apply Prod.ext <;> funext i
    · fin_cases i <;>
        simp [restartFourCurrentPhysicalWeightedScaleInput,
          restartFourCurrentRescaledWeightedInput,
          restartFourCurrentRescaledPassive,
          restartFourCurrentRescaledCoreDirection,
          restartFourCurrentLogPhysicalDisplacement,
          restartFourLogChartScale, Pi.smul_apply, smul_eq_mul] <;>
        field_simp [hn0]
    · fin_cases i
      · simp [restartFourCurrentPhysicalWeightedScaleInput,
          restartFourCurrentRescaledWeightedInput,
          restartFourCurrentRescaledPassive,
          restartFourCurrentRescaledExternalDirection,
          restartFourCurrentLogPhysicalDisplacement,
          restartFourLogChartScale, Pi.smul_apply, smul_eq_mul,
          restartFour_exp_sub_two_log_nat hn]
        field_simp [hn0]
      · simp [restartFourCurrentPhysicalWeightedScaleInput,
          restartFourCurrentRescaledWeightedInput,
          restartFourCurrentRescaledPassive,
          restartFourCurrentRescaledExternalDirection,
          restartFourCurrentLogPhysicalDisplacement,
          restartFourLogChartScale, Pi.smul_apply, smul_eq_mul,
          restartFour_exp_sub_two_log_nat hn]
        field_simp [hn0]

/-- Exact logarithmic increment identity used by the two external coordinates. -/
theorem restartFour_log_succ_sub_log_eq_scaleCorrection
    {n : ℕ} (hn : 1 ≤ n) :
    2 * (Real.log (n + 1 : ℝ) - Real.log (n : ℝ)) -
        2 / (n : ℝ) =
      restartFourScalarLogScaleCorrection (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsucc0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hratio : (n + 1 : ℝ) / (n : ℝ) =
      1 + (n : ℝ)⁻¹ := by
    field_simp
  rw [← Real.log_div hsucc0 hn0, hratio]
  unfold restartFourScalarLogScaleCorrection
  field_simp

/-- The retained external tangent term scales linearly with the core
direction. -/
theorem restartFourDApply_rescaled_stateB
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2)
    {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourDApply d q h (restartFourStateB z) / (n : ℝ) =
      restartFourDApply d q h
        ![restartFourLogChartScale d q n z 2 -
            restartFourCriticalB d q 0,
          restartFourLogChartScale d q n z 3 -
            restartFourCriticalB d q 1,
          restartFourLogChartScale d q n z 4 -
            restartFourCriticalB d q 2] := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold restartFourDApply restartFourStateB restartFourLogChartScale
  fin_cases h <;> simp
  all_goals field_simp [hn0] <;> ring

/-- Pointwise exact identification.  The three displayed quotient laws are
precisely what the analytic extension theorem supplies on a neighbourhood
of the critical tube. -/
theorem restartFourCurrentRescaledRemainder_eq_extension_of_relations
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (extension : RestartFourRescaledParameter → RestartFourState)
    (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState)
    (hA :
      restartFourCurrentPhysicalScaledRemainderA d hd
          (restartFourCurrentRescaledWeightedInput d
            ((q, z), (n : ℝ)⁻¹)) =
        (n : ℝ)⁻¹ ^ 2 * extension ((q, z), (n : ℝ)⁻¹) 0)
    (hcore :
      (1 + (n : ℝ)⁻¹) •
          restartFourCurrentPhysicalScaledRemainderCore d hd
            (restartFourCurrentRescaledWeightedInput d
              ((q, z), (n : ℝ)⁻¹)) =
        (n : ℝ)⁻¹ ^ 3 •
          (restartFourCurrentRescaledCorePart
              (extension ((q, z), (n : ℝ)⁻¹)) -
            restartFourCurrentRescaledRetainedCore d hd (q, z)))
    (hexternal :
      (fun h ↦ restartFourScalarLogScaleCorrection (n : ℝ)⁻¹ +
          restartFourCurrentPhysicalScaledFullLogMultiplierRemainder d hd h
            (restartFourCurrentRescaledWeightedInput d
              ((q, z), (n : ℝ)⁻¹))) =
        (n : ℝ)⁻¹ ^ 2 •
          restartFourCurrentRescaledExternalPart
            (extension ((q, z), (n : ℝ)⁻¹)))
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hfactor : ∀ h : Fin 2,
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourLogExternalToPhysical d q
            (restartFourLogChartScale d q n z))
          (restartFourScalarExternalIndex h) =
        (restartFourLogExternalToPhysical d q
            (restartFourLogChartScale d q n z))
            (restartFourScalarExternalIndex h) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q
              (restartFourLogChartScale d q n z)) h)
    (hmul : ∀ h : Fin 2,
      0 < restartFourCurrentPhysicalExternalMultiplier d hd q
        (restartFourLogExternalToPhysical d q
          (restartFourLogChartScale d q n z)) h) :
    restartFourRescaledLogTaylorRemainder d
        (fun a ↦ restartFourCurrentActualBeta d hd (q, a))
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q
        (restartFourCurrentLogDefectAt d hd q)
        (restartFourCurrentLogTaylorRemainderAAt d hd q)
        (restartFourCurrentLogTaylorRemainderUAt d hd q)
        (restartFourCurrentLogTaylorRemainderBAt d hd q)
        (restartFourCurrentLogTaylorRemainderLAt d hd q) n z =
      extension ((q, z), (n : ℝ)⁻¹) := by
  let c := restartFourLogChartScale d q n z
  let input := restartFourCurrentRescaledWeightedInput d
    ((q, z), (n : ℝ)⁻¹)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hinput := restartFourCurrentPhysicalWeightedScaleInput_rescaled
    d q hn z
  have hAid : restartFourCurrentPhysicalScaledRemainderA d hd input =
      restartFourCurrentLogTaylorRemainderAAt d hd q c := by
    unfold restartFourCurrentPhysicalScaledRemainderA
    rw [show restartFourCurrentPhysicalWeightedScaleInput d input =
      ((q, z 0), restartFourCurrentLogPhysicalDisplacement d q c) by
        simpa only [input, c] using hinput]
    exact (restartFourCurrentLogTaylorRemainderAAt_eq_physical d hd q c).symm
  have hCoreId : restartFourCurrentPhysicalScaledRemainderCore d hd input =
      ![restartFourCurrentLogTaylorRemainderUAt d hd q c,
        restartFourCurrentLogTaylorRemainderBAt d hd q c 0,
        restartFourCurrentLogTaylorRemainderBAt d hd q c 1,
        restartFourCurrentLogTaylorRemainderBAt d hd q c 2] := by
    unfold restartFourCurrentPhysicalScaledRemainderCore
    rw [show restartFourCurrentPhysicalWeightedScaleInput d input =
      ((q, z 0), restartFourCurrentLogPhysicalDisplacement d q c) by
        simpa only [input, c] using hinput]
    exact (restartFourCurrentLogTaylorRemainderCoreAt_eq_physical d hd q c).symm
  have hqa : restartFourCurrentQAFromOffset d input.1 = (q, z 0) := by
    simp [input, restartFourCurrentRescaledWeightedInput,
      restartFourCurrentRescaledPassive, restartFourCurrentQAFromOffset]
  have hw :
      ((n : ℝ)⁻¹ • input.1.2.1,
          (n : ℝ)⁻¹ ^ 2 • input.1.2.2) =
        restartFourCurrentLogPhysicalDisplacement d q c := by
    have hp := congrArg Prod.snd hinput
    change ((n : ℝ)⁻¹ • input.1.2.1,
        (n : ℝ)⁻¹ ^ 2 • input.1.2.2) =
      restartFourCurrentLogPhysicalDisplacement d q c at hp
    exact hp
  have hFullId (h : Fin 2) :
      restartFourCurrentPhysicalScaledFullLogMultiplierRemainder d hd h input =
        restartFourCurrentLogDefectAt d hd q (restartFourStateB c) h -
            restartFourDApply d q h
              ![c 2 - restartFourCriticalB d q 0,
                c 3 - restartFourCriticalB d q 1,
                c 4 - restartFourCriticalB d q 2] +
          restartFourCurrentLogTaylorRemainderLAt d hd q c h := by
    unfold restartFourCurrentPhysicalScaledFullLogMultiplierRemainder
    rw [hqa]
    change restartFourCurrentPhysicalFullLogMultiplierRemainder d hd
      (q, z 0) h
        ((n : ℝ)⁻¹ • input.1.2.1,
          (n : ℝ)⁻¹ ^ 2 • input.1.2.2) = _
    rw [hw]
    exact (restartFourCurrentLogDefect_add_remainderL_eq_fullPhysical
      hd q c h hamp (hfactor h) (hmul h)).symm
  funext i
  fin_cases i
  · change (n : ℝ) ^ 2 *
        restartFourCurrentLogTaylorRemainderAAt d hd q c = _
    rw [← hAid]
    have hA' : restartFourCurrentPhysicalScaledRemainderA d hd input =
        (n : ℝ)⁻¹ ^ 2 * extension ((q, z), (n : ℝ)⁻¹) 0 := by
      simpa only [input] using hA
    rw [hA']
    field_simp
    congr
  · have hc := congrFun hcore 0
    rw [hCoreId] at hc
    simp [c, input, restartFourRescaledLogTaylorRemainder,
      restartFourCurrentRescaledCorePart,
      restartFourCurrentRescaledRetainedCore,
      restartFourLeadingFamilyWithQuadratic, Pi.smul_apply,
      smul_eq_mul] at hc ⊢
    field_simp [hn0] at hc ⊢
    linarith
  · have hc := congrFun hcore 1
    rw [hCoreId] at hc
    simp [c, input, restartFourRescaledLogTaylorRemainder,
      restartFourCurrentRescaledCorePart,
      restartFourCurrentRescaledRetainedCore,
      restartFourLeadingFamilyWithQuadratic, Pi.smul_apply,
      smul_eq_mul] at hc ⊢
    field_simp [hn0] at hc ⊢
    linarith
  · have hc := congrFun hcore 2
    rw [hCoreId] at hc
    simp [c, input, restartFourRescaledLogTaylorRemainder,
      restartFourCurrentRescaledCorePart,
      restartFourCurrentRescaledRetainedCore,
      restartFourLeadingFamilyWithQuadratic, Pi.smul_apply,
      smul_eq_mul] at hc ⊢
    field_simp [hn0] at hc ⊢
    linarith
  · have hc := congrFun hcore 3
    rw [hCoreId] at hc
    simp [c, input, restartFourRescaledLogTaylorRemainder,
      restartFourCurrentRescaledCorePart,
      restartFourCurrentRescaledRetainedCore,
      restartFourLeadingFamilyWithQuadratic, Pi.smul_apply,
      smul_eq_mul] at hc ⊢
    field_simp [hn0] at hc ⊢
    linarith
  · have he := congrFun hexternal 0
    rw [hFullId 0] at he
    rw [← restartFourDApply_rescaled_stateB d q 0 hn z] at he
    rw [← restartFour_log_succ_sub_log_eq_scaleCorrection hn] at he
    simp [c, input, restartFourRescaledLogTaylorRemainder,
      restartFourCurrentRescaledExternalPart,
      Pi.smul_apply, smul_eq_mul] at he ⊢
    field_simp [hn0] at he ⊢
    linarith
  · have he := congrFun hexternal 1
    rw [hFullId 1] at he
    rw [← restartFourDApply_rescaled_stateB d q 1 hn z] at he
    rw [← restartFour_log_succ_sub_log_eq_scaleCorrection hn] at he
    simp [c, input, restartFourRescaledLogTaylorRemainder,
      restartFourCurrentRescaledExternalPart,
      Pi.smul_apply, smul_eq_mul] at he ⊢
    field_simp [hn0] at he ⊢
    linarith

end

end ProofProject
