module

public import ProofProject.RestartFourCurrentWeightedTaylorRealization
public import ProofProject.RestartFourCurrentParametricWeightedRemainders

@[expose] public section


/-!
# Moving-parameter realization of the named logarithmic remainders

The analytic Taylor estimates are naturally proved in physical external
mass. This file identifies those physical extensions with the four
remainders appearing in the logarithmic Taylor identity.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Set
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)

set_option maxHeartbeats 200000

/-- Express a logarithmic chart state as a displacement from its moving
physical fixed-sheet base. -/
def restartFourCurrentLogPhysicalDisplacement
    (d : RestartFourAlgebraicData) (q : ℝ) (c : RestartFourState) :
    RestartFourWeightedDisplacement :=
  (![c 1,
      c 2 - restartFourCriticalB d q 0,
      c 3 - restartFourCriticalB d q 1,
      c 4 - restartFourCriticalB d q 2],
    ![d.amplitude q 0 * Real.exp (c 5),
      d.amplitude q 1 * Real.exp (c 6)])

/-- The physical state associated to the preceding displacement is exactly
the physical realization of the logarithmic chart state. -/
theorem restartFourCurrentParametricPhysicalState_logPhysicalDisplacement
    (d : RestartFourAlgebraicData) (q : ℝ) (c : RestartFourState) :
    restartFourCurrentParametricPhysicalState d (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) =
      restartFourLogExternalToPhysical d q c := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentParametricPhysicalState,
      restartFourCurrentLogPhysicalDisplacement,
      restartFourLogExternalToPhysical] <;> ring

/-- The logarithmic return is the physical scalar return followed by
the physical-to-log change in the two external output coordinates. -/
theorem restartFourCurrentExactLogChartReturnAt_eq_physical
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c =
      restartFourPhysicalExternalToLog d q
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourLogExternalToPhysical d q c)) := by
  rfl

private theorem restartFourCurrentParametricPhysicalReturn_logDisplacement
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentParametricPhysicalReturn d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) =
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
        (restartFourLogExternalToPhysical d q c) := by
  unfold restartFourCurrentParametricPhysicalReturn
  exact congrArg
    (restartFourCurrentCertifiedIntrinsicScalarReturn d hd q)
    (restartFourCurrentParametricPhysicalState_logPhysicalDisplacement d q c)

private theorem restartFourCurrentExactLogChartReturnAt_eq_parametricPhysical
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c =
      restartFourPhysicalExternalToLog d q
        (restartFourCurrentParametricPhysicalReturn d hd (q, c 0)
          (restartFourCurrentLogPhysicalDisplacement d q c)) :=
  (restartFourCurrentExactLogChartReturnAt_eq_physical d hd q c).trans
    (congrArg (restartFourPhysicalExternalToLog d q)
      (restartFourCurrentParametricPhysicalReturn_logDisplacement
        d hd q c).symm)

@[simp] private theorem restartFourPhysicalExternalToLog_apply_zero
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    restartFourPhysicalExternalToLog d q z 0 = z 0 := rfl

@[simp] private theorem restartFourPhysicalExternalToLog_apply_one
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    restartFourPhysicalExternalToLog d q z 1 = z 1 := rfl

@[simp] private theorem restartFourPhysicalExternalToLog_apply_two
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    restartFourPhysicalExternalToLog d q z 2 = z 2 := rfl

@[simp] private theorem restartFourPhysicalExternalToLog_apply_three
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    restartFourPhysicalExternalToLog d q z 3 = z 3 := rfl

@[simp] private theorem restartFourPhysicalExternalToLog_apply_four
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    restartFourPhysicalExternalToLog d q z 4 = z 4 := rfl

private theorem restartFourCurrentExactLogChartReturnAt_apply_zero
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c 0 =
      restartFourCurrentParametricPhysicalReturn d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) 0 := by
  have h := congrArg (fun z ↦ z 0)
    (restartFourCurrentExactLogChartReturnAt_eq_parametricPhysical d hd q c)
  rw [restartFourPhysicalExternalToLog_apply_zero] at h
  exact h

private theorem restartFourCurrentExactLogChartReturnAt_apply_one
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c 1 =
      restartFourCurrentParametricPhysicalReturn d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) 1 := by
  have h := congrArg (fun z ↦ z 1)
    (restartFourCurrentExactLogChartReturnAt_eq_parametricPhysical d hd q c)
  rw [restartFourPhysicalExternalToLog_apply_one] at h
  exact h

private theorem restartFourCurrentExactLogChartReturnAt_apply_two
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c 2 =
      restartFourCurrentParametricPhysicalReturn d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) 2 := by
  have h := congrArg (fun z ↦ z 2)
    (restartFourCurrentExactLogChartReturnAt_eq_parametricPhysical d hd q c)
  rw [restartFourPhysicalExternalToLog_apply_two] at h
  exact h

private theorem restartFourCurrentExactLogChartReturnAt_apply_three
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c 3 =
      restartFourCurrentParametricPhysicalReturn d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) 3 := by
  have h := congrArg (fun z ↦ z 3)
    (restartFourCurrentExactLogChartReturnAt_eq_parametricPhysical d hd q c)
  rw [restartFourPhysicalExternalToLog_apply_three] at h
  exact h

private theorem restartFourCurrentExactLogChartReturnAt_apply_four
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c 4 =
      restartFourCurrentParametricPhysicalReturn d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) 4 := by
  have h := congrArg (fun z ↦ z 4)
    (restartFourCurrentExactLogChartReturnAt_eq_parametricPhysical d hd q c)
  rw [restartFourPhysicalExternalToLog_apply_four] at h
  exact h

private theorem restartFourLogTaylorNormalTerm_eq_physical
    (d : RestartFourAlgebraicData)
    (beta : ℝ → ℝ) (q : ℝ) (c : RestartFourState) :
    restartFourLogTaylorNormalTerm d beta q c =
      beta (c 0) *
          (restartFourCurrentLogPhysicalDisplacement d q c).1 0 ^ 2 +
        (restartFourNormalCoeff d q (c 0) 0 *
            (restartFourCurrentLogPhysicalDisplacement d q c).2 0 +
          restartFourNormalCoeff d q (c 0) 1 *
            (restartFourCurrentLogPhysicalDisplacement d q c).2 1) := by
  simp [restartFourLogTaylorNormalTerm,
    restartFourCurrentLogPhysicalDisplacement,
    restartFourStateLogAmplitude, Fin.sum_univ_two]
  ring

private theorem restartFourLogTaylorTangentTerm_eq_physical
    (d : RestartFourAlgebraicData)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (c : RestartFourState)
    (j : Fin 3) :
    restartFourLogTaylorTangentTerm d qTwo q c j =
      qTwo (c 0) j *
          (restartFourCurrentLogPhysicalDisplacement d q c).1 0 ^ 2 +
        (d.tangent q (c 0) 0 j *
            (restartFourCurrentLogPhysicalDisplacement d q c).2 0 +
          d.tangent q (c 0) 1 j *
            (restartFourCurrentLogPhysicalDisplacement d q c).2 1) := by
  simp [restartFourLogTaylorTangentTerm,
    restartFourCurrentLogPhysicalDisplacement,
    restartFourStateLogAmplitude, Fin.sum_univ_two]
  ring

/-- Exact identification of the named recovery remainder with its physical
extension. -/
theorem restartFourCurrentLogTaylorRemainderAAt_eq_physical
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentLogTaylorRemainderAAt d hd q c =
      restartFourCurrentPhysicalRemainderA d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) := by
  rw [restartFourCurrentLogTaylorRemainderAAt,
    restartFourCurrentPhysicalRemainderA,
    restartFourCurrentExactLogChartReturnAt_apply_zero]
  rfl

/-- Exact identification of the named normal and tangent remainders with the
four-vector physical extension. -/
theorem restartFourCurrentLogTaylorRemainderCoreAt_eq_physical
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    ![restartFourCurrentLogTaylorRemainderUAt d hd q c,
      restartFourCurrentLogTaylorRemainderBAt d hd q c 0,
      restartFourCurrentLogTaylorRemainderBAt d hd q c 1,
      restartFourCurrentLogTaylorRemainderBAt d hd q c 2] =
      restartFourCurrentPhysicalRemainderCore d hd (q, c 0)
        (restartFourCurrentLogPhysicalDisplacement d q c) := by
  funext i
  fin_cases i
  · rw [restartFourCurrentLogTaylorRemainderUAt,
      restartFourCurrentPhysicalRemainderCore]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail]
    rw [restartFourCurrentExactLogChartReturnAt_apply_one,
      restartFourLogTaylorNormalTerm_eq_physical]
    simp [restartFourCurrentLogPhysicalDisplacement]
    ring
  · rw [restartFourCurrentLogTaylorRemainderBAt,
      restartFourCurrentPhysicalRemainderCore]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail]
    rw [restartFourCurrentExactLogChartReturnAt_apply_two,
      restartFourLogTaylorTangentTerm_eq_physical d
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q c 0]
    simp [restartFourCurrentLogPhysicalDisplacement]
    ring
  · rw [restartFourCurrentLogTaylorRemainderBAt,
      restartFourCurrentPhysicalRemainderCore]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail]
    rw [restartFourCurrentExactLogChartReturnAt_apply_three,
      restartFourLogTaylorTangentTerm_eq_physical d
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q c 1]
    simp [restartFourCurrentLogPhysicalDisplacement]
    ring
  · rw [restartFourCurrentLogTaylorRemainderBAt,
      restartFourCurrentPhysicalRemainderCore]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail]
    rw [restartFourCurrentExactLogChartReturnAt_apply_four,
      restartFourLogTaylorTangentTerm_eq_physical d
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q c 2]
    simp [restartFourCurrentLogPhysicalDisplacement]
    ring

/-- Positive logarithmic representative of the anisotropically scaled
physical displacement `(t x,t² e)`. -/
def restartFourCurrentPositiveWeightedLogState
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ)
    (x : RestartFourCoreDisplacement)
    (e : RestartFourExternalDisplacement) (t : ℝ) : RestartFourState :=
  restartFourPhysicalExternalToLog d qa.1
    (restartFourCurrentParametricPhysicalState d qa (t • x, t ^ 2 • e))

@[simp]
theorem restartFourCurrentPositiveWeightedLogState_apply_zero
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ)
    (x : RestartFourCoreDisplacement)
    (e : RestartFourExternalDisplacement) (t : ℝ) :
    restartFourCurrentPositiveWeightedLogState d qa x e t 0 = qa.2 := by
  rfl

/-- On the positive scaling germ, decoding the logarithmic representative
recovers the original physical weighted displacement exactly. -/
theorem restartFourCurrentLogPhysicalDisplacement_positiveWeightedLogState
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ)
    (x : RestartFourCoreDisplacement)
    (e : RestartFourExternalDisplacement) {t : ℝ}
    (hamp : ∀ g : Fin 2, 0 < d.amplitude qa.1 g)
    (he : ∀ g : Fin 2, 0 < e g) (ht : 0 < t) :
    restartFourCurrentLogPhysicalDisplacement d qa.1
        (restartFourCurrentPositiveWeightedLogState d qa x e t) =
      (t • x, t ^ 2 • e) := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [restartFourCurrentLogPhysicalDisplacement,
        restartFourCurrentPositiveWeightedLogState,
        restartFourPhysicalExternalToLog,
        restartFourCurrentParametricPhysicalState] <;> ring
  · funext g
    fin_cases g
    · have hratio : 0 <
          (t ^ 2 * e 0) / d.amplitude qa.1 0 :=
        div_pos (mul_pos (sq_pos_of_pos ht) (he 0)) (hamp 0)
      simp [restartFourCurrentLogPhysicalDisplacement,
        restartFourCurrentPositiveWeightedLogState,
        restartFourPhysicalExternalToLog,
        restartFourCurrentParametricPhysicalState,
        Real.exp_log hratio]
      field_simp [(hamp 0).ne']
    · have hratio : 0 <
          (t ^ 2 * e 1) / d.amplitude qa.1 1 :=
        div_pos (mul_pos (sq_pos_of_pos ht) (he 1)) (hamp 1)
      simp [restartFourCurrentLogPhysicalDisplacement,
        restartFourCurrentPositiveWeightedLogState,
        restartFourPhysicalExternalToLog,
        restartFourCurrentParametricPhysicalState,
        Real.exp_log hratio]
      field_simp [(hamp 1).ne']

set_option maxHeartbeats 500000 in
/-- The named recovery, normal, and tangent defects have their weighted orders at every nearby parameter, on the positive logarithmic germ.
The two physical amplitudes are hypotheses only because this reusable local
statement does not choose a particular nearby parameter. -/
theorem restartFourCurrentNamedLogCoreRemainders_weightedOrders_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      (∀ g : Fin 2, 0 < d.amplitude qa.1 g) →
      ∀ x : RestartFourCoreDisplacement,
      ∀ e : RestartFourExternalDisplacement, (∀ g, 0 < e g) →
        (fun t : ℝ ↦ restartFourCurrentLogTaylorRemainderAAt d hd qa.1
          (restartFourCurrentPositiveWeightedLogState d qa x e t))
            =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ ↦ t ^ 2) ∧
        (fun t : ℝ ↦
          ![restartFourCurrentLogTaylorRemainderUAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t),
            restartFourCurrentLogTaylorRemainderBAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t) 0,
            restartFourCurrentLogTaylorRemainderBAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t) 1,
            restartFourCurrentLogTaylorRemainderBAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t) 2])
            =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ ↦ t ^ 3) := by
  filter_upwards [restartFourCurrentPhysicalRemainders_weightedOrders_eventually
      hd halphaInterior] with qa hphysical
  intro hamp x e he
  obtain ⟨hA, hcore⟩ := hphysical x e
  have heqA : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      restartFourCurrentPhysicalRemainderA d hd qa (t • x, t ^ 2 • e) =
        restartFourCurrentLogTaylorRemainderAAt d hd qa.1
          (restartFourCurrentPositiveWeightedLogState d qa x e t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [restartFourCurrentLogTaylorRemainderAAt_eq_physical]
    rw [restartFourCurrentPositiveWeightedLogState_apply_zero]
    rw [restartFourCurrentLogPhysicalDisplacement_positiveWeightedLogState
      d qa x e hamp he ht]
  have heqCore : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      restartFourCurrentPhysicalRemainderCore d hd qa (t • x, t ^ 2 • e) =
        ![restartFourCurrentLogTaylorRemainderUAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t),
            restartFourCurrentLogTaylorRemainderBAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t) 0,
            restartFourCurrentLogTaylorRemainderBAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t) 1,
            restartFourCurrentLogTaylorRemainderBAt d hd qa.1
              (restartFourCurrentPositiveWeightedLogState d qa x e t) 2] := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [restartFourCurrentLogTaylorRemainderCoreAt_eq_physical]
    rw [restartFourCurrentPositiveWeightedLogState_apply_zero]
    rw [restartFourCurrentLogPhysicalDisplacement_positiveWeightedLogState
      d qa x e hamp he ht]
  constructor
  · exact (hA.mono inf_le_left).congr'
      heqA (Filter.Eventually.of_forall fun _ ↦ rfl)
  · exact (hcore.mono inf_le_left).congr'
      heqCore (Filter.Eventually.of_forall fun _ ↦ rfl)

end

end ProofProject
