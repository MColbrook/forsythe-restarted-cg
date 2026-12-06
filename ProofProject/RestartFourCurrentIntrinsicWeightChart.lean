module

public import ProofProject.RestartFourPhaseCoordinateJointInverse
public import ProofProject.RestartFourIntrinsicFixedSheetGeneral

@[expose] public section


/-!
# The intrinsic weight chart at the current spectral parameter

This is the chart. Its coefficient inverse is obtained from the
one joint inverse-function chart, so the phase map in both directions is
`Φ_q` at the current parameter rather than at a frozen base value.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- Recover the current-parameter coefficient state from intrinsic phase
coordinates using the single joint inverse chart. -/
def restartFourCurrentPhaseCoordinateInverse
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (y : RestartFourPhaseCoefficientState) :
    RestartFourPhaseCoefficientState :=
  ((restartFourPhaseCoordinateJointHomeomorph hd).symm (q, y)).2

/-- Exact current-parameter right inverse on the target of the joint chart. -/
theorem restartFourCurrentPhaseCoordinateInverse_right_inv
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {y : RestartFourPhaseCoefficientState}
    (hy : (q, y) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target) :
    restartFourPhaseCoordinateMap d q
        (restartFourCurrentPhaseCoordinateInverse hd q y) = y := by
  let e := restartFourPhaseCoordinateJointHomeomorph hd
  have h := e.right_inv hy
  rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at h
  have hq := congrArg Prod.fst h
  have hphase := congrArg Prod.snd h
  change (e.symm (q, y)).1 = q at hq
  change restartFourPhaseCoordinateMap d (e.symm (q, y)).1
      (e.symm (q, y)).2 = y at hphase
  rw [hq] at hphase
  exact hphase

/-- At the certified point the current inverse recovers the displayed
coefficient state. -/
@[simp]
theorem restartFourCurrentPhaseCoordinateInverse_apply_map_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentPhaseCoordinateInverse hd d.qStar
        (restartFourPhaseCoordinateMap d d.qStar
          (restartFourPhaseCoefficientBase (d.alpha d.qStar))) =
      restartFourPhaseCoefficientBase (d.alpha d.qStar) := by
  have h :=
    restartFourPhaseCoordinateJointHomeomorph_symm_apply_map_base hd
  exact congrArg Prod.snd h

/-- The current coefficient inverse is jointly analytic at the certified
intrinsic base. -/
theorem restartFourCurrentPhaseCoordinateInverse_joint_analyticAt_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)
      (restartFourPhaseCoordinateJointMap d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
  change AnalyticAt ℝ
    (Prod.snd ∘ (restartFourPhaseCoordinateJointHomeomorph hd).symm) _
  exact analyticAt_snd.comp
    (restartFourPhaseCoordinateJointHomeomorph_symm_analyticAt_base hd)

/-- Encode current intrinsic phase coordinates as normalized six-node core
weights. -/
def restartFourCurrentIntrinsicCoreChartToWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (y : RestartFourPhaseCoefficientState) : Fin 6 → ℝ :=
  restartFourPhaseCoefficientChartToWeight d q
    (restartFourCurrentPhaseCoordinateInverse hd q y)

/-- The current core encoder is jointly analytic in `(q,y)` at the certified
intrinsic base. -/
theorem restartFourCurrentIntrinsicCoreChartToWeight_joint_analyticAt_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourCurrentIntrinsicCoreChartToWeight hd qy.1 qy.2)
      (restartFourPhaseCoordinateJointMap d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
  let p := restartFourPhaseCoordinateJointMap d
    (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))
  have hq : AnalyticAt ℝ
      (fun qy : ℝ × RestartFourPhaseCoefficientState ↦ qy.1) p :=
    analyticAt_fst
  have hc : AnalyticAt ℝ
      (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2) p := by
    simpa only [p] using
      restartFourCurrentPhaseCoordinateInverse_joint_analyticAt_base hd
  have hpair : AnalyticAt ℝ
      (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        (qy.1,
          restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)) p :=
    hq.prod hc
  have hpairBase :
      (p.1, restartFourCurrentPhaseCoordinateInverse hd p.1 p.2) =
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    dsimp only [p, restartFourPhaseCoordinateJointMap]
    rw [restartFourCurrentPhaseCoordinateInverse_apply_map_base hd]
  have hcoefficient :=
    restartFourPhaseCoefficientChartToWeight_joint_analyticAt_of_certificate hd
  change AnalyticAt ℝ
    ((fun qc : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourPhaseCoefficientChartToWeight d qc.1 qc.2) ∘
      fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        (qy.1,
          restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)) p
  exact hcoefficient.comp_of_eq hpair hpairBase

/-- Insert the two external masses after encoding the current core. -/
def restartFourCurrentIntrinsicChartToWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : RestartFourState) : RestartFourWeight :=
  let core := restartFourCurrentIntrinsicCoreChartToWeight hd q
    (restartFourIntrinsicPhaseState z)
  let remaining := 1 - z 5 - z 6
  ![remaining * core 0, remaining * core 1,
    remaining * core 2, remaining * core 3,
    remaining * core 4, remaining * core 5, z 5, z 6]

/-- Decode a normalized core using the phase map at the current parameter. -/
def restartFourCurrentIntrinsicCoreWeightToChart
    (d : RestartFourAlgebraicData) (q : ℝ)
    (w : Fin 6 → ℝ) : RestartFourPhaseCoefficientState :=
  restartFourPhaseCoordinateMap d q
    (restartFourPhaseWeightToCoefficientChart d q w)

/-- Decode a full eight-node weight in the current-parameter chart. -/
def restartFourCurrentIntrinsicWeightToChart
    (d : RestartFourAlgebraicData) (q : ℝ)
    (w : RestartFourWeight) : RestartFourState :=
  restartFourIntrinsicStateOfPhaseExternal
    (restartFourCurrentIntrinsicCoreWeightToChart d q
      (restartFourIntrinsicNormalizeCoreWeight w))
    ![w 6, w 7]

/-- On the zero-external face the current chart is the core
embedding. -/
theorem restartFourCurrentIntrinsicChartToWeight_zeroExternal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {z : RestartFourState}
    (hz5 : z 5 = 0) (hz6 : z 6 = 0) :
    restartFourCurrentIntrinsicChartToWeight hd q z =
      restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q
          (restartFourCurrentPhaseCoordinateInverse hd q
            (restartFourIntrinsicPhaseState z))) := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicCoreChartToWeight,
      restartFourEmbedCoreWeight, hz5, hz6]

/-- Normalizing an encoded current-chart weight recovers its core. -/
theorem restartFourCurrentIntrinsicNormalizeCoreWeight_chartToWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {z : RestartFourState}
    (hremaining : 1 - z 5 - z 6 ≠ 0) :
    restartFourIntrinsicNormalizeCoreWeight
        (restartFourCurrentIntrinsicChartToWeight hd q z) =
      restartFourCurrentIntrinsicCoreChartToWeight hd q
        (restartFourIntrinsicPhaseState z) := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicNormalizeCoreWeight,
      restartFourCurrentIntrinsicChartToWeight] <;>
    field_simp [hremaining]

/-- Encoding and decoding are exact on the joint target and the ordinary
coefficient-chart regular locus. -/
theorem restartFourCurrentIntrinsicWeightToChart_chartToWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hcore : Function.Injective (restartFourCoreRoot d q))
    {z : RestartFourState}
    (hy : (q, restartFourIntrinsicPhaseState z) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target)
    (hremaining : 1 - z 5 - z 6 ≠ 0)
    (hAeval :
      let c := restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourIntrinsicPhaseState z)
      ∀ i : Fin 6, (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hraw :
      let c := restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourIntrinsicPhaseState z)
      (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q c.1
        (generalMonicPolynomial 4 c.2) i) ≠ 0)
    (hdet :
      let c := restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourIntrinsicPhaseState z)
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c)).det ≠ 0) :
    restartFourCurrentIntrinsicWeightToChart d q
        (restartFourCurrentIntrinsicChartToWeight hd q z) = z := by
  let y := restartFourIntrinsicPhaseState z
  let c := restartFourCurrentPhaseCoordinateInverse hd q y
  let core := restartFourCurrentIntrinsicCoreChartToWeight hd q y
  have hnormalize :
      restartFourIntrinsicNormalizeCoreWeight
          (restartFourCurrentIntrinsicChartToWeight hd q z) = core := by
    exact restartFourCurrentIntrinsicNormalizeCoreWeight_chartToWeight
      hd hremaining
  have hcoefficient :
      restartFourPhaseWeightToCoefficientChart d q core = c := by
    change restartFourPhaseWeightToCoefficientChart d q
        (restartFourPhaseCoefficientChartToWeight d q c) = c
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      hcore hAeval hraw hdet
  have hphase : restartFourCurrentIntrinsicCoreWeightToChart d q core = y := by
    change restartFourPhaseCoordinateMap d q
        (restartFourPhaseWeightToCoefficientChart d q core) = y
    rw [hcoefficient]
    exact restartFourCurrentPhaseCoordinateInverse_right_inv hd hy
  rw [restartFourCurrentIntrinsicWeightToChart, hnormalize, hphase]
  exact restartFourIntrinsicStateOfPhaseExternal_phaseState z

/-- Conditional exact fixed-sheet identity in the current-parameter
chart. -/
theorem restartFourCurrentIntrinsicExactChartReturn_fixedSheet_general
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {z : RestartFourState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hz5 : z 5 = 0) (hz6 : z 6 = 0)
    (hy : (q, restartFourIntrinsicPhaseState z) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target)
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q
      (restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourIntrinsicPhaseState z)))
    (hzero : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourCurrentPhaseCoordinateInverse hd q
          (restartFourIntrinsicPhaseState z)))).eval 0 ≠ 0)
    (hzeroNext : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseSuccessorState d q
          (restartFourCurrentPhaseCoordinateInverse hd q
            (restartFourIntrinsicPhaseState z))))).eval 0 ≠ 0) :
    restartFourExactChartReturn d q
        (restartFourCurrentIntrinsicChartToWeight hd q)
        (restartFourCurrentIntrinsicWeightToChart d q) z = z := by
  let c := restartFourCurrentPhaseCoordinateInverse hd q
    (restartFourIntrinsicPhaseState z)
  have hchart : restartFourCurrentIntrinsicChartToWeight hd q z =
      restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q c) := by
    simpa only [c] using
      restartFourCurrentIntrinsicChartToWeight_zeroExternal hd hz5 hz6
  have hreturn : restartFourSelectedSquaredWeightReturn d q
      (restartFourCurrentIntrinsicChartToWeight hd q z) =
        restartFourCurrentIntrinsicChartToWeight hd q z := by
    rw [hchart, restartFourSelectedSquaredWeightReturn_embedCoreWeight,
      hregular.squaredWeightReturn hzero hzeroNext]
  unfold restartFourExactChartReturn
  rw [hreturn]
  exact restartFourCurrentIntrinsicWeightToChart_chartToWeight
    hd hcore hy (by simp [hz5, hz6])
      hregular.first.incoming_eval_ne
      hregular.first.incoming_raw_sum_ne
      hregular.first.incoming_weight_det_ne

end

end ProofProject
