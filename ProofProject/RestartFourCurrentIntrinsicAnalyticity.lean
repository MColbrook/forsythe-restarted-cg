module

public import ProofProject.RestartFourCurrentIntrinsicScalarChart
public import ProofProject.RestartFourIntrinsicScalarJointDecoder

@[expose] public section


/-!
# Analyticity of the current-parameter intrinsic chart

This file supplies the analytic germs needed to differentiate the
chart. Both the encoder and decoder use the phase coordinates at the
current spectral parameter.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- Each removed minus-sheet root is analytic at the certified parameter. -/
theorem restartFourRemovedRoot_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (i : Fin 2) :
    AnalyticAt ℝ (fun q ↦ restartFourRemovedRoot d q i) d.qStar := by
  let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (restartFourRemovedIndex i)
  change AnalyticAt ℝ (proj ∘ d.minusRoots) d.qStar
  exact (proj.analyticAt _).comp
    (hd.1 d.qStar hd.2.2.2.2.2.2.1)

/-- Every coefficient of the moving quadratic `H_q` is analytic. -/
theorem restartFourH_coeff_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (n : ℕ) :
    AnalyticAt ℝ (fun q ↦ (restartFourH d q).coeff n) d.qStar := by
  change AnalyticAt ℝ
    (fun q ↦ (∏ i : Fin 2,
      (X - C (restartFourRemovedRoot d q i) : ℝ[X])).coeff n) d.qStar
  exact analyticAt_coeff_prod_X_sub_C
    (restartFourRemovedRoot_analyticAt_of_certificate hd) n

/-- The image of the certified coefficient point is the moving intrinsic
factor base. -/
theorem restartFourPhaseCoordinateJointMap_base_eq_intrinsicBase
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourPhaseCoordinateJointMap d
        (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) =
      (d.qStar,
        restartFourPhaseIntrinsicBase d d.qStar (d.alpha d.qStar)) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 d.qStar hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetQ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  apply Prod.ext
  · rfl
  · change restartFourPhaseCoordinateMap d d.qStar
        (restartFourPhaseCoefficientBase (d.alpha d.qStar)) = _
    simpa [restartFourPhaseIntrinsicBase] using
      restartFourPhaseCoordinateMap_base hdata.2.2.1 hcore hdetQ

/-- At the moving intrinsic base, the current inverse is the `P`-coefficient state. -/
@[simp]
theorem restartFourCurrentPhaseCoordinateInverse_apply_intrinsicBase
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentPhaseCoordinateInverse hd d.qStar
        (restartFourPhaseIntrinsicBase d d.qStar (d.alpha d.qStar)) =
      restartFourPhaseCoefficientBase (d.alpha d.qStar) := by
  have h := restartFourCurrentPhaseCoordinateInverse_apply_map_base hd
  have hmap := congrArg Prod.snd
    (restartFourPhaseCoordinateJointMap_base_eq_intrinsicBase hd)
  change restartFourPhaseCoordinateMap d d.qStar
      (restartFourPhaseCoefficientBase (d.alpha d.qStar)) =
        restartFourPhaseIntrinsicBase d d.qStar (d.alpha d.qStar) at hmap
  rw [hmap] at h
  exact h

/-- The scalar encoder sends the certified equilibrium to the
embedded `P` phase. -/
theorem restartFourCurrentIntrinsicScalarChartToWeight_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentIntrinsicScalarChartToWeight hd d.qStar
        (restartFourLeadingEquilibrium d d.qStar) =
      restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 d.qStar hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := d.alpha d.qStar) hdata.2.2.1 hcore).2
  have hraw := restartFourCurrentIntrinsicScalarToRawState_equilibrium
    d d.qStar
  have hphase : restartFourIntrinsicPhaseState
      (restartFourIntrinsicLeadingEquilibrium d d.qStar
        (d.alpha d.qStar)) =
        restartFourPhaseIntrinsicBase d d.qStar (d.alpha d.qStar) := by
    rw [restartFourIntrinsicLeadingEquilibrium]
    exact restartFourIntrinsicPhaseState_stateOfPhaseExternal _ _
  have hchart : restartFourPhaseCoefficientChartToWeight d d.qStar
      (restartFourPhaseCoefficientBase (d.alpha d.qStar)) =
        restartFourWeightP d d.qStar (d.alpha d.qStar) := by
    change restartFourPhaseCoefficientWeight d d.qStar
      (restartFourPhaseCoefficientBase (d.alpha d.qStar)).1
      (generalMonicPolynomial 4
        (restartFourPhaseCoefficientBase (d.alpha d.qStar)).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact hweight
  change restartFourCurrentIntrinsicChartToWeight hd d.qStar
      (restartFourCurrentIntrinsicScalarToRawState d d.qStar
        (restartFourLeadingEquilibrium d d.qStar)) = _
  rw [hraw]
  rw [restartFourCurrentIntrinsicChartToWeight_zeroExternal hd
      (by simp [restartFourIntrinsicLeadingEquilibrium,
        restartFourIntrinsicStateOfPhaseExternal])
      (by simp [restartFourIntrinsicLeadingEquilibrium,
        restartFourIntrinsicStateOfPhaseExternal])]
  rw [hphase, restartFourCurrentPhaseCoordinateInverse_apply_intrinsicBase hd,
    hchart]
  rfl

set_option maxHeartbeats 1200000 in
/-- The scalar encoder is jointly analytic at the certified
parameter/equilibrium. -/
theorem restartFourCurrentIntrinsicScalarChartToWeight_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let z₀ := restartFourLeadingEquilibrium d d.qStar
  let p : RestartFourParameterState := (d.qStar, z₀)
  have hq : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦ qz.1) p := analyticAt_fst
  have hz (i : Fin 7) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦ qz.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hB (j : Fin 3) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCriticalB d qz.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qz : RestartFourParameterState ↦ qz.1) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qz : RestartFourParameterState ↦ qz.1) hq
  have hH (n : ℕ) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        (restartFourH d qz.1).coeff n) p := by
    change AnalyticAt ℝ
      ((fun q ↦ (restartFourH d q).coeff n) ∘
        fun qz : RestartFourParameterState ↦ qz.1) p
    exact (restartFourH_coeff_analyticAt_of_certificate hd n).comp
      (f := fun qz : RestartFourParameterState ↦ qz.1) hq
  have hy : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourIntrinsicPhaseState
          (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2)) p := by
    change AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        (qz.2 0,
          ![qz.2 1,
            restartFourC + qz.2 2 - restartFourCriticalB d qz.1 0,
            (restartFourH d qz.1).coeff 0 + qz.2 3 -
              restartFourCriticalB d qz.1 1,
            (restartFourH d qz.1).coeff 1 + qz.2 4 -
              restartFourCriticalB d qz.1 2])) p
    apply (hz 0).prod
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa using hz 1
    · exact (analyticAt_const.add (hz 2)).sub (hB 0)
    · exact ((hH 0).add (hz 3)).sub (hB 1)
    · exact ((hH 1).add (hz 4)).sub (hB 2)
  have hqy : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        (qz.1, restartFourIntrinsicPhaseState
          (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2))) p :=
    hq.prod hy
  have hqyBase :
      (p.1, restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d p.1 p.2)) =
      restartFourPhaseCoordinateJointMap d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    rw [show p.1 = d.qStar by rfl, show p.2 = z₀ by rfl,
      restartFourCurrentIntrinsicScalarToRawState_equilibrium]
    rw [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicPhaseState_stateOfPhaseExternal]
    exact (restartFourPhaseCoordinateJointMap_base_eq_intrinsicBase hd).symm
  have hcore : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCurrentIntrinsicCoreChartToWeight hd qz.1
          (restartFourIntrinsicPhaseState
            (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2))) p := by
    exact
      (restartFourCurrentIntrinsicCoreChartToWeight_joint_analyticAt_base hd).comp_of_eq
        hqy hqyBase
  have hcoreCoord (i : Fin 6) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCurrentIntrinsicCoreChartToWeight hd qz.1
          (restartFourIntrinsicPhaseState
            (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2)) i) p := by
    let proj : (Fin 6 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qz : RestartFourParameterState ↦
        restartFourCurrentIntrinsicCoreChartToWeight hd qz.1
          (restartFourIntrinsicPhaseState
            (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2))) p
    exact (proj.analyticAt _).comp hcore
  have hremaining : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦ 1 - qz.2 5 - qz.2 6) p :=
    (analyticAt_const.sub (hz 5)).sub (hz 6)
  have hmul {f g : RestartFourParameterState → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun qz ↦ f qz * g qz) p := by
    apply (hf.mul hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using
      hmul hremaining (hcoreCoord 0)
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using
      hmul hremaining (hcoreCoord 1)
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using
      hmul hremaining (hcoreCoord 2)
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using
      hmul hremaining (hcoreCoord 3)
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using
      hmul hremaining (hcoreCoord 4)
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using
      hmul hremaining (hcoreCoord 5)
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using hz 5
  · simpa [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicScalarToRawState] using hz 6

set_option maxHeartbeats 1200000 in
/-- The scalar decoder is jointly analytic in the current
parameter and returned weight at the certified `P` phase. -/
theorem restartFourCurrentIntrinsicScalarWeightToChart_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCurrentIntrinsicScalarWeightToChart d qw.1 qw.2)
      (d.qStar,
        restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let wp := restartFourWeightP d q₀ a₀
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  let p : ℝ × RestartFourWeight := (q₀, wP)
  have hq : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ qw.1) p := analyticAt_fst
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ qw.2 i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hnormalize : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicNormalizeCoreWeight qw.2) p := by
    change AnalyticAt ℝ
      (restartFourIntrinsicNormalizeCoreWeight ∘ Prod.snd) p
    have hsnd : AnalyticAt ℝ
        (fun qw : ℝ × RestartFourWeight ↦ qw.2) p := analyticAt_snd
    apply (restartFourIntrinsicNormalizeCoreWeight_analyticAt_embeddedWeightP
      d q₀ a₀).comp_of_eq hsnd
    rfl
  have hnormalizeBase :
      restartFourIntrinsicNormalizeCoreWeight p.2 = wp := by
    dsimp only [p, wP, wp]
    exact restartFourIntrinsicNormalizeCoreWeight_embeddedWeightP d q₀ a₀
  have hqw : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (qw.1, restartFourIntrinsicNormalizeCoreWeight qw.2)) p :=
    hq.prod hnormalize
  have hcoefficient : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourPhaseWeightToCoefficientChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)) p := by
    exact
      (restartFourPhaseWeightToCoefficientChart_joint_analyticAt_of_certificate
        hd).comp_of_eq hqw (by
          apply Prod.ext
          · rfl
          · exact hnormalizeBase)
  have hcoefficientBase :
      restartFourPhaseWeightToCoefficientChart d p.1
          (restartFourIntrinsicNormalizeCoreWeight p.2) = c₀ := by
    rw [hnormalizeBase]
    dsimp only [p, q₀, wp, c₀, a₀]
    exact restartFourPhaseWeightToCoefficientChart_weightP_of_certificate hd
  have hqc : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (qw.1, restartFourPhaseWeightToCoefficientChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2))) p :=
    hq.prod hcoefficient
  have hphaseJoint : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourPhaseCoordinateJointMap d
          (qw.1, restartFourPhaseWeightToCoefficientChart d qw.1
            (restartFourIntrinsicNormalizeCoreWeight qw.2))) p := by
    exact (restartFourPhaseCoordinateJointMap_analyticAt hd).comp_of_eq
      hqc (by
        apply Prod.ext
        · rfl
        · exact hcoefficientBase)
  have hphase : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCurrentIntrinsicCoreWeightToChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)) p := by
    change AnalyticAt ℝ
      (Prod.snd ∘ fun qw : ℝ × RestartFourWeight ↦
        restartFourPhaseCoordinateJointMap d
          (qw.1, restartFourPhaseWeightToCoefficientChart d qw.1
            (restartFourIntrinsicNormalizeCoreWeight qw.2))) p
    exact analyticAt_snd.comp hphaseJoint
  have hphaseFst : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourCurrentIntrinsicCoreWeightToChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).1) p :=
    analyticAt_fst.comp hphase
  have hphaseSnd : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourCurrentIntrinsicCoreWeightToChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).2) p :=
    analyticAt_snd.comp hphase
  have hphaseCoord (j : Fin 4) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourCurrentIntrinsicCoreWeightToChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).2 j) p := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (proj ∘ fun qw : ℝ × RestartFourWeight ↦
        (restartFourCurrentIntrinsicCoreWeightToChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).2) p
    exact (proj.analyticAt _).comp hphaseSnd
  have hraw : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCurrentIntrinsicWeightToChart d qw.1 qw.2) p := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa [restartFourCurrentIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseFst
    · simpa [restartFourCurrentIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 0
    · simpa [restartFourCurrentIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 1
    · simpa [restartFourCurrentIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 2
    · simpa [restartFourCurrentIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 3
    · simpa [restartFourCurrentIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hw 6
    · simpa [restartFourCurrentIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hw 7
  have hrawCoord (i : Fin 7) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCurrentIntrinsicWeightToChart d qw.1 qw.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qw : ℝ × RestartFourWeight ↦
        restartFourCurrentIntrinsicWeightToChart d qw.1 qw.2) p
    exact (proj.analyticAt _).comp hraw
  have hB (j : Fin 3) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCriticalB d qw.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qw : ℝ × RestartFourWeight ↦ qw.1) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qw : ℝ × RestartFourWeight ↦ qw.1) hq
  have hH (n : ℕ) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourH d qw.1).coeff n) p := by
    change AnalyticAt ℝ
      ((fun q ↦ (restartFourH d q).coeff n) ∘
        fun qw : ℝ × RestartFourWeight ↦ qw.1) p
    exact (restartFourH_coeff_analyticAt_of_certificate hd n).comp
      (f := fun qw : ℝ × RestartFourWeight ↦ qw.1) hq
  have hadd {f g : ℝ × RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x + g x) p := by
    apply (hf.add hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hsub {f g : ℝ × RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x - g x) p := by
    apply (hf.sub hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  change AnalyticAt ℝ
    (fun qw : ℝ × RestartFourWeight ↦
      restartFourCurrentIntrinsicScalarWeightToChart d qw.1 qw.2) p
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState] using hrawCoord 0
  · simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState] using hrawCoord 1
  · simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState] using
      hsub (hadd (hB 0) (hrawCoord 2)) analyticAt_const
  · simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState] using
      hsub (hadd (hB 1) (hrawCoord 3)) (hH 0)
  · simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState] using
      hsub (hadd (hB 2) (hrawCoord 4)) (hH 1)
  · simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState] using hrawCoord 5
  · simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState] using hrawCoord 6

end

end ProofProject
