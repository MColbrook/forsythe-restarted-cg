module

public import ProofProject.RestartFourIntrinsicScalarWeightChart

@[expose] public section


/-!
# Analyticity of the intrinsic scalar chart

This module gives the local analytic interface at the certified scalar
sheet. The phase-coordinate inverse is the local inverse-function-theorem
chart, while the coefficient-to-weight map is the affine nodal identity.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- The six-core intrinsic chart is analytic at its fixed-sheet base. -/
theorem restartFourIntrinsicCoreChartToWeight_analyticAt_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0) :
    AnalyticAt ℝ
      (restartFourIntrinsicCoreChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀)
      (restartFourPhaseIntrinsicBase d q₀ a₀) := by
  let y₀ := restartFourPhaseIntrinsicBase d q₀ a₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor₀ i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor₀ hcore₀).1
  have hrawP :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ a₀ restartFourP i) ≠ 0 := by
    intro hz
    rw [restartFourPhaseCoefficientNormalizer, hz, inv_zero] at hnormalizer
    exact hC hnormalizer.symm
  have hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c₀.2).eval
        (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro i
    simpa [c₀] using hPeval i
  have hraw :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ c₀.1
          (generalMonicPolynomial 4 c₀.2) i) ≠ 0 := by
    change (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q₀ a₀
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a₀).2) i) ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact hrawP
  have hforward : AnalyticAt ℝ
      (restartFourPhaseCoefficientChartToWeight d q₀) c₀ :=
    restartFourPhaseCoefficientChartToWeight_analyticAt
      hcore₀ hAeval hraw
  have hinverse : AnalyticAt ℝ
      (restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀) y₀ := by
    exact analyticAt_restartFourPhaseCoordinateInverse_base
      hq₀ hfactor₀ hcore₀ hdetQ₀
  have hinverseBase :
      restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀ y₀ = c₀ := by
    exact restartFourPhaseCoordinateInverse_apply_base
      hq₀ hfactor₀ hcore₀ hdetQ₀
  have hforward' : AnalyticAt ℝ
      (restartFourPhaseCoefficientChartToWeight d q₀)
      (restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀ y₀) := by
    rw [hinverseBase]
    exact hforward
  change AnalyticAt ℝ
    ((restartFourPhaseCoefficientChartToWeight d q₀) ∘
      restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀) y₀
  exact hforward'.comp hinverse

/-- The raw eight-weight intrinsic chart is analytic at its fixed-sheet
base. -/
theorem restartFourIntrinsicChartToWeight_analyticAt_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0) :
    AnalyticAt ℝ
      (restartFourIntrinsicChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀)
      (restartFourIntrinsicLeadingEquilibrium d q₀ a₀) := by
  let z₀ := restartFourIntrinsicLeadingEquilibrium d q₀ a₀
  let y₀ := restartFourPhaseIntrinsicBase d q₀ a₀
  have hcoord (i : Fin 7) : AnalyticAt ℝ
      (fun z : RestartFourState ↦ z i) z₀ :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z₀
  have hphase : AnalyticAt ℝ restartFourIntrinsicPhaseState z₀ := by
    change AnalyticAt ℝ
      (fun z : RestartFourState ↦ (z 0, ![z 1, z 2, z 3, z 4])) z₀
    apply (hcoord 0).prod
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa using hcoord 1
    · simpa using hcoord 2
    · simpa using hcoord 3
    · simpa using hcoord 4
  have hphaseBase : restartFourIntrinsicPhaseState z₀ = y₀ := by
    dsimp only [z₀]
    rw [restartFourIntrinsicLeadingEquilibrium]
    exact restartFourIntrinsicPhaseState_stateOfPhaseExternal _ _
  have hcoreBase := restartFourIntrinsicCoreChartToWeight_analyticAt_base
    hq₀ hfactor₀ hcore₀ hdetQ₀
  have hcoreAt : AnalyticAt ℝ
      (restartFourIntrinsicCoreChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀)
      (restartFourIntrinsicPhaseState z₀) := by
    rw [hphaseBase]
    exact hcoreBase
  have hcore : AnalyticAt ℝ
      (fun z : RestartFourState ↦
        restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q₀
            (restartFourIntrinsicPhaseState z)) z₀ := by
    change AnalyticAt ℝ
      ((restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q₀) ∘
        restartFourIntrinsicPhaseState) z₀
    exact hcoreAt.comp hphase
  have hcoreCoord (i : Fin 6) : AnalyticAt ℝ
      (fun z : RestartFourState ↦
        restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q₀
            (restartFourIntrinsicPhaseState z) i) z₀ := by
    let proj : (Fin 6 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun z : RestartFourState ↦
        restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q₀
            (restartFourIntrinsicPhaseState z)) z₀
    exact (proj.analyticAt _).comp hcore
  have hremaining : AnalyticAt ℝ
      (fun z : RestartFourState ↦ 1 - z 5 - z 6) z₀ :=
    (analyticAt_const.sub (hcoord 5)).sub (hcoord 6)
  have hmul {f g : RestartFourState → ℝ}
      (hf : AnalyticAt ℝ f z₀) (hg : AnalyticAt ℝ g z₀) :
      AnalyticAt ℝ (fun z ↦ f z * g z) z₀ := by
    apply (hf.mul hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourIntrinsicChartToWeight] using
      hmul hremaining (hcoreCoord 0)
  · simpa [restartFourIntrinsicChartToWeight] using
      hmul hremaining (hcoreCoord 1)
  · simpa [restartFourIntrinsicChartToWeight] using
      hmul hremaining (hcoreCoord 2)
  · simpa [restartFourIntrinsicChartToWeight] using
      hmul hremaining (hcoreCoord 3)
  · simpa [restartFourIntrinsicChartToWeight] using
      hmul hremaining (hcoreCoord 4)
  · simpa [restartFourIntrinsicChartToWeight] using
      hmul hremaining (hcoreCoord 5)
  · simpa [restartFourIntrinsicChartToWeight] using hcoord 5
  · simpa [restartFourIntrinsicChartToWeight] using hcoord 6

/-- The translated scalar-coordinate chart is analytic at the certified
base state. -/
theorem restartFourIntrinsicScalarChartToWeight_analyticAt_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (halpha : d.alpha q₀ = a₀) :
    AnalyticAt ℝ
      (restartFourIntrinsicScalarChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀)
      (restartFourLeadingEquilibrium d q₀) := by
  have htranslate : AnalyticAt ℝ
      (restartFourIntrinsicScalarToRawState d q₀ q₀)
      (restartFourLeadingEquilibrium d q₀) := by
    let z₀ := restartFourLeadingEquilibrium d q₀
    have hc (i : Fin 7) : AnalyticAt ℝ
        (fun z : RestartFourState ↦ z i) z₀ :=
      (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z₀
    have hadd {f g : RestartFourState → ℝ}
        (hf : AnalyticAt ℝ f z₀) (hg : AnalyticAt ℝ g z₀) :
        AnalyticAt ℝ (fun z ↦ f z + g z) z₀ := by
      apply (hf.add hg).congr
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    have hsub {f g : RestartFourState → ℝ}
        (hf : AnalyticAt ℝ f z₀) (hg : AnalyticAt ℝ g z₀) :
        AnalyticAt ℝ (fun z ↦ f z - g z) z₀ := by
      apply (hf.sub hg).congr
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa [restartFourIntrinsicScalarToRawState] using hc 0
    · simpa [restartFourIntrinsicScalarToRawState] using hc 1
    · simpa [restartFourIntrinsicScalarToRawState] using
        hsub (hadd analyticAt_const (hc 2)) analyticAt_const
    · simpa [restartFourIntrinsicScalarToRawState] using
        hsub (hadd analyticAt_const (hc 3)) analyticAt_const
    · simpa [restartFourIntrinsicScalarToRawState] using
        hsub (hadd analyticAt_const (hc 4)) analyticAt_const
    · simpa [restartFourIntrinsicScalarToRawState] using hc 5
    · simpa [restartFourIntrinsicScalarToRawState] using hc 6
  have htranslateBase :
      restartFourIntrinsicScalarToRawState d q₀ q₀
          (restartFourLeadingEquilibrium d q₀) =
        restartFourIntrinsicLeadingEquilibrium d q₀ a₀ := by
    rw [restartFourIntrinsicScalarToRawState_equilibrium, halpha]
  have hraw := restartFourIntrinsicChartToWeight_analyticAt_base
    hq₀ hfactor₀ hcore₀ hdetQ₀
  have hraw' : AnalyticAt ℝ
      (restartFourIntrinsicChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀)
      (restartFourIntrinsicScalarToRawState d q₀ q₀
        (restartFourLeadingEquilibrium d q₀)) := by
    rw [htranslateBase]
    exact hraw
  change AnalyticAt ℝ
    ((restartFourIntrinsicChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀) ∘
      restartFourIntrinsicScalarToRawState d q₀ q₀)
      (restartFourLeadingEquilibrium d q₀)
  exact hraw'.comp htranslate

@[simp]
theorem restartFourIntrinsicNormalizeCoreWeight_embeddedWeightP
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    restartFourIntrinsicNormalizeCoreWeight
        (restartFourEmbeddedWeightP d q a) =
      restartFourWeightP d q a := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicNormalizeCoreWeight,
      restartFourEmbeddedWeightP]

/-- Core normalization is analytic at an embedded fixed-sheet weight. -/
theorem restartFourIntrinsicNormalizeCoreWeight_analyticAt_embeddedWeightP
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    AnalyticAt ℝ restartFourIntrinsicNormalizeCoreWeight
      (restartFourEmbeddedWeightP d q a) := by
  let w₀ := restartFourEmbeddedWeightP d q a
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦ w i) w₀ :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w₀
  have hremaining : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦ 1 - w 6 - w 7) w₀ :=
    (analyticAt_const.sub (hw 6)).sub (hw 7)
  have hremainingNe : 1 - w₀ 6 - w₀ 7 ≠ 0 := by
    simp [w₀, restartFourEmbeddedWeightP]
  have hdiv {f g : RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f w₀) (hg : AnalyticAt ℝ g w₀)
      (hg0 : g w₀ ≠ 0) :
      AnalyticAt ℝ (fun w ↦ f w / g w) w₀ := by
    apply (hf.div hg hg0).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℝ
    (fun w : RestartFourWeight ↦
      w (Fin.castAdd 2 i) / (1 - w 6 - w 7)) w₀
  exact hdiv (hw (Fin.castAdd 2 i)) hremaining hremainingNe

set_option maxHeartbeats 800000 in
/-- The raw factor-coordinate decoder is analytic at the fixed-sheet
`P`-phase weight. -/
theorem restartFourIntrinsicWeightToChart_analyticAt_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetP₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightP d q₀ a₀)).det ≠ 0)
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0) :
    AnalyticAt ℝ (restartFourIntrinsicWeightToChart d q₀ q₀)
      (restartFourEmbeddedWeightP d q₀ a₀) := by
  let w₀ := restartFourEmbeddedWeightP d q₀ a₀
  let wp := restartFourWeightP d q₀ a₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor₀ i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor₀ hcore₀).1
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor₀ hcore₀).2
  have hrawP :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ a₀ restartFourP i) ≠ 0 := by
    intro hz
    rw [restartFourPhaseCoefficientNormalizer, hz, inv_zero] at hnormalizer
    exact hC hnormalizer.symm
  have hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c₀.2).eval
        (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro i
    simpa [c₀] using hPeval i
  have hraw :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ c₀.1
          (generalMonicPolynomial 4 c₀.2) i) ≠ 0 := by
    change (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q₀ a₀
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a₀).2) i) ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact hrawP
  have hchartBase :
      restartFourPhaseCoefficientChartToWeight d q₀ c₀ = wp := by
    change restartFourPhaseCoefficientWeight d q₀
        (restartFourPhaseCoefficientBase a₀).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a₀).2) = wp
    rw [restartFourPhaseCoefficientBase_polynomial]
    change restartFourPhaseCoefficientWeight d q₀ a₀ restartFourP = wp
    exact hweight
  have hdetCoefficient :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourPhaseCoefficientChartToWeight d q₀ c₀)).det ≠ 0 := by
    rw [hchartBase]
    exact hdetP₀
  have hcoefficientBase :
      restartFourPhaseWeightToCoefficientChart d q₀ wp = c₀ := by
    rw [← hchartBase]
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      hcore₀ hAeval hraw hdetCoefficient
  have hdetPhaseWeight :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourPhaseCoefficientWeight d q₀ a₀ restartFourP)).det ≠ 0 := by
    rw [hweight]
    exact hdetP₀
  have hscaleEq := restartFourPhaseCoefficientWeight_recoveredScale
    hcore₀ restartFourP_isMonicOfDegree hPeval
      hdetPhaseWeight
  have hscaleP :
      degreeFourRecoveredScale (restartFourCoreRoot d q₀) wp ≠ 0 := by
    change degreeFourRecoveredScale (restartFourCoreRoot d q₀)
      (restartFourWeightP d q₀ a₀) ≠ 0
    rw [← hweight, hscaleEq, hnormalizer]
    exact hC
  have hnormalize :=
    restartFourIntrinsicNormalizeCoreWeight_analyticAt_embeddedWeightP
      d q₀ a₀
  have hnormalizeBase :
      restartFourIntrinsicNormalizeCoreWeight w₀ = wp := by
    exact restartFourIntrinsicNormalizeCoreWeight_embeddedWeightP d q₀ a₀
  have hcoefficientAnalytic : AnalyticAt ℝ
      (restartFourPhaseWeightToCoefficientChart d q₀) wp :=
    restartFourPhaseWeightToCoefficientChart_analyticAt hdetP₀ hscaleP
  have hcoefficientAnalytic' : AnalyticAt ℝ
      (restartFourPhaseWeightToCoefficientChart d q₀)
      (restartFourIntrinsicNormalizeCoreWeight w₀) := by
    rw [hnormalizeBase]
    exact hcoefficientAnalytic
  have hcoefficient : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦
        restartFourPhaseWeightToCoefficientChart d q₀
          (restartFourIntrinsicNormalizeCoreWeight w)) w₀ := by
    change AnalyticAt ℝ
      ((restartFourPhaseWeightToCoefficientChart d q₀) ∘
        restartFourIntrinsicNormalizeCoreWeight) w₀
    exact hcoefficientAnalytic'.comp hnormalize
  have hcoefficientAtBase :
      restartFourPhaseWeightToCoefficientChart d q₀
          (restartFourIntrinsicNormalizeCoreWeight w₀) = c₀ := by
    rw [hnormalizeBase]
    exact hcoefficientBase
  have hphaseMap : AnalyticAt ℝ
      (restartFourPhaseCoordinateMap d q₀) c₀ :=
    restartFourPhaseCoordinateMap_analyticAt_base
      hfactor₀ hcore₀ hdetQ₀
  have hphaseMap' : AnalyticAt ℝ
      (restartFourPhaseCoordinateMap d q₀)
      (restartFourPhaseWeightToCoefficientChart d q₀
        (restartFourIntrinsicNormalizeCoreWeight w₀)) := by
    rw [hcoefficientAtBase]
    exact hphaseMap
  have hphase : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦
        restartFourIntrinsicCoreWeightToChart d q₀ q₀
          (restartFourIntrinsicNormalizeCoreWeight w)) w₀ := by
    change AnalyticAt ℝ
      ((restartFourPhaseCoordinateMap d q₀) ∘
        (fun w : RestartFourWeight ↦
          restartFourPhaseWeightToCoefficientChart d q₀
            (restartFourIntrinsicNormalizeCoreWeight w))) w₀
    exact hphaseMap'.comp
      (f := fun w : RestartFourWeight ↦
        restartFourPhaseWeightToCoefficientChart d q₀
          (restartFourIntrinsicNormalizeCoreWeight w)) hcoefficient
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦ w i) w₀ :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w₀
  have hphaseFst : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ q₀
          (restartFourIntrinsicNormalizeCoreWeight w)).1) w₀ := by
    change AnalyticAt ℝ
      (Prod.fst ∘ fun w : RestartFourWeight ↦
        restartFourIntrinsicCoreWeightToChart d q₀ q₀
          (restartFourIntrinsicNormalizeCoreWeight w)) w₀
    exact analyticAt_fst.comp hphase
  have hphaseSnd : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ q₀
          (restartFourIntrinsicNormalizeCoreWeight w)).2) w₀ := by
    change AnalyticAt ℝ
      (Prod.snd ∘ fun w : RestartFourWeight ↦
        restartFourIntrinsicCoreWeightToChart d q₀ q₀
          (restartFourIntrinsicNormalizeCoreWeight w)) w₀
    exact analyticAt_snd.comp hphase
  have hphaseSndCoord (j : Fin 4) : AnalyticAt ℝ
      (fun w : RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ q₀
          (restartFourIntrinsicNormalizeCoreWeight w)).2 j) w₀ := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (proj ∘ fun w : RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ q₀
          (restartFourIntrinsicNormalizeCoreWeight w)).2) w₀
    exact (proj.analyticAt _).comp hphaseSnd
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hphaseFst
  · simpa [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hphaseSndCoord 0
  · simpa [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hphaseSndCoord 1
  · simpa [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hphaseSndCoord 2
  · simpa [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hphaseSndCoord 3
  · simpa [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hw 6
  · simpa [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hw 7

/-- The raw decoder sends the embedded `P` weight to the intrinsic
fixed-sheet base. -/
theorem restartFourIntrinsicWeightToChart_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetP₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightP d q₀ a₀)).det ≠ 0)
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0) :
    restartFourIntrinsicWeightToChart d q₀ q₀
        (restartFourEmbeddedWeightP d q₀ a₀) =
      restartFourIntrinsicLeadingEquilibrium d q₀ a₀ := by
  let z₀ := restartFourIntrinsicLeadingEquilibrium d q₀ a₀
  have hphase : restartFourIntrinsicPhaseState z₀ =
      restartFourPhaseIntrinsicBase d q₀ a₀ := by
    dsimp only [z₀]
    rw [restartFourIntrinsicLeadingEquilibrium]
    exact restartFourIntrinsicPhaseState_stateOfPhaseExternal _ _
  have hy : restartFourIntrinsicPhaseState z₀ ∈
      (restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).target := by
    rw [hphase]
    exact restartFourPhaseIntrinsicBase_mem_coordinateHomeomorph_target
      hq₀ hfactor₀ hcore₀ hdetQ₀
  have hremaining : 1 - z₀ 5 - z₀ 6 ≠ 0 := by
    simp [z₀, restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal]
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor₀ i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor₀ hcore₀).1
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor₀ hcore₀).2
  have hrawP :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ a₀ restartFourP i) ≠ 0 := by
    intro hz
    rw [restartFourPhaseCoefficientNormalizer, hz, inv_zero] at hnormalizer
    exact hC hnormalizer.symm
  have hAeval :
      let c := restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState z₀)
      ∀ i : Fin 6,
        (generalMonicPolynomial 4 c.2).eval
          (restartFourCoreRoot d q₀ i) ≠ 0 := by
    dsimp
    rw [hphase, restartFourPhaseCoordinateInverse_apply_base
      hq₀ hfactor₀ hcore₀ hdetQ₀]
    intro i
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact hPeval i
  have hraw :
      let c := restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState z₀)
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ c.1
          (generalMonicPolynomial 4 c.2) i) ≠ 0 := by
    dsimp
    rw [hphase, restartFourPhaseCoordinateInverse_apply_base
      hq₀ hfactor₀ hcore₀ hdetQ₀,
      restartFourPhaseCoefficientBase_polynomial]
    change (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q₀ a₀ restartFourP i) ≠ 0
    exact hrawP
  have hdet :
      let c := restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState z₀)
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourPhaseCoefficientChartToWeight d q₀ c)).det ≠ 0 := by
    dsimp
    rw [hphase, restartFourPhaseCoordinateInverse_apply_base
      hq₀ hfactor₀ hcore₀ hdetQ₀]
    change (finiteMomentGram 4 (restartFourCoreRoot d q₀)
      (restartFourPhaseCoefficientWeight d q₀
        (restartFourPhaseCoefficientBase a₀).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a₀).2))).det ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial]
    change (finiteMomentGram 4 (restartFourCoreRoot d q₀)
      (restartFourPhaseCoefficientWeight d q₀ a₀ restartFourP)).det ≠ 0
    rw [hweight]
    exact hdetP₀
  have hinverse := restartFourIntrinsicWeightToChart_chartToWeight
    hq₀ hfactor₀ hcore₀ hdetQ₀ hcore₀ hy hremaining
      hAeval hraw hdet
  rw [show restartFourIntrinsicChartToWeight
      hq₀ hfactor₀ hcore₀ hdetQ₀ q₀ z₀ =
        restartFourEmbeddedWeightP d q₀ a₀ by
      simpa only [z₀] using restartFourIntrinsicChartToWeight_base
        hq₀ hfactor₀ hcore₀ hdetQ₀] at hinverse
  exact hinverse

/-- The scalar-coordinate decoder is analytic at the embedded fixed-sheet
weight and has the certified leading equilibrium as its base value. -/
theorem restartFourIntrinsicScalarWeightToChart_analyticAt_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetP₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightP d q₀ a₀)).det ≠ 0)
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (halpha : d.alpha q₀ = a₀) :
    AnalyticAt ℝ (restartFourIntrinsicScalarWeightToChart d q₀ q₀)
      (restartFourEmbeddedWeightP d q₀ a₀) := by
  let w₀ := restartFourEmbeddedWeightP d q₀ a₀
  let zraw := restartFourIntrinsicLeadingEquilibrium d q₀ a₀
  have hraw := restartFourIntrinsicWeightToChart_analyticAt_base
    hq₀ hfactor₀ hcore₀ hdetP₀ hdetQ₀
  have hrawBase : restartFourIntrinsicWeightToChart d q₀ q₀ w₀ = zraw :=
    restartFourIntrinsicWeightToChart_base
      hq₀ hfactor₀ hcore₀ hdetP₀ hdetQ₀
  have htranslate : AnalyticAt ℝ
      (restartFourIntrinsicRawToScalarState d q₀ q₀) zraw := by
    let z₀ := zraw
    have hc (i : Fin 7) : AnalyticAt ℝ
        (fun z : RestartFourState ↦ z i) z₀ :=
      (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z₀
    have hadd {f g : RestartFourState → ℝ}
        (hf : AnalyticAt ℝ f z₀) (hg : AnalyticAt ℝ g z₀) :
        AnalyticAt ℝ (fun z ↦ f z + g z) z₀ := by
      apply (hf.add hg).congr
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    have hsub {f g : RestartFourState → ℝ}
        (hf : AnalyticAt ℝ f z₀) (hg : AnalyticAt ℝ g z₀) :
        AnalyticAt ℝ (fun z ↦ f z - g z) z₀ := by
      apply (hf.sub hg).congr
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa [restartFourIntrinsicRawToScalarState] using hc 0
    · simpa [restartFourIntrinsicRawToScalarState] using hc 1
    · simpa [restartFourIntrinsicRawToScalarState] using
        hsub (hadd analyticAt_const (hc 2)) analyticAt_const
    · simpa [restartFourIntrinsicRawToScalarState] using
        hsub (hadd analyticAt_const (hc 3)) analyticAt_const
    · simpa [restartFourIntrinsicRawToScalarState] using
        hsub (hadd analyticAt_const (hc 4)) analyticAt_const
    · simpa [restartFourIntrinsicRawToScalarState] using hc 5
    · simpa [restartFourIntrinsicRawToScalarState] using hc 6
  have htranslate' : AnalyticAt ℝ
      (restartFourIntrinsicRawToScalarState d q₀ q₀)
      (restartFourIntrinsicWeightToChart d q₀ q₀ w₀) := by
    rw [hrawBase]
    exact htranslate
  change AnalyticAt ℝ
    ((restartFourIntrinsicRawToScalarState d q₀ q₀) ∘
      restartFourIntrinsicWeightToChart d q₀ q₀) w₀
  exact htranslate'.comp hraw

/-- The scalar decoder takes the embedded base weight to the certified
leading equilibrium. -/
theorem restartFourIntrinsicScalarWeightToChart_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetP₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightP d q₀ a₀)).det ≠ 0)
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (halpha : d.alpha q₀ = a₀) :
    restartFourIntrinsicScalarWeightToChart d q₀ q₀
        (restartFourEmbeddedWeightP d q₀ a₀) =
      restartFourLeadingEquilibrium d q₀ := by
  rw [restartFourIntrinsicScalarWeightToChart,
    restartFourIntrinsicWeightToChart_base
      hq₀ hfactor₀ hcore₀ hdetP₀ hdetQ₀]
  have heq := restartFourIntrinsicScalarToRawState_equilibrium d q₀ q₀
  rw [halpha] at heq
  rw [← heq]
  exact restartFourIntrinsicRawToScalarState_scalarToRawState
    d q₀ q₀ (restartFourLeadingEquilibrium d q₀)

end

end ProofProject
