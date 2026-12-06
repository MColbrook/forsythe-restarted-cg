module

public import ProofProject.RestartFourIntrinsicCoefficientJointAnalyticity

@[expose] public section


/-!
# Joint analyticity of the full intrinsic scalar weight chart

The phase-coordinate inverse remains fixed at `q₀`. The current parameter
enters only through the coefficient weight formula and the affine
translation from scalar `B` coordinates to raw `(C,H₀,H₁)` coordinates.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- Every critical fixed-sheet coordinate is analytic along the certified
parameter branch. -/
theorem restartFourCriticalB_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (j : Fin 3) :
    AnalyticAt ℝ (fun q ↦ restartFourCriticalB d q j) d.qStar := by
  have heq := restartFourLeadingEquilibrium_analyticAt hd
  have hcoord (i : Fin 7) : AnalyticAt ℝ
      (fun q ↦ restartFourLeadingEquilibrium d q i) d.qStar := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ restartFourLeadingEquilibrium d) d.qStar
    exact (proj.analyticAt _).comp heq
  fin_cases j
  · simpa [restartFourLeadingEquilibrium] using hcoord 2
  · simpa [restartFourLeadingEquilibrium] using hcoord 3
  · simpa [restartFourLeadingEquilibrium] using hcoord 4

/-- Generic composition theorem for the parameter-dependent full chart. -/
theorem restartFourIntrinsicScalarChartToWeight_joint_analyticAt
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (halpha : d.alpha q₀ = a₀)
    (hB : ∀ j : Fin 3,
      AnalyticAt ℝ (fun q ↦ restartFourCriticalB d q j) q₀)
    (hcoefficient : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)
      (q₀, restartFourPhaseCoefficientBase a₀)) :
    AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ qz.1 qz.2)
      (q₀, restartFourLeadingEquilibrium d q₀) := by
  let z₀ := restartFourLeadingEquilibrium d q₀
  let y₀ := restartFourPhaseIntrinsicBase d q₀ a₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  let p : RestartFourParameterState := (q₀, z₀)
  have hq : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦ qz.1) p := analyticAt_fst
  have hz (i : Fin 7) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦ qz.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hBc (j : Fin 3) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCriticalB d qz.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qz : RestartFourParameterState ↦ qz.1) p
    exact (hB j).comp (f := fun qz : RestartFourParameterState ↦ qz.1) hq
  have hadd {f g : RestartFourParameterState → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun qz ↦ f qz + g qz) p := by
    apply (hf.add hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hsub {f g : RestartFourParameterState → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun qz ↦ f qz - g qz) p := by
    apply (hf.sub hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hy : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourIntrinsicPhaseState
          (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2)) p := by
    change AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        (qz.2 0,
          ![qz.2 1,
            restartFourC + qz.2 2 - restartFourCriticalB d qz.1 0,
            (restartFourH d q₀).coeff 0 + qz.2 3 -
              restartFourCriticalB d qz.1 1,
            (restartFourH d q₀).coeff 1 + qz.2 4 -
              restartFourCriticalB d qz.1 2])) p
    apply (hz 0).prod
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa using hz 1
    · exact hsub (hadd analyticAt_const (hz 2)) (hBc 0)
    · exact hsub (hadd analyticAt_const (hz 3)) (hBc 1)
    · exact hsub (hadd analyticAt_const (hz 4)) (hBc 2)
  have hyBase :
      restartFourIntrinsicPhaseState
          (restartFourIntrinsicScalarToRawState d q₀ p.1 p.2) = y₀ := by
    dsimp only [p, z₀, y₀]
    rw [restartFourIntrinsicScalarToRawState_equilibrium, halpha]
    rw [restartFourIntrinsicLeadingEquilibrium]
    exact restartFourIntrinsicPhaseState_stateOfPhaseExternal _ _
  have hinverseBase :
      restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀ y₀ = c₀ :=
    restartFourPhaseCoordinateInverse_apply_base
      hq₀ hfactor₀ hcore₀ hdetQ₀
  have hinverseAnalytic : AnalyticAt ℝ
      (restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀) y₀ :=
    analyticAt_restartFourPhaseCoordinateInverse_base
      hq₀ hfactor₀ hcore₀ hdetQ₀
  have hinverseAt : AnalyticAt ℝ
      (restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀)
      (restartFourIntrinsicPhaseState
        (restartFourIntrinsicScalarToRawState d q₀ p.1 p.2)) := by
    rw [hyBase]
    exact hinverseAnalytic
  have hc : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2))) p := by
    change AnalyticAt ℝ
      ((restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀) ∘
        (fun qz : RestartFourParameterState ↦
          restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2))) p
    exact hinverseAt.comp
      (f := fun qz : RestartFourParameterState ↦
        restartFourIntrinsicPhaseState
          (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2)) hy
  have hqc : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        (qz.1,
          restartFourPhaseCoordinateInverse
            hq₀ hfactor₀ hcore₀ hdetQ₀
            (restartFourIntrinsicPhaseState
              (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2)))) p :=
    hq.prod hc
  have hqcBase :
      (p.1,
        restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ p.1 p.2))) =
        (q₀, c₀) := by
    rw [hyBase, hinverseBase]
  have hcoefficientAt : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)
      (p.1,
        restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ p.1 p.2))) := by
    rw [hqcBase]
    exact hcoefficient
  have hcore : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ qz.1
          (restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2))) p := by
    change AnalyticAt ℝ
      ((fun qc : ℝ × RestartFourPhaseCoefficientState ↦
          restartFourPhaseCoefficientChartToWeight d qc.1 qc.2) ∘
        (fun qz : RestartFourParameterState ↦
          (qz.1,
            restartFourPhaseCoordinateInverse
              hq₀ hfactor₀ hcore₀ hdetQ₀
              (restartFourIntrinsicPhaseState
                (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2))))) p
    exact hcoefficientAt.comp
      (f := fun qz : RestartFourParameterState ↦
        (qz.1,
          restartFourPhaseCoordinateInverse
            hq₀ hfactor₀ hcore₀ hdetQ₀
            (restartFourIntrinsicPhaseState
              (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2)))) hqc
  have hcoreCoord (i : Fin 6) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ qz.1
          (restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2)) i) p := by
    let proj : (Fin 6 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qz : RestartFourParameterState ↦
        restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ qz.1
          (restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ qz.1 qz.2))) p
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
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using
        hmul hremaining (hcoreCoord 0)
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using
        hmul hremaining (hcoreCoord 1)
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using
        hmul hremaining (hcoreCoord 2)
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using
        hmul hremaining (hcoreCoord 3)
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using
        hmul hremaining (hcoreCoord 4)
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using
        hmul hremaining (hcoreCoord 5)
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using hz 5
  · simpa [restartFourIntrinsicScalarChartToWeight,
      restartFourIntrinsicChartToWeight,
      restartFourIntrinsicScalarToRawState] using hz 6

/-- Certificate-specialized joint analyticity of the full chart. -/
theorem restartFourIntrinsicScalarChartToWeight_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    let q₀ := d.qStar
    let a₀ := d.alpha q₀
    let hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
    let hdata := hd.2.2.2.2.2.1 q₀ hq₀
    let hfactor₀ := hdata.2.2.1
    let hcoreIndex : StrictMono restartFourCoreIndex := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i <;> decide
    let hcore₀ : Function.Injective (restartFourCoreRoot d q₀) :=
      (hdata.1.1.comp hcoreIndex).injective
    let hdetQ₀ :=
      restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
    AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ qz.1 qz.2)
      (q₀, restartFourLeadingEquilibrium d q₀) := by
  dsimp only
  let hq₀ : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  let hdata := hd.2.2.2.2.2.1 d.qStar hq₀
  let hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  let hcore₀ : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hdata.1.1.comp hcoreIndex).injective
  let hfactor₀ := hdata.2.2.1
  let hdetQ₀ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  exact restartFourIntrinsicScalarChartToWeight_joint_analyticAt
    hq₀ hfactor₀ hcore₀ hdetQ₀ rfl
    (restartFourCriticalB_analyticAt_of_certificate hd)
    (restartFourPhaseCoefficientChartToWeight_joint_analyticAt_of_certificate hd)

end

end ProofProject
