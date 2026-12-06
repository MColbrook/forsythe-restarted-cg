module

public import ProofProject.TwoRestartCurrentIntrinsicAnalyticity
public import ProofProject.TwoRestartCoefficientDecoderJointAnalyticity
public import ProofProject.SpectralCriticalOrientation

@[expose] public section


/-!
# Analyticity of the current intrinsic weight decoder

The decoder is analyzed at the embedded positive `P` sheet. This is
the output sheet of the exact two-block squared-weight return, and hence the
point needed to compose the full physical return.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Normalizing the core block of the embedded `P` sheet recovers the
positive core phase weight. -/
@[simp] theorem twoRestartCurrentNormalizeCoreWeight_embeddedPhaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartCurrentNormalizeCoreWeight
        (twoRestartEmbeddedPhasePWeight source) =
      twoRestartPhasePWeight source source.parameter
        (source.germ.recovery source.parameter) := by
  unfold twoRestartCurrentNormalizeCoreWeight
  rw [twoRestartEmbeddedPhasePWeight_uncast]
  funext i
  simp [twoRestartCurrentNormalizeUncastCoreWeight,
    SpectralElevatableHopfConfiguration.coreFaceWeight,
    twoRestartUncastCoreWeight,
    twoRestartUncastExternalWeight, appendZeroWeight]

/-- Decoding the normalized core of the embedded `P` sheet recovers the
raw intrinsic fixed-sheet coordinates. -/
@[simp] theorem twoRestartCurrentIntrinsicCoreWeightToChart_phaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartCurrentIntrinsicCoreWeightToChart source source.parameter
        (twoRestartPhasePWeight source source.parameter
          (source.germ.recovery source.parameter)) =
      twoRestartPhaseIntrinsicBase source source.parameter
        (source.germ.recovery source.parameter) := by
  let a₀ := source.germ.recovery source.parameter
  let c₀ := twoRestartPhaseCoefficientBase source source.parameter a₀
  have hweight :
      twoRestartPhaseCoefficientChartToWeight source source.parameter c₀ =
        twoRestartPhasePWeight source source.parameter a₀ :=
    twoRestartPhaseCoefficientChartToWeight_base
      source source.parameter_mem a₀
  change twoRestartPhaseCoordinateMap source source.parameter
      (twoRestartPhaseWeightToCoefficientChart source source.parameter
        (twoRestartPhasePWeight source source.parameter a₀)) = _
  rw [← hweight]
  rw [twoRestartPhaseWeightToCoefficientChart_base]
  exact twoRestartPhaseCoordinateMap_base source source.parameter_mem a₀
    (twoRestartPhasePartner_base_det_ne_zero source)

/-- The current intrinsic decoder sends the embedded `P` sheet back to the
retained scalar equilibrium. -/
@[simp] theorem twoRestartCurrentIntrinsicWeightToChart_phaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartCurrentIntrinsicWeightToChart source source.parameter
        (twoRestartEmbeddedPhasePWeight source) =
      source.germ.equilibrium source.restart_ge_two source.parameter := by
  unfold twoRestartCurrentIntrinsicWeightToChart
  rw [twoRestartEmbeddedPhasePWeight_uncast]
  unfold twoRestartCurrentIntrinsicUncastWeightToChart
  rw [show twoRestartCurrentNormalizeUncastCoreWeight
      (source.coreFaceWeight
        (twoRestartPhasePWeight source source.parameter
          (source.germ.recovery source.parameter))) =
      twoRestartPhasePWeight source source.parameter
        (source.germ.recovery source.parameter) by
    funext i
    simp [twoRestartCurrentNormalizeUncastCoreWeight,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      twoRestartUncastCoreWeight,
      twoRestartUncastExternalWeight, appendZeroWeight]]
  rw [twoRestartCurrentIntrinsicCoreWeightToChart_phaseP]
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartCurrentRawPhaseToScalar,
      twoRestartPhaseIntrinsicBase,
      ScalarHopfLeadingGerm.equilibrium]
  · simp [twoRestartCurrentRawPhaseToScalar,
      twoRestartPhaseIntrinsicBase,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight,
      ScalarHopfLeadingGerm.equilibrium]
  · funext j
    simp [twoRestartCurrentRawPhaseToScalar,
      twoRestartPhaseIntrinsicBase,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight,
      ScalarHopfLeadingGerm.equilibrium]
  · funext g
    simp [twoRestartCurrentRawPhaseToScalar,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      twoRestartUncastExternalWeight, appendZeroWeight,
      ScalarHopfLeadingGerm.equilibrium]

set_option maxHeartbeats 2000000 in
/-- The full current intrinsic decoder is jointly analytic at the embedded
positive `P` sheet. -/
theorem twoRestartCurrentIntrinsicWeightToChart_joint_analyticAt_phaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        twoRestartCurrentIntrinsicWeightToChart source qw.1 qw.2)
      (source.parameter, twoRestartEmbeddedPhasePWeight source) := by
  let p : ℝ × (Fin (r + 4) → ℝ) :=
    (source.parameter, twoRestartEmbeddedPhasePWeight source)
  let normalized : (ℝ × (Fin (r + 4) → ℝ)) → Fin (r + 2) → ℝ :=
    fun qw ↦ twoRestartCurrentNormalizeCoreWeight qw.2
  let external : (ℝ × (Fin (r + 4) → ℝ)) → Fin 2 → ℝ :=
    fun qw ↦ twoRestartUncastExternalWeight
      (qw.2 ∘ (twoRestartWeightIndexEquiv r).symm)
  let phase : (ℝ × (Fin (r + 4) → ℝ)) →
      TwoRestartPhaseFactorState r :=
    fun qw ↦ twoRestartCurrentIntrinsicCoreWeightToChart
      source qw.1 (normalized qw)
  have hweight (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.2 i) p := by
    let proj : (Fin (r + 4) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hremaining : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        1 - ∑ g : Fin 2,
          qw.2 ((twoRestartWeightIndexEquiv r).symm
            (Fin.natAdd (r + 2) g))) p := by
    apply analyticAt_const.sub
    apply Finset.univ.analyticAt_fun_sum
    intro g _
    exact hweight _
  have hremaining_ne :
      1 - ∑ g : Fin 2,
        p.2 ((twoRestartWeightIndexEquiv r).symm
          (Fin.natAdd (r + 2) g)) ≠ 0 := by
    simp [p, twoRestartEmbeddedPhasePWeight,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight]
  have hnormalized : AnalyticAt ℝ normalized p := by
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        qw.2 ((twoRestartWeightIndexEquiv r).symm
            (Fin.castAdd 2 i)) /
          (1 - ∑ g : Fin 2,
            qw.2 ((twoRestartWeightIndexEquiv r).symm
              (Fin.natAdd (r + 2) g)))) p
    exact (hweight _).div hremaining hremaining_ne
  have hnormalized_base : normalized p =
      twoRestartPhasePWeight source source.parameter
        (source.germ.recovery source.parameter) := by
    exact twoRestartCurrentNormalizeCoreWeight_embeddedPhaseP source
  have hexternal : AnalyticAt ℝ external p := by
    apply AnalyticAt.pi
    intro g
    change AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        qw.2 ((twoRestartWeightIndexEquiv r).symm
          (Fin.natAdd (r + 2) g))) p
    exact hweight _
  have hcoefficient : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        twoRestartPhaseWeightToCoefficientChart source qw.1
          (normalized qw)) p := by
    change AnalyticAt ℝ
      ((fun qw : ℝ × (Fin (r + 2) → ℝ) ↦
          twoRestartPhaseWeightToCoefficientChart source qw.1 qw.2) ∘
        fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ (qw.1, normalized qw)) p
    exact (twoRestartPhaseWeightToCoefficientChart_joint_analyticAt_base
      source).comp_of_eq (analyticAt_fst.prod hnormalized) (by
        exact Prod.ext rfl hnormalized_base)
  have hcoefficient_base :
      twoRestartPhaseWeightToCoefficientChart source p.1
          (normalized p) =
        twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter) := by
    rw [hnormalized_base]
    rw [← twoRestartPhaseCoefficientChartToWeight_base
      source source.parameter_mem (source.germ.recovery source.parameter)]
    exact twoRestartPhaseWeightToCoefficientChart_base source
  have hphasePair : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ (qw.1, phase qw)) p := by
    change AnalyticAt ℝ
      (twoRestartPhaseCoordinateJointMap source ∘
        fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
          (qw.1, twoRestartPhaseWeightToCoefficientChart source qw.1
            (normalized qw))) p
    exact (twoRestartPhaseCoordinateJointMap_analyticAt_base source
      ).comp_of_eq (analyticAt_fst.prod hcoefficient) (by
        exact Prod.ext rfl hcoefficient_base)
  have hphase : AnalyticAt ℝ phase p :=
    analyticAt_snd.comp hphasePair
  have hphaseA : AnalyticAt ℝ (fun qw ↦ (phase qw).1) p :=
    analyticAt_fst.comp hphase
  have hphaseNormal : AnalyticAt ℝ (fun qw ↦ (phase qw).2) p :=
    analyticAt_snd.comp hphase
  have hq : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) p := analyticAt_fst
  have hbase : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        (twoRestartPhaseIntrinsicBase source qw.1 (phase qw).1).2) p := by
    apply AnalyticAt.pi
    intro j
    simp only [twoRestartPhaseIntrinsicBase]
    split_ifs
    · exact analyticAt_const
    · exact analyticAt_const
    · change AnalyticAt ℝ
        ((fun q ↦ (∏ i : Fin (r - 2),
          (X - C (source.removedRoot q i))).coeff (j.1 - 2)) ∘
            fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) p
      exact (analyticAt_coeff_prod_X_sub_C
        (fun i ↦ source.removedRoot_analyticAt i) (j.1 - 2)).comp
          (f := fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) hq
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have hequilibriumComp : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        source.germ.equilibrium source.restart_ge_two qw.1) p := by
    change AnalyticAt ℝ
      ((source.germ.equilibrium source.restart_ge_two) ∘
        fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) p
    exact hequilibrium.comp
      (f := fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) hq
  let normalLM :
      (Fin (r + 3) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := twoRestartNormalVector source.restart_ge_two
      map_add' := by
        intro x y
        funext j
        let k : Fin (1 + (r - 1)) := Fin.cast (by
          have := source.restart_ge_two
          omega) j
        change (Fin.append ![scalarHopfStateU (x + y)]
            (scalarHopfStateB (x + y))) k =
          (Fin.append ![scalarHopfStateU x] (scalarHopfStateB x)) k +
            (Fin.append ![scalarHopfStateU y] (scalarHopfStateB y)) k
        refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) k
        · fin_cases i
          simp [scalarHopfStateU]
        · simp [scalarHopfStateB]
      map_smul' := by
        intro c x
        funext j
        let k : Fin (1 + (r - 1)) := Fin.cast (by
          have := source.restart_ge_two
          omega) j
        change (Fin.append ![scalarHopfStateU (c • x)]
            (scalarHopfStateB (c • x))) k =
          c * (Fin.append ![scalarHopfStateU x] (scalarHopfStateB x)) k
        refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) k
        · fin_cases i
          simp [scalarHopfStateU]
        · simp [scalarHopfStateB] }
  let normalCLM :
      (Fin (r + 3) → ℝ) →L[ℝ] (Fin r → ℝ) :=
    normalLM.toContinuousLinearMap
  have hcritical : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        twoRestartNormalVector source.restart_ge_two
          (source.germ.equilibrium source.restart_ge_two qw.1)) p := by
    change AnalyticAt ℝ
      (normalCLM ∘ fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        source.germ.equilibrium source.restart_ge_two qw.1) p
    exact (normalCLM.analyticAt _).comp hequilibriumComp
  let normal : (ℝ × (Fin (r + 4) → ℝ)) → Fin r → ℝ :=
    fun qw j ↦ (phase qw).2 j -
      (twoRestartPhaseIntrinsicBase source qw.1 (phase qw).1).2 j +
        twoRestartNormalVector source.restart_ge_two
          (source.germ.equilibrium source.restart_ge_two qw.1) j
  have hnormal : AnalyticAt ℝ normal p :=
    (hphaseNormal.sub hbase).add hcritical
  have hu : AnalyticAt ℝ
      (fun qw ↦ normal qw
        (twoRestartNormalUIndex source.restart_ge_two)) p := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
      (R := ℝ) (twoRestartNormalUIndex source.restart_ge_two)
    change AnalyticAt ℝ (proj ∘ normal) p
    exact (proj.analyticAt _).comp hnormal
  have hB : AnalyticAt ℝ
      (fun qw j ↦ normal qw
        (twoRestartNormalBIndex source.restart_ge_two j)) p := by
    apply AnalyticAt.pi
    intro j
    let proj : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
      (R := ℝ) (twoRestartNormalBIndex source.restart_ge_two j)
    change AnalyticAt ℝ (proj ∘ normal) p
    exact (proj.analyticAt _).comp hnormal
  have hjoined : AnalyticAt ℝ
      (fun qw ↦ scalarHopfStateJoin source.restart_ge_two
        (phase qw).1
        (normal qw (twoRestartNormalUIndex source.restart_ge_two))
        (fun j ↦ normal qw
          (twoRestartNormalBIndex source.restart_ge_two j))
        (external qw)) p := by
    change AnalyticAt ℝ
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
        fun qw ↦ (((phase qw).1,
          normal qw (twoRestartNormalUIndex source.restart_ge_two)),
          ((fun j ↦ normal qw
            (twoRestartNormalBIndex source.restart_ge_two j)),
            external qw))) p
    exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
      ((hphaseA.prod hu).prod (hB.prod hexternal))
  simpa only [twoRestartCurrentIntrinsicWeightToChart,
    twoRestartCurrentIntrinsicUncastWeightToChart,
    twoRestartCurrentNormalizeCoreWeight,
    twoRestartCurrentRawPhaseToScalar, normalized, external, phase,
    normal] using hjoined

end

end ProofProject
