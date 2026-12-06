module

public import ProofProject.TwoRestartCurrentFixedSheet
public import ProofProject.TwoRestartConcretePhysicalReturnAnalyticity

@[expose] public section


/-!
# Regular base point for the current chart
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Every regular carrier's retained physical fixed-sheet point satisfies all
input-side hypotheses of the nonlinear chart inverse. -/
theorem twoRestartCurrentInputRegularData_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    TwoRestartCurrentInputRegularData configuration.source
      configuration.phase_coprime configuration.source.parameter
      (configuration.source.germ.equilibrium
        configuration.source.restart_ge_two
        configuration.source.parameter) := by
  let source := configuration.source
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let z₀ := source.germ.equilibrium source.restart_ge_two q₀
  let c₀ := twoRestartPhaseCoefficientBase source q₀ a₀
  let e := twoRestartPhaseCoordinateJointHomeomorph source
    configuration.phase_coprime
  have hc₀ : (q₀, c₀) ∈ e.source := by
    simpa only [q₀, a₀, c₀, e] using
      twoRestartPhaseCoordinateJointBase_mem_source source
        configuration.phase_coprime
  have hmapMem : twoRestartPhaseCoordinateJointMap source (q₀, c₀) ∈
      e.target := by
    rw [← twoRestartPhaseCoordinateJointHomeomorph_coe]
    exact e.map_source hc₀
  have hmap : twoRestartPhaseCoordinateJointMap source (q₀, c₀) =
      (q₀, twoRestartPhaseIntrinsicBase source q₀ a₀) := by
    apply Prod.ext
    · rfl
    · exact twoRestartPhaseCoordinateMap_base source
        source.parameter_mem a₀
          (twoRestartPhasePartner_base_det_ne_zero source)
  have hinverse : twoRestartCurrentPhaseCoordinateInverse source
      configuration.phase_coprime q₀
        (twoRestartCurrentScalarToRawPhase source q₀ z₀) = c₀ := by
    have hmapSnd : twoRestartPhaseCoordinateMap source q₀ c₀ =
        twoRestartPhaseIntrinsicBase source q₀ a₀ := by
      simpa [twoRestartPhaseCoordinateJointMap] using
        congrArg Prod.snd hmap
    rw [show twoRestartCurrentScalarToRawPhase source q₀ z₀ =
        twoRestartPhaseIntrinsicBase source q₀ a₀ by
      simpa only [q₀, a₀, z₀] using
        twoRestartCurrentScalarToRawPhase_equilibrium source q₀,
      ← hmapSnd]
    exact twoRestartCurrentPhaseCoordinateInverse_apply_map
      source configuration.phase_coprime hc₀
  refine {
    phase_target := ?_
    remaining_ne := ?_
    incoming_eval_ne := ?_
    raw_sum_ne := ?_
    gram_det_ne := ?_ }
  · rw [show twoRestartCurrentScalarToRawPhase source q₀ z₀ =
        twoRestartPhaseIntrinsicBase source q₀ a₀ by
      simpa only [q₀, a₀, z₀] using
        twoRestartCurrentScalarToRawPhase_equilibrium source q₀]
    rw [← hmap]
    exact hmapMem
  · simp [twoRestartPhysicalRemainingMass, z₀,
      ScalarHopfLeadingGerm.equilibrium]
  · dsimp only
    rw [hinverse]
    intro i
    rw [show generalMonicPolynomial r c₀.2 = source.P q₀ by
      simpa only [c₀, twoRestartPhaseCoefficientBase] using
        (twoRestart_generalMonicPolynomial_lowerCoefficients_eq
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
        (source.P_monic_on q₀ source.parameter_mem))]
    exact source.core_P_eval_ne_zero source.parameter_mem i
  · dsimp only
    rw [hinverse]
    simpa only [c₀, q₀, twoRestartPhaseCoefficientBase,
      twoRestart_generalMonicPolynomial_lowerCoefficients_eq
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
        (source.P_monic_on source.parameter source.parameter_mem)] using
      twoRestartPhaseCoefficientRawWeight_P_sum_ne_zero source
        source.parameter_mem a₀
  · dsimp only
    rw [hinverse]
    exact twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero source

/-- The retained returned `P` sheet satisfies every output inverse hypothesis
which can persist through the zero-external face.  Positivity of the two
decoded external coordinates is necessarily a punctured-parameter statement
and is supplied separately by the eventual rescaling tube. -/
theorem twoRestartCurrentOutputCoreRegularData_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    TwoRestartCurrentOutputCoreRegularData configuration.source
      configuration.phase_coprime configuration.source.parameter
      (twoRestartEmbeddedPhasePWeight configuration.source) := by
  let source := configuration.source
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let wP := twoRestartEmbeddedPhasePWeight source
  let core := twoRestartPhasePWeight source q₀ a₀
  change TwoRestartCurrentOutputCoreRegularData source
    configuration.phase_coprime q₀ wP
  have hnormalized : twoRestartCurrentNormalizeCoreWeight wP = core := by
    simpa only [q₀, a₀, wP, core] using
      twoRestartCurrentNormalizeCoreWeight_embeddedPhaseP source
  have hweight :
      twoRestartPhaseCoefficientWeight source q₀ a₀ (source.P q₀) =
        core := by
    simpa only [q₀, a₀, core] using
      (twoRestartPhaseCoefficientWeight_P_eq_phaseP source
        source.parameter_mem a₀).2
  have hPeval (i : Fin (r + 2)) :
      (source.P q₀).eval (source.germ.coreRoot q₀ i) ≠ 0 :=
    source.core_P_eval_ne_zero source.parameter_mem i
  have hdet :
      (finiteMomentGram r (source.germ.coreRoot q₀) core).det ≠ 0 := by
    have h :=
      twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero source
    rw [twoRestartPhaseCoefficientChartToWeight_base source
      source.parameter_mem] at h
    simpa only [q₀, a₀, core] using h
  have hdetPhase :
      (finiteMomentGram r (source.germ.coreRoot q₀)
        (twoRestartPhaseCoefficientWeight source q₀ a₀
          (source.P q₀))).det ≠ 0 := by
    rw [hweight]
    exact hdet
  have hcanonical :
      canonicalMonicPolynomial r (source.germ.coreRoot q₀) core =
        source.P q₀ := by
    rw [← hweight]
    exact (twoRestartPhaseCoefficientPolynomial_eq_canonical
      source.parameter_mem
      (source.P_monic_on q₀ source.parameter_mem) hPeval hdetPhase).symm
  have hscale :
      twoRestartRecoveredCoefficientScale source q₀ core
          (canonicalMonicPolynomial r (source.germ.coreRoot q₀) core) ≠ 0 := by
    rw [hcanonical, ← hweight,
      twoRestartRecoveredCoefficientScale_coefficientWeight
        source.parameter_mem hPeval,
      (twoRestartPhaseCoefficientWeight_P_eq_phaseP source
        source.parameter_mem a₀).1]
    exact source.C0_pos.ne'
  refine {
    remaining_ne := ?_
    gram_det_ne := ?_
    recovered_scale_ne := ?_
    recovered_eval_ne := ?_
    phase_source := ?_ }
  · rw [show wP ∘ (twoRestartWeightIndexEquiv r).symm =
        source.coreFaceWeight core by
      simpa only [q₀, a₀, wP, core] using
        twoRestartEmbeddedPhasePWeight_uncast source]
    simp [twoRestartUncastExternalWeight,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight]
  · simpa only [q₀, wP, hnormalized] using hdet
  · simpa only [q₀, wP, hnormalized] using hscale
  · intro i
    rw [show twoRestartCurrentNormalizeCoreWeight wP = core from
      hnormalized, hcanonical]
    exact hPeval i
  · rw [show twoRestartCurrentNormalizeCoreWeight wP = core from
      hnormalized]
    have hchart : twoRestartPhaseWeightToCoefficientChart source q₀ core =
        twoRestartPhaseCoefficientBase source q₀ a₀ := by
      have h := twoRestartPhaseWeightToCoefficientChart_base source
      rw [twoRestartPhaseCoefficientChartToWeight_base source
        source.parameter_mem] at h
      simpa only [q₀, a₀, core] using h
    rw [hchart]
    simpa only [q₀, a₀] using
      twoRestartPhaseCoordinateJointBase_mem_source source
        configuration.phase_coprime

end

end ProofProject
