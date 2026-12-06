module

public import ProofProject.AnalyticCoefficientIncrement
public import ProofProject.SixNodeCompletionAdaptedQuotientSelectedDynamicLocal
public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicEllIncrement

@[expose] public section


/-!
# Analytic selected-source adapter for adapted quotient

The source chooses the coefficient and then restricts the resulting
adapted quotient `kappa` to the fixed set. Its bounded first derivative turns
the parameter increment into the required coefficient increment.

This file performs the mean-value step at the completion scale, using the
selected source and its analytic fixed-set parameterization.
-/

namespace ProofProject

noncomputable section

open Filter

namespace SixNodeUpperExceptionalFaceCoefficientIntrinsicData

/-- An analytic fixed-set representation of the adapted upper coefficient,
sampled along parameters with the increment, gives the selected-source dynamic-`kappa` datum. -/
theorem toSelectedDynamicKappaData_of_analyticRepresentation
    {iota E : Type*} [Fintype iota] [DecidableEq iota]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    {z : ℕ → E} {z₀ : E} {kappa : E → ℝ}
    (hkappa : AnalyticAt ℝ kappa z₀)
    (hz : Tendsto z atTop (nhds z₀))
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n = kappa (z n))
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ᶠ n in atTop,
      ‖z (n + 1) - z n‖ ≤ C *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n) :
    Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  let S : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalAdaptedQuotientParameterScale
      hlam completion hcard N factorData n
  obtain ⟨D, hD, hincrement⟩ :=
    AnalyticAt.exists_eventually_abs_comp_succ_sub_le hkappa hz hC
      (fun n ↦ factorData.upperExceptionalAdaptedQuotientParameterScale_nonnegative
        hlam completion hcard n)
      (by simpa only [S] using hstep)
  have hrepresentation_succ : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) =
        kappa (z (n + 1)) := by
    have hshift := (tendsto_add_atTop_nat 1).eventually hrepresentation
    simpa [Nat.add_comm] using hshift
  refine ⟨{
    kappaIncrementCoeff := D
    kappaIncrementCoeff_nonnegative := hD
    kappa_increment := ?_ }⟩
  filter_upwards [hrepresentation, hrepresentation_succ, hincrement] with
      n hn hn_succ hinc
  rw [hn, hn_succ]
  simpa only [S, sixNodeUpperExceptionalAdaptedQuotientParameterScale] using hinc

end SixNodeUpperExceptionalFaceCoefficientIntrinsicData

namespace SixNodeLowerExceptionalFaceCoefficientIntrinsicData

/-- Reflected analytic fixed-set adapter. -/
theorem toSelectedDynamicKappaData_of_analyticRepresentation
    {iota E : Type*} [Fintype iota] [DecidableEq iota]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    {z : ℕ → E} {z₀ : E} {kappa : E → ℝ}
    (hkappa : AnalyticAt ℝ kappa z₀)
    (hz : Tendsto z atTop (nhds z₀))
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n = kappa (z n))
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ᶠ n in atTop,
      ‖z (n + 1) - z n‖ ≤ C *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n) :
    Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  let S : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalAdaptedQuotientParameterScale
      hlam completion hcard N factorData n
  obtain ⟨D, hD, hincrement⟩ :=
    AnalyticAt.exists_eventually_abs_comp_succ_sub_le hkappa hz hC
      (fun n ↦ factorData.lowerExceptionalAdaptedQuotientParameterScale_nonnegative
        hlam completion hcard n)
      (by simpa only [S] using hstep)
  have hrepresentation_succ : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) =
        kappa (z (n + 1)) := by
    have hshift := (tendsto_add_atTop_nat 1).eventually hrepresentation
    simpa [Nat.add_comm] using hshift
  refine ⟨{
    kappaIncrementCoeff := D
    kappaIncrementCoeff_nonnegative := hD
    kappa_increment := ?_ }⟩
  filter_upwards [hrepresentation, hrepresentation_succ, hincrement] with
      n hn hn_succ hinc
  rw [hn, hn_succ]
  simpa only [S, sixNodeLowerExceptionalAdaptedQuotientParameterScale] using hinc

end SixNodeLowerExceptionalFaceCoefficientIntrinsicData

end

end ProofProject
