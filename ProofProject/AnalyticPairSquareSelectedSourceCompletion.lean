module

public import ProofProject.AnalyticPairSquareIntrinsicCoercivity
public import ProofProject.SixNodeCompletionAdaptedQuotientAnalyticSelectedAdapter

@[expose] public section


/-!
# Sampling one recovered analytic source into the exceptional completion

This module is the exact bridge between the local chart and the
completion-level selected-source structures. It consumes one
fixed recovered decomposition, so the `f₂` used in the signed source is
definitionally the coefficient used to form `kappa = -f₂/ell`.

The only inputs left to a spectral chart are the sampled
coordinate identities, the negative leading coefficient, and the step bound. Boundedness, coercivity, absolute tail control, and the selected
coefficient increment are all conclusions here.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Sample one upper-face recovered analytic decomposition into the intrinsic datum, while allowing the selected adapted coefficient to be
parameterized on a separate fixed-set chart. This is the form of the adapted quotient: the normal amplitudes used to sample the decomposition need
not themselves satisfy the tangential parameter-increment estimate. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_upperSelectedSource_of_sampled_recovered_and_analyticKappa
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {f d a q coeffA coeffMixed f₂ : ((P × ℝ) × ℝ) → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * x.2 ^ 2 * a x * q x * coeffMixed x +
        x.2 ^ 2 * q x ^ 2 * f₂ x)
    {sample : ℕ → ((P × ℝ) × ℝ)}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.upperExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n)
    (hv : ∀ᶠ n in atTop,
      (sample n).2 ^ 2 =
        sixNodeUpperExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.upperExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.upperExceptionalPhysicalQ n)
    {z : ℕ → E} {z₀ : E} {kappa : E → ℝ}
    (hkappa : AnalyticAt ℝ kappa z₀)
    (hz : Tendsto z atTop (nhds z₀))
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData n = kappa (z n))
    {Cstep : ℝ} (hCstep : 0 ≤ Cstep)
    (hstep : ∀ᶠ n in atTop,
      ‖z (n + 1) - z n‖ ≤ Cstep *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n) :
    ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let f₂s : ℕ → ℝ := fun n ↦ f₂ (sample n)
  let As : ℕ → ℝ := fun n ↦ coeffA (sample n)
  let Ms : ℕ → ℝ := fun n ↦ coeffMixed (sample n)
  have hf₂T : Tendsto f₂s atTop (nhds (f₂ 0)) := by
    exact hf₂.continuousAt.tendsto.comp hsample
  obtain ⟨B, hB, hf₂Bound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hf₂T
  have hAs : Tendsto As atTop (nhds (coeffA 0)) :=
    hcoeffA.continuousAt.tendsto.comp hsample
  have hMs : Tendsto Ms atTop (nhds (coeffMixed 0)) :=
    hcoeffMixed.continuousAt.tendsto.comp hsample
  have hdecompSample := hsample.eventually hdecomp
  have hintrinsic : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂s n =
        sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2 * As n +
          sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n * Ms n := by
    filter_upwards [hraw, hd, hv, ha, hq, hdecompSample] with
        n hrawN hdN hvN haN hqN hdecN
    unfold sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
    rw [hrawN, hdecN]
    dsimp only [f₂s, As, Ms]
    rw [hdN, hvN, haN, hqN]
    ring
  obtain ⟨source, hsourceF₂⟩ :=
    factorData.exists_upperExceptionalFaceCoefficientIntrinsicData_of_recovered
      hlam completion hcard f₂s As Ms ⟨B, hB, hf₂Bound⟩
        hAs hcoeffA_neg hMs hintrinsic
  have hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n = kappa (z n) := by
    filter_upwards [hkappaRepresentation] with n hn
    rw [hsourceF₂]
    simpa only [sixNodeExceptionalAdaptedQuotientKappa, f₂s] using hn
  refine ⟨source, ?_⟩
  exact source.toSelectedDynamicKappaData_of_analyticRepresentation
    hkappa hz hrepresentation hCstep hstep

/-- Convenient specialization in which the analytic adapted coefficient and
the decomposition are sampled on the same chart. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_upperSelectedSource_of_sampled_recovered
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {f d a q coeffA coeffMixed f₂ ell : ((P × ℝ) × ℝ) → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hell : AnalyticAt ℝ ell 0) (hell_ne : ell 0 ≠ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * x.2 ^ 2 * a x * q x * coeffMixed x +
        x.2 ^ 2 * q x ^ 2 * f₂ x)
    {sample : ℕ → ((P × ℝ) × ℝ)}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.upperExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n)
    (hv : ∀ᶠ n in atTop,
      (sample n).2 ^ 2 =
        sixNodeUpperExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.upperExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.upperExceptionalPhysicalQ n)
    (hellSample : ∀ᶠ n in atTop,
      ell (sample n) = sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData n)
    {Cstep : ℝ} (hCstep : 0 ≤ Cstep)
    (hstep : ∀ᶠ n in atTop,
      ‖sample (n + 1) - sample n‖ ≤ Cstep *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n) :
    ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let kappa : ((P × ℝ) × ℝ) → ℝ := fun x ↦ -f₂ x / ell x
  have hkappa : AnalyticAt ℝ kappa 0 := by
    dsimp only [kappa]
    exact hf₂.neg.div hell hell_ne
  have hrepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData n = kappa (sample n) := by
    filter_upwards [hellSample] with n hellN
    simp only [kappa, hellN]
  exact factorData.exists_upperSelectedSource_of_sampled_recovered_and_analyticKappa
    hlam completion hcard hcoeffA hcoeffA_neg hcoeffMixed hf₂ hdecomp
      hsample hraw hd hv ha hq hkappa hsample hrepresentation hCstep hstep

/-- Reflected sampling theorem with a separate fixed-set analytic parameter
for the selected adapted coefficient. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_lowerSelectedSource_of_sampled_recovered_and_analyticKappa
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {f d a q coeffA coeffMixed f₂ : ((P × ℝ) × ℝ) → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * x.2 ^ 2 * a x * q x * coeffMixed x +
        x.2 ^ 2 * q x ^ 2 * f₂ x)
    {sample : ℕ → ((P × ℝ) × ℝ)}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.lowerExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n)
    (hv : ∀ᶠ n in atTop,
      (sample n).2 ^ 2 =
        sixNodeLowerExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.lowerExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.lowerExceptionalPhysicalQ n)
    {z : ℕ → E} {z₀ : E} {kappa : E → ℝ}
    (hkappa : AnalyticAt ℝ kappa z₀)
    (hz : Tendsto z atTop (nhds z₀))
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData n = kappa (z n))
    {Cstep : ℝ} (hCstep : 0 ≤ Cstep)
    (hstep : ∀ᶠ n in atTop,
      ‖z (n + 1) - z n‖ ≤ Cstep *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n) :
    ∃ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let f₂s : ℕ → ℝ := fun n ↦ f₂ (sample n)
  let As : ℕ → ℝ := fun n ↦ coeffA (sample n)
  let Ms : ℕ → ℝ := fun n ↦ coeffMixed (sample n)
  have hf₂T : Tendsto f₂s atTop (nhds (f₂ 0)) := by
    exact hf₂.continuousAt.tendsto.comp hsample
  obtain ⟨B, hB, hf₂Bound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hf₂T
  have hAs : Tendsto As atTop (nhds (coeffA 0)) :=
    hcoeffA.continuousAt.tendsto.comp hsample
  have hMs : Tendsto Ms atTop (nhds (coeffMixed 0)) :=
    hcoeffMixed.continuousAt.tendsto.comp hsample
  have hdecompSample := hsample.eventually hdecomp
  have hintrinsic : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂s n =
        sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2 * As n +
          sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n * Ms n := by
    filter_upwards [hraw, hd, hv, ha, hq, hdecompSample] with
        n hrawN hdN hvN haN hqN hdecN
    unfold sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
    rw [hrawN, hdecN]
    dsimp only [f₂s, As, Ms]
    rw [hdN, hvN, haN, hqN]
    ring
  obtain ⟨source, hsourceF₂⟩ :=
    factorData.exists_lowerExceptionalFaceCoefficientIntrinsicData_of_recovered
      hlam completion hcard f₂s As Ms ⟨B, hB, hf₂Bound⟩
        hAs hcoeffA_neg hMs hintrinsic
  have hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n = kappa (z n) := by
    filter_upwards [hkappaRepresentation] with n hn
    rw [hsourceF₂]
    simpa only [sixNodeExceptionalAdaptedQuotientKappa, f₂s] using hn
  refine ⟨source, ?_⟩
  exact source.toSelectedDynamicKappaData_of_analyticRepresentation
    hkappa hz hrepresentation hCstep hstep

/-- Same-chart specialization of the reflected sampling theorem. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_lowerSelectedSource_of_sampled_recovered
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {f d a q coeffA coeffMixed f₂ ell : ((P × ℝ) × ℝ) → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hell : AnalyticAt ℝ ell 0) (hell_ne : ell 0 ≠ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * x.2 ^ 2 * a x * q x * coeffMixed x +
        x.2 ^ 2 * q x ^ 2 * f₂ x)
    {sample : ℕ → ((P × ℝ) × ℝ)}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.lowerExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n)
    (hv : ∀ᶠ n in atTop,
      (sample n).2 ^ 2 =
        sixNodeLowerExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.lowerExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.lowerExceptionalPhysicalQ n)
    (hellSample : ∀ᶠ n in atTop,
      ell (sample n) = sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData n)
    {Cstep : ℝ} (hCstep : 0 ≤ Cstep)
    (hstep : ∀ᶠ n in atTop,
      ‖sample (n + 1) - sample n‖ ≤ Cstep *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n) :
    ∃ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let kappa : ((P × ℝ) × ℝ) → ℝ := fun x ↦ -f₂ x / ell x
  have hkappa : AnalyticAt ℝ kappa 0 := by
    dsimp only [kappa]
    exact hf₂.neg.div hell hell_ne
  have hrepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData n = kappa (sample n) := by
    filter_upwards [hellSample] with n hellN
    simp only [kappa, hellN]
  exact factorData.exists_lowerSelectedSource_of_sampled_recovered_and_analyticKappa
    hlam completion hcard hcoeffA hcoeffA_neg hcoeffMixed hf₂ hdecomp
      hsample hraw hd hv ha hq hkappa hsample hrepresentation hCstep hstep

end

end ProofProject
