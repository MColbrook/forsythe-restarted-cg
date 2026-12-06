module

public import ProofProject.AnalyticPairSquareIntrinsicCoercivity
public import ProofProject.SixNodeCompletionAdaptedQuotientRootMassKappaAdapter

@[expose] public section


/-!
# Recovered-source sampling with a local root--mass coefficient

This module joins a sampled recovered decomposition to the local
root--mass adapter. The selected coefficient is the same `f₂`
occurring in the recovered source. Its adapted quotient only needs to be
`C¹` near the limiting state `((rho,sigma), omittedMass)`; no increment
bound for the full signed chart is assumed.
-/

namespace ProofProject

noncomputable section

open Filter

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

namespace SixNodePseudoOrbitFactorSequenceData

/-- Upper recovered-source sampling with a local `C¹` representative in
the two labelled roots and the omitted upper mass. -/
theorem exists_upperSelectedSource_of_sampled_recovered_and_rootMassContDiffAtKappa
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {f d v a q coeffA coeffMixed f₂ : E → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * v x * a x * q x * coeffMixed x +
        v x * q x ^ 2 * f₂ x)
    {sample : ℕ → E}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.upperExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n)
    (hv : ∀ᶠ n in atTop,
      v (sample n) =
        sixNodeUpperExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.upperExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.upperExceptionalPhysicalQ n)
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {x₀ : ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffAt ℝ 1 kappa x₀)
    (hstate : Tendsto (fun n ↦
      ((rho n, sigma n),
        sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n)) atTop (nhds x₀))
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)) :
    ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let f₂s : ℕ → ℝ := fun n ↦ f₂ (sample n)
  let As : ℕ → ℝ := fun n ↦ coeffA (sample n)
  let Ms : ℕ → ℝ := fun n ↦ coeffMixed (sample n)
  have hf₂T : Tendsto f₂s atTop (nhds (f₂ 0)) :=
    hf₂.continuousAt.tendsto.comp hsample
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
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n) := by
    filter_upwards [hkappaRepresentation] with n hn
    rw [hsourceF₂]
    simpa only [sixNodeExceptionalAdaptedQuotientKappa, f₂s] using hn
  refine ⟨source, ?_⟩
  exact source.toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffAt
    hblock hnonzero hord sampler hsigma hkappa hstate hrepresentation

/-- Uniform upper version for the exceptional branch. The
uncontrolled labelled root is retained inside a compact convex set, and
only eventual membership of the sampled root--mass state is required. -/
theorem exists_upperSelectedSource_of_sampled_recovered_and_rootMassContDiffOnKappa
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {f d v a q coeffA coeffMixed f₂ : E → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * v x * a x * q x * coeffMixed x +
        v x * q x ^ 2 * f₂ x)
    {sample : ℕ → E}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.upperExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n)
    (hv : ∀ᶠ n in atTop,
      v (sample n) =
        sixNodeUpperExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.upperExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.upperExceptionalPhysicalQ n)
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffOn ℝ 1 kappa s)
    (hsConvex : Convex ℝ s) (hsCompact : IsCompact s)
    (hstate : ∀ᶠ n in atTop,
      ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)) :
    ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let f₂s : ℕ → ℝ := fun n ↦ f₂ (sample n)
  let As : ℕ → ℝ := fun n ↦ coeffA (sample n)
  let Ms : ℕ → ℝ := fun n ↦ coeffMixed (sample n)
  have hf₂T : Tendsto f₂s atTop (nhds (f₂ 0)) :=
    hf₂.continuousAt.tendsto.comp hsample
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
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n) := by
    filter_upwards [hkappaRepresentation] with n hn
    rw [hsourceF₂]
    simpa only [sixNodeExceptionalAdaptedQuotientKappa, f₂s] using hn
  refine ⟨source, ?_⟩
  exact
    source.toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffOn_eventually
      hblock hnonzero hord sampler hsigma hkappa hsConvex hsCompact
        hstate hrepresentation

/-- Reflected recovered-source sampling with a local `C¹` representative
in the two labelled roots and the omitted lower mass. -/
theorem exists_lowerSelectedSource_of_sampled_recovered_and_rootMassContDiffAtKappa
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {f d v a q coeffA coeffMixed f₂ : E → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * v x * a x * q x * coeffMixed x +
        v x * q x ^ 2 * f₂ x)
    {sample : ℕ → E}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.lowerExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n)
    (hv : ∀ᶠ n in atTop,
      v (sample n) =
        sixNodeLowerExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.lowerExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.lowerExceptionalPhysicalQ n)
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {x₀ : ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffAt ℝ 1 kappa x₀)
    (hstate : Tendsto (fun n ↦
      ((rho n, sigma n),
        sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n)) atTop (nhds x₀))
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)) :
    ∃ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let f₂s : ℕ → ℝ := fun n ↦ f₂ (sample n)
  let As : ℕ → ℝ := fun n ↦ coeffA (sample n)
  let Ms : ℕ → ℝ := fun n ↦ coeffMixed (sample n)
  have hf₂T : Tendsto f₂s atTop (nhds (f₂ 0)) :=
    hf₂.continuousAt.tendsto.comp hsample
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
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n) := by
    filter_upwards [hkappaRepresentation] with n hn
    rw [hsourceF₂]
    simpa only [sixNodeExceptionalAdaptedQuotientKappa, f₂s] using hn
  refine ⟨source, ?_⟩
  exact source.toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffAt
    hblock hnonzero hord sampler hrho hkappa hstate hrepresentation

/-- Uniform reflected version for the exceptional branch. As in the
upper theorem, no convergence of the uncontrolled labelled root is assumed. -/
theorem exists_lowerSelectedSource_of_sampled_recovered_and_rootMassContDiffOnKappa
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {f d v a q coeffA coeffMixed f₂ : E → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = d x * a x ^ 2 * coeffA x +
        d x * v x * a x * q x * coeffMixed x +
        v x * q x ^ 2 * f₂ x)
    {sample : ℕ → E}
    (hsample : Tendsto sample atTop (nhds 0))
    (hraw : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          factorData.lowerExceptionalPhysicalQ n = f (sample n))
    (hd : ∀ᶠ n in atTop,
      d (sample n) = sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n)
    (hv : ∀ᶠ n in atTop,
      v (sample n) =
        sixNodeLowerExceptionalOmittedMass hlam completion hcard N n)
    (ha : ∀ᶠ n in atTop,
      a (sample n) = factorData.lowerExceptionalPhysicalA n)
    (hq : ∀ᶠ n in atTop,
      q (sample n) = factorData.lowerExceptionalPhysicalQ n)
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffOn ℝ 1 kappa s)
    (hsConvex : Convex ℝ s) (hsCompact : IsCompact s)
    (hstate : ∀ᶠ n in atTop,
      ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sample n) /
          sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)) :
    ∃ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source) := by
  let f₂s : ℕ → ℝ := fun n ↦ f₂ (sample n)
  let As : ℕ → ℝ := fun n ↦ coeffA (sample n)
  let Ms : ℕ → ℝ := fun n ↦ coeffMixed (sample n)
  have hf₂T : Tendsto f₂s atTop (nhds (f₂ 0)) :=
    hf₂.continuousAt.tendsto.comp hsample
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
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n) := by
    filter_upwards [hkappaRepresentation] with n hn
    rw [hsourceF₂]
    simpa only [sixNodeExceptionalAdaptedQuotientKappa, f₂s] using hn
  refine ⟨source, ?_⟩
  exact
    source.toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffOn_eventually
      hblock hnonzero hord sampler hrho hkappa hsConvex hsCompact
        hstate hrepresentation

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
