module

public import ProofProject.SpectralNormalizedElevationGeometry

@[expose] public section


/-!
# A reusable normalized critical/Hopf persistence theorem

This module isolates the analytic implicit-function part of Hopf crossing from the
remaining reproducing-kernel estimates. Once an elevated critical map and
its actual Hopf functional have analytic extensions through `epsilon = 0`,
agree there with the source germs, and have an invertible critical partial,
the theorem below produces a finite positive elevation scale with both
critical and Hopf equations zero and with the actual Hopf derivative still
nonzero.

The normalized tangent carrier provides the data for this implicit-function
argument.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 1000000

abbrev SpectralCriticalVariable := Fin 3 → ℝ

/-! ## The source Hopf functional in the uncentered family parameter -/

/-- The actual source characteristic functional, with the centered
parameter `mu` translated back to the scalar family parameter `q`. -/
def spectralHopfFunctionalInParameter {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) (q : ℝ) : ℝ :=
  scalarHopfFunctionalFromTheta
    (source.hopfCharacteristic.thetaTrace (q - source.parameter))
    (source.hopfCharacteristic.thetaConstant (q - source.parameter))

theorem spectralHopfFunctionalInParameter_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralHopfFunctionalInParameter source)
      source.parameter := by
  have htranslate : AnalyticAt ℝ
      (fun q : ℝ ↦ q - source.parameter) source.parameter :=
    analyticAt_id.sub analyticAt_const
  change AnalyticAt ℝ
    ((fun mu ↦ scalarHopfFunctionalFromTheta
      (source.hopfCharacteristic.thetaTrace mu)
      (source.hopfCharacteristic.thetaConstant mu)) ∘
        fun q : ℝ ↦ q - source.parameter) source.parameter
  exact source.hopfCharacteristic.functional_analyticAt.comp_of_eq
    htranslate (by simp)

@[simp] theorem spectralHopfFunctionalInParameter_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralHopfFunctionalInParameter source source.parameter = 0 := by
  simpa [spectralHopfFunctionalInParameter] using
    source.hopfCharacteristic.functional_zero

theorem spectralHopfFunctionalInParameter_hasDerivAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    HasDerivAt (spectralHopfFunctionalInParameter source)
      (deriv (fun mu ↦ scalarHopfFunctionalFromTheta
        (source.hopfCharacteristic.thetaTrace mu)
        (source.hopfCharacteristic.thetaConstant mu)) 0)
      source.parameter := by
  let old : ℝ → ℝ := fun mu ↦ scalarHopfFunctionalFromTheta
    (source.hopfCharacteristic.thetaTrace mu)
    (source.hopfCharacteristic.thetaConstant mu)
  have hold : HasDerivAt old (deriv old 0) 0 :=
    source.hopfCharacteristic.functional_analyticAt.differentiableAt.hasDerivAt
  have hold' : HasDerivAt old (deriv old 0)
      (source.parameter - source.parameter) := by
    simpa using hold
  have hcomp : HasDerivAt
      (fun q : ℝ ↦ old (q - source.parameter)) (deriv old 0)
      source.parameter :=
    HasDerivAt.comp_sub_const source.parameter source.parameter hold'
  convert hcomp using 1
  rfl

theorem spectralHopfFunctionalInParameter_deriv_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    deriv (spectralHopfFunctionalInParameter source)
      source.parameter ≠ 0 := by
  rw [(spectralHopfFunctionalInParameter_hasDerivAt source).deriv]
  exact source.hopfCharacteristic.functional_deriv_ne_zero

/-! ## Dimension-independent critical IFT -/

/-- An analytic three-equation critical system with invertible state
partial has a canonical analytic `(q,epsilon)` solution branch. -/
theorem exists_spectralNormalizedCriticalBranch
    {q : ℝ} {x₀ : SpectralCriticalVariable}
    {criticalMap : ((ℝ × ℝ) × SpectralCriticalVariable) →
      SpectralCriticalVariable}
    (hanalytic : AnalyticAt ℝ criticalMap ((q, 0), x₀))
    (hzero : criticalMap ((q, 0), x₀) = 0)
    (hinvertible :
      (fderiv ℝ criticalMap ((q, 0), x₀) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ)
          SpectralCriticalVariable).IsInvertible) :
    ∃ critical : ℝ × ℝ → SpectralCriticalVariable,
      critical (q, 0) = x₀ ∧
      AnalyticAt ℝ critical (q, 0) ∧
      ∀ᶠ p in nhds (q, 0),
        criticalMap (p, critical p) = 0 := by
  let base : (ℝ × ℝ) × SpectralCriticalVariable := ((q, 0), x₀)
  let critical : ℝ × ℝ → SpectralCriticalVariable :=
    hanalytic.hasStrictFDerivAt.implicitFunctionOfProdDomain hinvertible
  have hcriticalAnalytic : AnalyticAt ℝ critical (q, 0) := by
    simpa [critical, base] using
      AnalyticAt.implicitFunctionOfProdDomain hanalytic hinvertible
  have hcriticalTendsto : Tendsto critical (nhds (q, 0)) (nhds x₀) := by
    simpa [critical, base] using
      hanalytic.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
        hinvertible
  have hcriticalBase : critical (q, 0) = x₀ :=
    eq_of_tendsto_nhds hcriticalTendsto
  have hsolve :=
    hanalytic.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      hinvertible
  refine ⟨critical, hcriticalBase, hcriticalAnalytic, ?_⟩
  filter_upwards [hsolve] with p hp
  change criticalMap (p, critical p) = 0
  simpa [critical, base, hzero] using hp

/-! ## One-dimensional Hopf IFT with derivative persistence -/

/-- A simple zero of the zero-elevation Hopf slice persists to an analytic
`q(epsilon)` branch, and its derivative in the true family parameter stays
nonzero. -/
theorem exists_spectralAnalyticHopfZeroBranch
    {q : ℝ} {along : ℝ × ℝ → ℝ}
    (hanalytic : AnalyticAt ℝ along (q, 0))
    (hzero : along (q, 0) = 0)
    {slope : ℝ}
    (hderiv : HasDerivAt (fun q' ↦ along (q', 0)) slope q)
    (hslope : slope ≠ 0) :
    ∃ qBranch : ℝ → ℝ,
      qBranch 0 = q ∧
      AnalyticAt ℝ qBranch 0 ∧
      ∀ᶠ epsilon in nhds 0,
        along (qBranch epsilon, epsilon) = 0 ∧
        deriv (fun q' ↦ along (q', epsilon))
          (qBranch epsilon) ≠ 0 := by
  let F : ℝ × ℝ → ℝ := fun z ↦ along (z.2, z.1)
  have hswap : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ (z.2, z.1))
      (0, q) := analyticAt_snd.prod analyticAt_fst
  have hF : AnalyticAt ℝ F (0, q) := by
    change AnalyticAt ℝ
      (along ∘ fun z : ℝ × ℝ ↦ (z.2, z.1)) (0, q)
    exact hanalytic.comp_of_eq hswap rfl
  have hpartialApply :
      (fderiv ℝ F (0, q) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = slope := by
    rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hF]
    simpa [F] using hderiv.deriv
  have hinvertible :
      (fderiv ℝ F (0, q) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    realContinuousLinearMap_isInvertible_of_apply_one_ne_zero _
      (hpartialApply.trans_ne hslope)
  let qBranch : ℝ → ℝ :=
    hF.hasStrictFDerivAt.implicitFunctionOfProdDomain hinvertible
  have hbranchAnalytic : AnalyticAt ℝ qBranch 0 := by
    simpa [qBranch] using
      AnalyticAt.implicitFunctionOfProdDomain hF hinvertible
  have hbranchTendsto : Tendsto qBranch (nhds 0) (nhds q) := by
    simpa [qBranch] using
      hF.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain hinvertible
  have hbranchBase : qBranch 0 = q := eq_of_tendsto_nhds hbranchTendsto
  have hsolve :=
    hF.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      hinvertible
  let partialValue : ℝ × ℝ → ℝ :=
    fun z ↦ fderiv ℝ F z (0, 1)
  let ev : (((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  have hpartialAnalytic : AnalyticAt ℝ partialValue (0, q) := by
    change AnalyticAt ℝ (ev ∘ fderiv ℝ F) (0, q)
    exact (ev.analyticAt _).comp hF.fderiv
  have hpartialBase : partialValue (0, q) = slope := by
    change fderiv ℝ F (0, q) (0, 1) = slope
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using hpartialApply
  have hpartialNe : ∀ᶠ z in nhds (0, q), partialValue z ≠ 0 :=
    hpartialAnalytic.continuousAt.eventually_ne
      (hpartialBase.trans_ne hslope)
  have hcurve : Tendsto (fun epsilon ↦ (epsilon, qBranch epsilon))
      (nhds 0) (nhds (0, q)) :=
    continuousAt_id.tendsto.prodMk_nhds hbranchTendsto
  have hFAt := hcurve.eventually hF.eventually_analyticAt
  have hpartialCurve := hcurve.eventually hpartialNe
  refine ⟨qBranch, hbranchBase, hbranchAnalytic, ?_⟩
  filter_upwards [hsolve, hFAt, hpartialCurve] with epsilon hsolveAt
      hanalyticAt hpartialAt
  constructor
  · change along (qBranch epsilon, epsilon) = 0
    simpa [F, qBranch, hzero] using hsolveAt
  · have hslice :=
      AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hanalyticAt
    have heq : partialValue (epsilon, qBranch epsilon) =
        deriv (fun q' ↦ along (q', epsilon)) (qBranch epsilon) := by
      simpa [partialValue, F, ContinuousLinearMap.comp_apply] using hslice
    exact heq ▸ hpartialAt

/-! ## normalized germ -/

/-- The exact analytic interface left after the normalized
tangent estimates. Its zero slice is tied to the actual characteristic
functional configuration, not to an unconstrained crossing
number. -/
structure SpectralNormalizedCriticalHopfGerm {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  criticalMap : ((ℝ × ℝ) × SpectralCriticalVariable) →
    SpectralCriticalVariable
  critical : ℝ × ℝ → SpectralCriticalVariable
  critical_analyticAt : AnalyticAt ℝ critical (source.parameter, 0)
  critical_zero : ∀ᶠ p in nhds (source.parameter, 0),
    criticalMap (p, critical p) = 0
  hopfFunctional : ((ℝ × ℝ) × SpectralCriticalVariable) → ℝ
  hopf_along_analyticAt : AnalyticAt ℝ
    (fun p ↦ hopfFunctional (p, critical p)) (source.parameter, 0)
  hopf_zeroSlice :
    (fun q ↦ hopfFunctional ((q, 0), critical (q, 0))) =ᶠ[
      nhds source.parameter] spectralHopfFunctionalInParameter source

/-- The normalized critical/Hopf germ has an analytic Hopf-zero branch on
which both the exact critical equations and the actual Hopf functional
vanish, while the Hopf derivative remains nonzero. -/
theorem SpectralNormalizedCriticalHopfGerm.exists_hopfZeroBranch
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralNormalizedCriticalHopfGerm source) :
    ∃ qBranch : ℝ → ℝ,
      qBranch 0 = source.parameter ∧
      AnalyticAt ℝ qBranch 0 ∧
      ∀ᶠ epsilon in nhds 0,
        germ.criticalMap
            ((qBranch epsilon, epsilon),
              germ.critical (qBranch epsilon, epsilon)) = 0 ∧
        germ.hopfFunctional
            ((qBranch epsilon, epsilon),
              germ.critical (qBranch epsilon, epsilon)) = 0 ∧
        deriv (fun q' ↦ germ.hopfFunctional
            ((q', epsilon), germ.critical (q', epsilon)))
          (qBranch epsilon) ≠ 0 := by
  let along : ℝ × ℝ → ℝ := fun p ↦
    germ.hopfFunctional (p, germ.critical p)
  have hzero : along (source.parameter, 0) = 0 := by
    exact germ.hopf_zeroSlice.self_of_nhds.trans
      (spectralHopfFunctionalInParameter_base source)
  have hsliceAnalytic : AnalyticAt ℝ (fun q ↦ along (q, 0))
      source.parameter := by
    have hcurve : AnalyticAt ℝ (fun q : ℝ ↦ (q, (0 : ℝ)))
        source.parameter := analyticAt_id.prod analyticAt_const
    exact germ.hopf_along_analyticAt.comp_of_eq hcurve rfl
  have hderiv : HasDerivAt (fun q ↦ along (q, 0))
      (deriv (spectralHopfFunctionalInParameter source)
        source.parameter) source.parameter := by
    have h := hsliceAnalytic.differentiableAt.hasDerivAt
    rw [germ.hopf_zeroSlice.deriv_eq] at h
    exact h
  rcases exists_spectralAnalyticHopfZeroBranch
      germ.hopf_along_analyticAt hzero hderiv
      (spectralHopfFunctionalInParameter_deriv_ne_zero source) with
    ⟨qBranch, hqBase, hqAnalytic, hhopf⟩
  have hcurve : Tendsto (fun epsilon ↦ (qBranch epsilon, epsilon))
      (nhds 0) (nhds (source.parameter, 0)) := by
    have hqTendsto : Tendsto qBranch (nhds 0) (nhds source.parameter) := by
      rw [← hqBase]
      exact hqAnalytic.continuousAt
    exact hqTendsto.prodMk_nhds continuousAt_id.tendsto
  have hcritical := hcurve.eventually germ.critical_zero
  refine ⟨qBranch, hqBase, hqAnalytic, ?_⟩
  filter_upwards [hcritical, hhopf] with epsilon hcriticalAt hhopfAt
  exact ⟨hcriticalAt, hhopfAt⟩

/-- In particular, the branch contains a finite positive inverse
distance. This is the form consumed when choosing the one-step successor. -/
theorem SpectralNormalizedCriticalHopfGerm.exists_positive_hopfPoint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralNormalizedCriticalHopfGerm source) :
    ∃ epsilon q : ℝ,
      0 < epsilon ∧
      germ.criticalMap ((q, epsilon), germ.critical (q, epsilon)) = 0 ∧
      germ.hopfFunctional ((q, epsilon), germ.critical (q, epsilon)) = 0 ∧
      deriv (fun q' ↦ germ.hopfFunctional
          ((q', epsilon), germ.critical (q', epsilon))) q ≠ 0 := by
  rcases germ.exists_hopfZeroBranch with
    ⟨qBranch, _hqBase, _hqAnalytic, hgood⟩
  have hwithin := hgood.filter_mono
    (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from inf_le_left)
  have hall : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < epsilon ∧
      germ.criticalMap
          ((qBranch epsilon, epsilon),
            germ.critical (qBranch epsilon, epsilon)) = 0 ∧
      germ.hopfFunctional
          ((qBranch epsilon, epsilon),
            germ.critical (qBranch epsilon, epsilon)) = 0 ∧
      deriv (fun q' ↦ germ.hopfFunctional
          ((q', epsilon), germ.critical (q', epsilon)))
        (qBranch epsilon) ≠ 0 := by
    filter_upwards [hwithin, self_mem_nhdsWithin] with epsilon hgoodAt heps
    exact ⟨heps, hgoodAt⟩
  rcases hall.exists with ⟨epsilon, hepsilon, hcritical, hhopf, hderiv⟩
  exact ⟨epsilon, qBranch epsilon, hepsilon, hcritical, hhopf, hderiv⟩

end

end ProofProject
