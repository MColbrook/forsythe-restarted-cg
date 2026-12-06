module

public import ProofProject.SpectralNormalizedElevationGeometry

@[expose] public section


/-!
# Zero-elevation germs for the normalization

The joint root branches used during one-step elevation are selected by an
implicit-function construction at the source parameter. This module gives
the stronger fact needed by the critical/Hopf argument: on the whole
`epsilon = 0` slice they agree, as germs in `q`, with the original labelled
root families. Pointwise agreement only at the base parameter is not enough
to transfer the Hopf derivative.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 1000000

/-- Every labelled source core root remains on the equality sheet throughout
the source parameter germ. -/
private theorem spectral_coreRoot_sheet_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) :
    ∀ᶠ q in nhds source.parameter,
      (source.P q).eval (source.germ.coreRoot q i) *
          (source.Q q).eval (source.germ.coreRoot q i) = source.C0 := by
  filter_upwards [source.parameterDomain_mem_nhds] with q hq
  have hDelta :
      (scalarHopfDelta source.germ.coreRoot q).eval
          (source.germ.coreRoot q i) = 0 := by
    simp only [scalarHopfDelta, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_eq_zero (i := i)
    · exact Finset.mem_univ i
    · simp
  have h := congrArg
    (fun p : ℝ[X] ↦ p.eval (source.germ.coreRoot q i))
    (source.factorization_on q hq)
  simp only [eval_sub, eval_mul, eval_C, hDelta, zero_mul] at h
  exact sub_eq_zero.mp h

/-- The selected core branches restrict to the original labelled core-root
germs on the zero-elevation slice. -/
theorem spectralParametricCoreRoot_zeroSlice_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun q ↦ spectralParametricCoreRoot source (q, 0)) =ᶠ[
      nhds source.parameter] source.germ.coreRoot := by
  suffices hall : ∀ᶠ q in nhds source.parameter, ∀ i,
      spectralParametricCoreRoot source (q, 0) i =
        source.germ.coreRoot q i by
    filter_upwards [hall] with q hq
    funext i
    exact hq i
  rw [Filter.eventually_all]
  intro i
  let fullIndex : Fin (2 * r) :=
    Fin.cast (by
      have hr := source.restart_ge_four
      omega) (Fin.castAdd (r - 2) i)
  let x := source.germ.coreRoot source.parameter i
  have hindex : source.scalarFactorAtParameter.root fullIndex = x := by
    simpa [fullIndex, x,
      ScalarEqualityFactorConfiguration.coreRoot] using
      source.scalarFactor_coreRoot i
  have hequalityIndex : source.equalityRoot fullIndex = x := by
    simpa [SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using hindex
  have hP : AnalyticAt ℝ (parameterizedPolynomialEval source.P)
      (source.parameter, x) := source.evalP_analyticAt x
  have hQ : AnalyticAt ℝ (parameterizedPolynomialEval source.Q)
      (source.parameter, x) := source.evalQ_analyticAt x
  have hroot : parameterizedPolynomialEval source.P
        (source.parameter, x) *
      parameterizedPolynomialEval source.Q (source.parameter, x) =
        (1 : ℝ) * source.C0 := by
    have h := source.scalarFactorAtParameter.root_eq fullIndex
    rw [hindex] at h
    simpa [parameterizedPolynomialEval, x,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using h
  have hsimple : deriv (fun t ↦
        parameterizedPolynomialEval source.P (source.parameter, t) *
          parameterizedPolynomialEval source.Q (source.parameter, t)) x ≠ 0 := by
    have h := source.scalarFactorAtParameter.root_simple fullIndex
    rw [hindex] at h
    simpa [parameterizedPolynomialEval, x,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using h
  have holdRoot : Tendsto (fun q ↦ source.germ.coreRoot q i)
      (nhds source.parameter) (nhds x) := by
    simpa only [ContinuousAt, x] using
      (source.coreRoot_analyticAt i).continuousAt
  have holdEquation : ∀ᶠ q in nhds source.parameter,
      parameterizedPolynomialEval source.P
          (q, source.germ.coreRoot q i) *
        parameterizedPolynomialEval source.Q
          (q, source.germ.coreRoot q i) =
        (1 : ℝ) * source.C0 := by
    simpa [parameterizedPolynomialEval] using
      spectral_coreRoot_sheet_eventually source i
  have hbranch :=
    oneStepParametricElevationRootBranch_zeroSlice_eventuallyEq
      hP hQ hroot hsimple (fun q ↦ source.germ.coreRoot q i)
        holdRoot holdEquation
  filter_upwards [hbranch] with q hq
  simpa only [spectralParametricCoreRoot,
    spectralParametricEqualityRoot,
    oneStepParametricElevationOldRootFamily, fullIndex,
    hequalityIndex] using hq

/-- The selected opposite-sheet branches restrict to the original external
root germs when the elevation parameter is zero. -/
theorem spectralParametricExternalRoot_zeroSlice_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun q ↦ spectralParametricExternalRoot source (q, 0)) =ᶠ[
      nhds source.parameter] source.germ.externalRoot := by
  suffices hall : ∀ᶠ q in nhds source.parameter, ∀ g,
      spectralParametricExternalRoot source (q, 0) g =
        source.germ.externalRoot q g by
    filter_upwards [hall] with q hq
    funext g
    exact hq g
  rw [Filter.eventually_all]
  intro g
  let x := source.germ.externalRoot source.parameter g
  have hP : AnalyticAt ℝ (parameterizedPolynomialEval source.P)
      (source.parameter, x) := source.evalP_analyticAt x
  have hQ : AnalyticAt ℝ (parameterizedPolynomialEval source.Q)
      (source.parameter, x) := source.evalQ_analyticAt x
  have hroot : parameterizedPolynomialEval source.P
        (source.parameter, x) *
      parameterizedPolynomialEval source.Q (source.parameter, x) =
        (-1 : ℝ) * source.C0 := by
    simpa [parameterizedPolynomialEval, x] using
      source.external_sheet_on source.parameter source.parameter_mem g
  have hsimple : deriv (fun t ↦
        parameterizedPolynomialEval source.P (source.parameter, t) *
          parameterizedPolynomialEval source.Q (source.parameter, t)) x ≠ 0 := by
    simpa [parameterizedPolynomialEval, x] using
      source.externalRoot_simple_on source.parameter source.parameter_mem g
  have holdRoot : Tendsto (fun q ↦ source.germ.externalRoot q g)
      (nhds source.parameter) (nhds x) := by
    simpa only [ContinuousAt, x] using
      (source.externalRoot_analyticAt g).continuousAt
  have holdEquation : ∀ᶠ q in nhds source.parameter,
      parameterizedPolynomialEval source.P
          (q, source.germ.externalRoot q g) *
        parameterizedPolynomialEval source.Q
          (q, source.germ.externalRoot q g) =
        (-1 : ℝ) * source.C0 := by
    filter_upwards [source.parameterDomain_mem_nhds] with q hq
    simpa [parameterizedPolynomialEval] using
      source.external_sheet_on q hq g
  have hbranch :=
    oneStepParametricElevationRootBranch_zeroSlice_eventuallyEq
      hP hQ hroot hsimple (fun q ↦ source.germ.externalRoot q g)
        holdRoot holdEquation
  filter_upwards [hbranch] with q hq
  simpa only [spectralParametricExternalRoot,
    oneStepParametricElevationOldRootFamily, x] using hq

@[simp] theorem spectralParametricNormalizedPValue_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a t : ℝ) :
    spectralParametricNormalizedPValue source ((q, a), 0) t =
      (source.P q).eval t := by
  simp [spectralParametricNormalizedPValue]

@[simp] theorem spectralParametricNormalizedQValue_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a t : ℝ) :
    spectralParametricNormalizedQValue source ((q, a), 0) t =
      (source.Q q).eval t := by
  simp [spectralParametricNormalizedQValue]

/-- Pointwise specialization of the normalized core factor, conditional only
on identification of the selected zero-slice core labels. -/
theorem spectralParametricNormalizedDeltaValue_zero_of_coreRoot_eq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a t : ℝ)
    (hcore : spectralParametricCoreRoot source (q, 0) =
      source.germ.coreRoot q) :
    spectralParametricNormalizedDeltaValue source ((q, a), 0) t =
      (scalarHopfDelta source.germ.coreRoot q).eval t := by
  have hexp : 2 * r - 1 ≠ 0 := by
    have hr := source.restart_ge_four
    omega
  simp [spectralParametricNormalizedDeltaValue,
    spectralParametricBoundedDeltaValue, scalarHopfDelta,
    eval_prod, hcore, hexp]

/-- The normalized core factor agrees on the complete zero-elevation germ,
uniformly in the recovery and evaluation variables. -/
theorem spectralParametricNormalizedDeltaValue_zero_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ q in nhds source.parameter, ∀ a t : ℝ,
      spectralParametricNormalizedDeltaValue source ((q, a), 0) t =
        (scalarHopfDelta source.germ.coreRoot q).eval t := by
  filter_upwards [spectralParametricCoreRoot_zeroSlice_eventuallyEq
    source] with q hcore
  intro a t
  exact spectralParametricNormalizedDeltaValue_zero_of_coreRoot_eq
    source q a t hcore

/-- Zero-slice specialization of the normalized normal coefficient. -/
theorem spectralParametricNormalizedNormalCoeff_zero_of_externalRoot_eq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2)
    (hroot : spectralParametricExternalRoot source (q, 0) g =
      source.germ.externalRoot q g) :
    spectralParametricNormalizedNormalCoeff source ((q, a), 0) g =
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
        q a g := by
  simp [spectralParametricNormalizedNormalCoeff,
    scalarHopfNormalCoeff, hroot]

/-- Zero-slice specialization of the normalized constant tangent
coordinate. -/
theorem spectralParametricNormalizedVC_zero_of_externalRoot_eq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2)
    (hroot : spectralParametricExternalRoot source (q, 0) g =
      source.germ.externalRoot q g) :
    spectralParametricNormalizedVC source ((q, a), 0) g =
      4 * ((source.P q).eval (source.germ.externalRoot q g) ^ 2 +
        source.C0) := by
  simp [spectralParametricNormalizedVC, hroot]

end

end ProofProject
