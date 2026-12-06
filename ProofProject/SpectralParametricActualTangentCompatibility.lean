module

public import ProofProject.SpectralAdaptedKernelCompatibility
public import ProofProject.SpectralGenericTangentColumn
public import ProofProject.SpectralParametricTangentCarrier

@[expose] public section


/-!
# Positive-elevation tangent compatibility

On the punctured regular locus, the analytic kernels are identified
with the ordinary reproducing polynomials of the appended phase
measure. This is the basis-independent bridge from the normalized carrier
to actual tangent columns.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- The joint `(q,epsilon)` implicit root branch, restricted to its base
`q`, is the same germ as the fixed-polynomial `epsilon` branch. This is
the local uniqueness bridge between the analytic carrier and the one-step successor. -/
theorem oneStepParametricElevationRootBranch_fixedParameter_eventuallyEq
    {evalP evalQ : ℝ × ℝ → ℝ} {P Q : ℝ[X]}
    {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hEvalP : ∀ t, evalP (q, t) = P.eval t)
    (hEvalQ : ∀ t, evalQ (q, t) = Q.eval t)
    (hroot : P.eval x * Q.eval x = sheet * C0)
    (hsimpleParam :
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0)
    (hsimpleFixed : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) :
    (fun epsilon ↦ oneStepParametricElevationRootBranch
        evalP evalQ C0 sheet q x hP hQ hsimpleParam (q, epsilon))
      =ᶠ[nhds 0]
    oneStepNormalizedElevationRootBranch
      P Q C0 sheet x hsimpleFixed := by
  let hf := oneStepParametricElevationSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  let branch := oneStepParametricElevationRootBranch
    evalP evalQ C0 sheet q x hP hQ hsimpleParam
  let fixed := oneStepNormalizedElevationRootBranch
    P Q C0 sheet x hsimpleFixed
  have hparameter : Tendsto (fun epsilon : ℝ ↦ (q, epsilon))
      (nhds 0) (nhds (q, 0)) :=
    continuousAt_const.prodMk continuousAt_id |>.tendsto
  have hfixed : Tendsto fixed (nhds 0) (nhds x) :=
    oneStepNormalizedElevationRootBranch_tendsto
      P Q C0 sheet x hsimpleFixed
  have hgraph : Tendsto (fun epsilon : ℝ ↦ ((q, epsilon), fixed epsilon))
      (nhds 0) (nhds ((q, 0), x)) := hparameter.prodMk_nhds hfixed
  have hiff := hgraph.eventually
    (hf.hasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (oneStepParametricElevationSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimpleParam))
  have hsolve := oneStepNormalizedElevationRootBranch_eventually_eq_zero
    hroot hsimpleFixed
  have hbase : oneStepParametricElevationSheetResidual
      evalP evalQ C0 sheet ((q, 0), x) = 0 := by
    rw [oneStepParametricElevationSheetResidual_zero,
      hEvalP, hEvalQ, hroot, sub_self]
  filter_upwards [hiff, hsolve] with epsilon hlocal hsolve
  have hpoint : oneStepParametricElevationSheetResidual
      evalP evalQ C0 sheet ((q, epsilon), fixed epsilon) = 0 := by
    rw [show oneStepParametricElevationSheetResidual
        evalP evalQ C0 sheet ((q, epsilon), fixed epsilon) =
      oneStepNormalizedElevationSheetResidual P Q C0 sheet
        (epsilon, fixed epsilon) by
          unfold oneStepParametricElevationSheetResidual
            oneStepNormalizedElevationSheetResidual
          dsimp only
          rw [hEvalP, hEvalQ]]
    exact hsolve
  have hselected := hlocal.mp (hpoint.trans hbase.symm)
  simpa [branch, fixed, oneStepParametricElevationRootBranch, hf] using
    hselected

/-- At the selected source parameter, all labelled parametric equality
roots agree for small `epsilon` with the fixed-polynomial root
continuations used to construct the positive successor. -/
theorem spectralParametricEqualityRoot_parameterSlice_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun epsilon ↦ spectralParametricEqualityRoot source
        (source.parameter, epsilon)) =ᶠ[nhds 0]
      oneStepNormalizedElevationOldRootFamily
        (source.P source.parameter) (source.Q source.parameter) source.C0 1
        source.equalityRoot source.scalarFactorAtParameter.root_simple := by
  suffices ∀ᶠ epsilon in nhds (0 : ℝ), ∀ i,
      spectralParametricEqualityRoot source
          (source.parameter, epsilon) i =
        oneStepNormalizedElevationOldRootFamily
          (source.P source.parameter) (source.Q source.parameter) source.C0 1
          source.equalityRoot source.scalarFactorAtParameter.root_simple
          epsilon i by
    filter_upwards [this] with epsilon hepsilon
    funext i
    exact hepsilon i
  rw [Filter.eventually_all]
  intro i
  have hsimpleParam : deriv (fun t ↦
      parameterizedPolynomialEval source.P (source.parameter, t) *
        parameterizedPolynomialEval source.Q (source.parameter, t))
      (source.equalityRoot i) ≠ 0 := by
    simpa [parameterizedPolynomialEval,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using source.scalarFactorAtParameter.root_simple i
  have hrootFixed : (source.P source.parameter).eval
        (source.equalityRoot i) *
      (source.Q source.parameter).eval (source.equalityRoot i) =
        (1 : ℝ) * source.C0 := by
    simpa [SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using source.scalarFactorAtParameter.root_eq i
  have hbranch :=
    oneStepParametricElevationRootBranch_fixedParameter_eventuallyEq
      (source.evalP_analyticAt (source.equalityRoot i))
      (source.evalQ_analyticAt (source.equalityRoot i))
      (P := source.P source.parameter) (Q := source.Q source.parameter)
      (C0 := source.C0) (sheet := 1) (q := source.parameter)
      (x := source.equalityRoot i)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      hrootFixed
      hsimpleParam (source.scalarFactorAtParameter.root_simple i)
  filter_upwards [hbranch] with epsilon hepsilon
  unfold spectralParametricEqualityRoot
    oneStepParametricElevationOldRootFamily
    oneStepNormalizedElevationOldRootFamily
  convert hepsilon using 1

/-- The core sublist therefore agrees with the continued core labels of the
fixed one-step successor on the same small punctured collar. -/
theorem spectralParametricCoreRoot_parameterSlice_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun epsilon ↦ spectralParametricCoreRoot source
        (source.parameter, epsilon)) =ᶠ[nhds 0]
      source.scalarFactorAtParameter.oneStepContinuedCoreRoot
        source.restart_ge_two := by
  filter_upwards [
    spectralParametricEqualityRoot_parameterSlice_eventuallyEq source]
      with epsilon hepsilon
  funext i
  unfold spectralParametricCoreRoot
    ScalarEqualityFactorConfiguration.oneStepContinuedCoreRoot
  rw [hepsilon]
  rfl

/-- At the selected source parameter, the two joint opposite-sheet branches
agree for small `epsilon` with the fixed-polynomial continuations used by the
common-scale external-root seed. -/
theorem spectralParametricExternalRoot_parameterSlice_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun epsilon ↦ spectralParametricExternalRoot source
        (source.parameter, epsilon)) =ᶠ[nhds 0]
      spectralFixedExternalElevationRoot source := by
  suffices ∀ᶠ epsilon in nhds (0 : ℝ), ∀ g,
      spectralParametricExternalRoot source
          (source.parameter, epsilon) g =
        spectralFixedExternalElevationRoot source epsilon g by
    filter_upwards [this] with epsilon hepsilon
    funext g
    exact hepsilon g
  rw [Filter.eventually_all]
  intro g
  have hsimpleParam : deriv (fun t ↦
      parameterizedPolynomialEval source.P (source.parameter, t) *
        parameterizedPolynomialEval source.Q (source.parameter, t))
      (source.germ.externalRoot source.parameter g) ≠ 0 := by
    simpa [parameterizedPolynomialEval] using
      source.externalRoot_simple_on source.parameter source.parameter_mem g
  have hrootFixed : (source.P source.parameter).eval
        (source.germ.externalRoot source.parameter g) *
      (source.Q source.parameter).eval
        (source.germ.externalRoot source.parameter g) =
        (-1 : ℝ) * source.C0 := by
    simpa using source.external_sheet_on source.parameter source.parameter_mem g
  have hbranch :=
    oneStepParametricElevationRootBranch_fixedParameter_eventuallyEq
      (source.evalP_analyticAt
        (source.germ.externalRoot source.parameter g))
      (source.evalQ_analyticAt
        (source.germ.externalRoot source.parameter g))
      (P := source.P source.parameter) (Q := source.Q source.parameter)
      (C0 := source.C0) (sheet := (-1 : ℝ)) (q := source.parameter)
      (x := source.germ.externalRoot source.parameter g)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      hrootFixed hsimpleParam
      (source.externalRoot_simple_on source.parameter source.parameter_mem g)
  filter_upwards [hbranch] with epsilon hepsilon
  unfold spectralParametricExternalRoot
    spectralFixedExternalElevationRoot
    oneStepParametricElevationOldRootFamily
    oneStepNormalizedElevationOldRootFamily
  convert hepsilon using 1

/-- The scaled displacement of the parametric right far root agrees, at the
selected `q`, with the displacement used by the one-step successor.
This is again an equality of germs forced by local IFT uniqueness. -/
theorem spectralParametricRightNewRootDisplacement_parameterSlice_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun epsilon ↦
      spectralParametricRightNewRootDisplacement source
        (source.parameter, epsilon)) =ᶠ[nhds 0]
      oneStepRightNewRootDisplacement source.restart_ge_two
        (source.P_monic_on source.parameter source.parameter_mem)
        (source.Q_monic_on source.parameter source.parameter_mem)
        source.C0 1 := by
  let homP := spectralParametricHomogenizedEvalP source
  let homQ := spectralParametricHomogenizedEvalQ source
  let hP := spectralParametricHomogenizedEvalP_analyticAt source 1
  let hQ := spectralParametricHomogenizedEvalQ_analyticAt source 1
  let hP1 := spectralParametricHomogenizedEvalP_base source 1
  let hQ1 := spectralParametricHomogenizedEvalQ_base source 1
  let hf := oneStepParametricRightNewRootResidual_analyticAt
    source.restart_ge_two (C0 := source.C0) (sheet := 1)
      (y := (1 : ℝ) * source.C0) hP hQ
  let param := spectralParametricRightNewRootDisplacement source
  let fixed := oneStepRightNewRootDisplacement source.restart_ge_two
    (source.P_monic_on source.parameter source.parameter_mem)
    (source.Q_monic_on source.parameter source.parameter_mem)
    source.C0 1
  have hparameter : Tendsto
      (fun epsilon : ℝ ↦ (source.parameter, epsilon))
      (nhds 0) (nhds (source.parameter, 0)) :=
    continuousAt_const.prodMk continuousAt_id |>.tendsto
  have hfixed : Tendsto fixed (nhds 0)
      (nhds ((1 : ℝ) * source.C0)) := by
    simpa [fixed] using oneStepRightNewRootDisplacement_tendsto
      source.restart_ge_two
      (source.P_monic_on source.parameter source.parameter_mem)
      (source.Q_monic_on source.parameter source.parameter_mem)
      source.C0 1
  have hgraph : Tendsto
      (fun epsilon : ℝ ↦
        ((source.parameter, epsilon), fixed epsilon))
      (nhds 0)
        (nhds ((source.parameter, 0), (1 : ℝ) * source.C0)) :=
    hparameter.prodMk_nhds hfixed
  have hiff := hgraph.eventually
    (hf.hasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (oneStepParametricRightNewRootResidual_partial_isInvertible
        source.restart_ge_two (C0 := source.C0) (sheet := 1)
        hP hQ hP1 hQ1))
  have hsolve := oneStepRightNewRootDisplacement_eventually_eq_zero
    source.restart_ge_two
    (source.P_monic_on source.parameter source.parameter_mem)
    (source.Q_monic_on source.parameter source.parameter_mem)
    source.C0 1
  have hbase : oneStepParametricRightNewRootResidual r homP homQ
      source.C0 1
        ((source.parameter, 0), (1 : ℝ) * source.C0) = 0 := by
    rw [oneStepParametricRightNewRootResidual_zero source.restart_ge_two
      homP homQ source.C0 1 source.parameter
        ((1 : ℝ) * source.C0) hP1 hQ1]
    ring
  filter_upwards [hiff, hsolve] with epsilon hlocal hsolve
  have hpoint : oneStepParametricRightNewRootResidual r homP homQ
      source.C0 1 ((source.parameter, epsilon), fixed epsilon) = 0 := by
    rw [show oneStepParametricRightNewRootResidual r homP homQ
          source.C0 1 ((source.parameter, epsilon), fixed epsilon) =
        oneStepRightNewRootResidual r (source.P source.parameter)
          (source.Q source.parameter) source.C0 1
          (epsilon, fixed epsilon) by
      unfold oneStepParametricRightNewRootResidual
        oneStepRightNewRootResidual homP homQ
        spectralParametricHomogenizedEvalP
        spectralParametricHomogenizedEvalQ
      rfl]
    exact hsolve
  have hselected := hlocal.mp (hpoint.trans hbase.symm)
  change param (source.parameter, epsilon) = fixed epsilon
  unfold param spectralParametricRightNewRootDisplacement
    oneStepParametricRightNewRootDisplacement
  convert hselected using 1

/-- Consequently the actual right far-root coordinates agree on the same
small punctured collar. -/
theorem spectralParametricRightNewRoot_parameterSlice_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun epsilon ↦ spectralParametricRightNewRoot source
        (source.parameter, epsilon)) =ᶠ[nhds 0]
      oneStepRightNewRoot source.restart_ge_two
        (source.P_monic_on source.parameter source.parameter_mem)
        (source.Q_monic_on source.parameter source.parameter_mem)
        source.C0 1 := by
  filter_upwards [
    spectralParametricRightNewRootDisplacement_parameterSlice_eventuallyEq
      source] with epsilon hepsilon
  unfold spectralParametricRightNewRoot oneStepRightNewRoot
  rw [hepsilon]

/-- If a retained positive successor is chosen at a scale where the two
local-uniqueness identifications hold, then its complete core list is
the bounded parametric core followed by the parametric right root.
-/
theorem PositiveScalarPhaseElevationWitness.target_coreRoot_eq_parametric
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (scalar : PositiveScalarPhaseElevationWitness
      source.positiveScalarPhaseAtParameter)
    (epsilon : ℝ)
    (hdistance : scalar.distance = epsilon⁻¹)
    (hcore : spectralParametricCoreRoot source
        (source.parameter, epsilon) =
      source.scalarFactorAtParameter.oneStepContinuedCoreRoot
        source.restart_ge_two epsilon)
    (hright : spectralParametricRightNewRoot source
        (source.parameter, epsilon) =
      oneStepRightNewRoot source.restart_ge_two
        (source.P_monic_on source.parameter source.parameter_mem)
        (source.Q_monic_on source.parameter source.parameter_mem)
        source.C0 1 epsilon) :
    scalar.target.factor.coreRoot (by
        have hr := source.restart_ge_four
        omega) =
      Fin.snoc (spectralParametricCoreRoot source
          (source.parameter, epsilon))
        (spectralParametricRightNewRoot source
          (source.parameter, epsilon)) := by
  let data := source.scalarFactorAtParameter
  have htarget (i : Fin (r + 3)) :
      scalar.target.factor.coreRoot (by
          have hr := source.restart_ge_four
          omega) i =
        (Fin.snoc (data.oneStepContinuedCoreRoot source.restart_ge_two epsilon)
          (oneStepRightNewRoot source.restart_ge_two data.P_monic data.Q_monic
            data.C0 1 epsilon) : Fin ((r + 2) + 1) → ℝ)
          (Fin.cast (show r + 3 = (r + 2) + 1 by omega) i) := by
    unfold ScalarEqualityFactorConfiguration.coreRoot
    rw [scalar.target_root_eq]
    rw [hdistance, inv_inv]
    have h := oneStepFactorPartitionedMinusSheetRoots_core_eq
      source.restart_ge_two data.P_monic data.Q_monic data.C0 data.root
        data.root_simple epsilon i
    dsimp [data,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter] at h
    change oneStepFactorPartitionedMinusSheetRoots
        source.positiveScalarPhaseAtParameter.degree_ge_two
        source.positiveScalarPhaseAtParameter.factor.P_monic
        source.positiveScalarPhaseAtParameter.factor.Q_monic
        source.positiveScalarPhaseAtParameter.factor.C0
        source.positiveScalarPhaseAtParameter.factor.root
        source.positiveScalarPhaseAtParameter.factor.root_simple epsilon _ = _
    dsimp [SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter,
      data]
    unfold ScalarEqualityFactorConfiguration.oneStepContinuedCoreRoot
    convert h using 1
    congr 1
  funext i
  rw [htarget i]
  induction i using Fin.lastCases with
  | cast i =>
      simp only [Fin.cast_eq_self, Fin.snoc_castSucc]
      change source.scalarFactorAtParameter.oneStepContinuedCoreRoot
          source.restart_ge_two epsilon i =
        spectralParametricCoreRoot source
          (source.parameter, epsilon) i
      exact congrFun hcore.symm i
  | last =>
      simp only [Fin.cast_eq_self, Fin.snoc_last]
      change oneStepRightNewRoot source.restart_ge_two
          (source.P_monic_on source.parameter source.parameter_mem)
          (source.Q_monic_on source.parameter source.parameter_mem)
          source.C0 1 epsilon =
        spectralParametricRightNewRoot source
          (source.parameter, epsilon)
      exact hright.symm

theorem spectralParametricOldKernelBasis_eq_adapted
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t : ℝ) (j : Fin r) (hepsilon : epsilon ≠ 0) :
    spectralParametricOldKernelBasis source ((q, a), epsilon) t j =
      adaptedPolynomialBasisEvaluation r
        (spectralParametricRightNewRoot source (q, epsilon)) t
        (Sum.inl j) := by
  rw [spectralParametricOldKernelBasis]
  rw [spectralParametricRightInverseScale_eq_inv
    source q a epsilon hepsilon]
  simp only [adaptedPolynomialBasisEvaluation, Sum.elim_inl]
  rw [div_eq_mul_inv]
  ring

theorem spectralParametricLiteralKernelGramP_eq_adaptedSnoc
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0) :
    spectralParametricLiteralKernelGramP source ((q, a), epsilon) =
      adaptedSnocOldGram r
        (spectralParametricCoreRoot source (q, epsilon))
        (fun i ↦ spectralParametricLiteralBoundedPhaseWeightP
          source i ((q, a), epsilon))
        (spectralParametricRightNewRoot source (q, epsilon)) := by
  ext j k
  unfold spectralParametricLiteralKernelGramP
    spectralParametricBoundedKernelGram adaptedSnocOldGram
  apply Finset.sum_congr rfl
  intro i _hi
  rw [spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon _ j hepsilon,
    spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon _ k hepsilon]

theorem spectralParametricLiteralKernelGramQ_eq_adaptedSnoc
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0) :
    spectralParametricLiteralKernelGramQ source ((q, a), epsilon) =
      adaptedSnocOldGram r
        (spectralParametricCoreRoot source (q, epsilon))
        (fun i ↦ spectralParametricLiteralBoundedPhaseWeightQ
          source i ((q, a), epsilon))
        (spectralParametricRightNewRoot source (q, epsilon)) := by
  ext j k
  unfold spectralParametricLiteralKernelGramQ
    spectralParametricBoundedKernelGram adaptedSnocOldGram
  apply Finset.sum_congr rfl
  intro i _hi
  rw [spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon _ j hepsilon,
    spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon _ k hepsilon]

theorem spectralParametricLiteralKernelCrossP_eq_adaptedSnoc
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0) :
    spectralParametricLiteralKernelCrossP source ((q, a), epsilon) =
      adaptedSnocCross r
        (spectralParametricCoreRoot source (q, epsilon))
        (fun i ↦ spectralParametricLiteralBoundedPhaseWeightP
          source i ((q, a), epsilon))
        (spectralParametricRightNewRoot source (q, epsilon)) := by
  funext j
  unfold spectralParametricLiteralKernelCrossP adaptedSnocCross
  apply Finset.sum_congr rfl
  intro i _hi
  rw [spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon _ j hepsilon]
  simp only [adaptedPolynomialBasisEvaluation, Sum.elim_inr]

theorem spectralParametricLiteralKernelCrossQ_eq_adaptedSnoc
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0) :
    spectralParametricLiteralKernelCrossQ source ((q, a), epsilon) =
      adaptedSnocCross r
        (spectralParametricCoreRoot source (q, epsilon))
        (fun i ↦ spectralParametricLiteralBoundedPhaseWeightQ
          source i ((q, a), epsilon))
        (spectralParametricRightNewRoot source (q, epsilon)) := by
  funext j
  unfold spectralParametricLiteralKernelCrossQ adaptedSnocCross
  apply Finset.sum_congr rfl
  intro i _hi
  rw [spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon _ j hepsilon]
  simp only [adaptedPolynomialBasisEvaluation, Sum.elim_inr]

theorem spectralParametricLiteralKernelLastP_eq_adaptedSnoc
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) :
    spectralParametricLiteralKernelLastP source ((q, a), epsilon) =
      adaptedSnocLast r
        (spectralParametricCoreRoot source (q, epsilon))
        (fun i ↦ spectralParametricLiteralBoundedPhaseWeightP
          source i ((q, a), epsilon))
        (spectralParametricRightNewRoot source (q, epsilon))
        (spectralParametricFarPhaseWeightP source
          ((q, a), epsilon)) := by
  simp [spectralParametricLiteralKernelLastP, adaptedSnocLast,
    adaptedPolynomialBasisEvaluation]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← pow_mul]
  congr 2
  omega

theorem spectralParametricLiteralKernelLastQ_eq_adaptedSnoc
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) :
    spectralParametricLiteralKernelLastQ source ((q, a), epsilon) =
      adaptedSnocLast r
        (spectralParametricCoreRoot source (q, epsilon))
        (fun i ↦ spectralParametricLiteralBoundedPhaseWeightQ
          source i ((q, a), epsilon))
        (spectralParametricRightNewRoot source (q, epsilon))
        (spectralParametricFarPhaseWeightQ source
          ((q, a), epsilon)) := by
  simp [spectralParametricLiteralKernelLastQ, adaptedSnocLast,
    adaptedPolynomialBasisEvaluation]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← pow_mul]
  congr 2
  omega

def spectralParametricLiteralFullCoreRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q epsilon : ℝ) : Fin (r + 3) → ℝ :=
  adaptedSnocRoot (spectralParametricCoreRoot source (q, epsilon))
    (spectralParametricRightNewRoot source (q, epsilon))

def spectralParametricLiteralFullPhaseWeightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) : Fin (r + 3) → ℝ :=
  adaptedSnocWeight
    (fun i ↦ spectralParametricLiteralBoundedPhaseWeightP
      source i ((q, a), epsilon))
    (spectralParametricFarPhaseWeightP source ((q, a), epsilon))

def spectralParametricLiteralFullPhaseWeightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) : Fin (r + 3) → ℝ :=
  adaptedSnocWeight
    (fun i ↦ spectralParametricLiteralBoundedPhaseWeightQ
      source i ((q, a), epsilon))
    (spectralParametricFarPhaseWeightQ source ((q, a), epsilon))

theorem SpectralElevatableHopfConfiguration.restart_succ_ge_two
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    2 ≤ r + 1 := by
  have hr := source.restart_ge_four
  omega

theorem PositiveScalarPhaseElevationWitness.target_coreRoot_eq_parametricLiteral
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (scalar : PositiveScalarPhaseElevationWitness
      source.positiveScalarPhaseAtParameter)
    (epsilon : ℝ)
    (hdistance : scalar.distance = epsilon⁻¹)
    (hcore : spectralParametricCoreRoot source
        (source.parameter, epsilon) =
      source.scalarFactorAtParameter.oneStepContinuedCoreRoot
        source.restart_ge_two epsilon)
    (hright : spectralParametricRightNewRoot source
        (source.parameter, epsilon) =
      oneStepRightNewRoot source.restart_ge_two
        (source.P_monic_on source.parameter source.parameter_mem)
        (source.Q_monic_on source.parameter source.parameter_mem)
        source.C0 1 epsilon) :
    scalar.target.factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source
        source.parameter epsilon := by
  simpa [spectralParametricLiteralFullCoreRoot, adaptedSnocRoot] using
    scalar.target_coreRoot_eq_parametric source epsilon hdistance hcore hright

/-- The nodal weight at the node appended to a finite list is the product
of the inverse gaps from that node to the old list. -/
theorem lagrange_nodalWeight_fin_snoc_last_eq_prod
    {n : ℕ} (v : Fin n → ℝ) (x : ℝ) :
    Lagrange.nodalWeight Finset.univ (Fin.snoc v x) (Fin.last n) =
      ∏ i : Fin n, (x - v i)⁻¹ := by
  unfold Lagrange.nodalWeight
  rw [Fin.univ_castSuccEmb]
  simp

/-- Once the successor polynomial and core labels agree with the punctured
parametric chart, its actual `P`-phase weights are the full
bounded-plus-far weight list used by the analytic kernel. -/
theorem spectralParametricTargetPhaseWeightP_eq_literalFull
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ)
    (target : PositiveScalarPhaseConfiguration (r + 1))
    (hQ : target.factor.Q =
      oneStepElevatedQ epsilon⁻¹ (source.Q q))
    (hcore : target.factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source q epsilon) :
    target.factor.phaseWeightP source.restart_succ_ge_two a =
      spectralParametricLiteralFullPhaseWeightP source q a epsilon := by
  funext i
  rw [target.factor.phaseWeightP_eq_nodalWeight]
  rw [hcore, hQ]
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightP, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_castSucc, Fin.lastCases_castSucc]
      unfold spectralParametricLiteralBoundedPhaseWeightP
        oneStepElevatedQ
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring
  | last =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightP, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_last, Fin.lastCases_last]
      rw [lagrange_nodalWeight_fin_snoc_last_eq_prod]
      unfold spectralParametricFarPhaseWeightP oneStepElevatedQ
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring

/-- The corresponding phase-list identification for `Q`. -/
theorem spectralParametricTargetPhaseWeightQ_eq_literalFull
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ)
    (target : PositiveScalarPhaseConfiguration (r + 1))
    (hP : target.factor.P =
      oneStepElevatedP epsilon⁻¹ (source.P q))
    (hcore : target.factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source q epsilon) :
    target.factor.phaseWeightQ source.restart_succ_ge_two a =
      spectralParametricLiteralFullPhaseWeightQ source q a epsilon := by
  funext i
  rw [target.factor.phaseWeightQ_eq_nodalWeight]
  rw [hcore, hP]
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightQ, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_castSucc, Fin.lastCases_castSucc]
      unfold spectralParametricLiteralBoundedPhaseWeightQ
        oneStepElevatedP
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring
  | last =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightQ, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_last, Fin.lastCases_last]
      rw [lagrange_nodalWeight_fin_snoc_last_eq_prod]
      unfold spectralParametricFarPhaseWeightQ oneStepElevatedP
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring

/-- A positive one-step successor chosen inside the common
parametric root-matching collar. This retains all polynomial, recovery,
core-label, and phase-weight identities needed by the tangent
compatibility theorem. -/
structure SpectralParametricMatchedElevationWitness {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  scalar : PositiveScalarPhaseElevationWitness
    source.positiveScalarPhaseAtParameter
  target_P_eq : scalar.target.factor.P =
    oneStepElevatedP epsilon⁻¹ (source.P source.parameter)
  target_Q_eq : scalar.target.factor.Q =
    oneStepElevatedQ epsilon⁻¹ (source.Q source.parameter)
  target_C0_eq : scalar.target.factor.C0 =
    oneStepElevatedC epsilon⁻¹ source.C0
  target_recovery_eq : scalar.target.recovery =
    source.germ.recovery source.parameter
  target_core_eq :
    scalar.target.factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source
        source.parameter epsilon
  target_phaseP_eq :
    scalar.target.factor.phaseWeightP source.restart_succ_ge_two
        (source.germ.recovery source.parameter) =
      spectralParametricLiteralFullPhaseWeightP source source.parameter
        (source.germ.recovery source.parameter) epsilon
  target_phaseQ_eq :
    scalar.target.factor.phaseWeightQ source.restart_succ_ge_two
        (source.germ.recovery source.parameter) =
      spectralParametricLiteralFullPhaseWeightQ source source.parameter
        (source.germ.recovery source.parameter) epsilon

/-- Every Hopf configuration has an exact positive scalar
successor whose labels and weights agree with the analytic
`epsilon` chart. -/
theorem SpectralElevatableHopfConfiguration.exists_parametricMatchedElevation
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralParametricMatchedElevationWitness source) := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hscalar := source.positiveScalarPhaseAtParameter.elevationWitness_eventually
  have hcore :=
    (spectralParametricCoreRoot_parameterSlice_eventuallyEq source
      ).filter_mono hwithin
  have hright :=
    (spectralParametricRightNewRoot_parameterSlice_eventuallyEq source
      ).filter_mono hwithin
  have hall : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∃ scalar : PositiveScalarPhaseElevationWitness
          source.positiveScalarPhaseAtParameter,
        scalar.distance = epsilon⁻¹) ∧
      spectralParametricCoreRoot source
          (source.parameter, epsilon) =
        source.scalarFactorAtParameter.oneStepContinuedCoreRoot
          source.restart_ge_two epsilon ∧
      spectralParametricRightNewRoot source
          (source.parameter, epsilon) =
        oneStepRightNewRoot source.restart_ge_two
          (source.P_monic_on source.parameter source.parameter_mem)
          (source.Q_monic_on source.parameter source.parameter_mem)
          source.C0 1 epsilon ∧
      0 < epsilon := by
    filter_upwards [hscalar, hcore, hright, self_mem_nhdsWithin] with
      epsilon hscalar hcore hright hepsilon
    exact ⟨hscalar, hcore, hright, hepsilon⟩
  rcases hall.exists with
    ⟨epsilon, ⟨scalar, hdistance⟩, hcore, hright, hepsilon⟩
  have hP : scalar.target.factor.P =
      oneStepElevatedP epsilon⁻¹ (source.P source.parameter) := by
    calc
      scalar.target.factor.P = oneStepElevatedP scalar.distance
          source.positiveScalarPhaseAtParameter.factor.P := scalar.target_P_eq
      _ = oneStepElevatedP epsilon⁻¹ (source.P source.parameter) := by
        rw [hdistance]
        rfl
  have hQ : scalar.target.factor.Q =
      oneStepElevatedQ epsilon⁻¹ (source.Q source.parameter) := by
    calc
      scalar.target.factor.Q = oneStepElevatedQ scalar.distance
          source.positiveScalarPhaseAtParameter.factor.Q := scalar.target_Q_eq
      _ = oneStepElevatedQ epsilon⁻¹ (source.Q source.parameter) := by
        rw [hdistance]
        rfl
  have hC0 : scalar.target.factor.C0 =
      oneStepElevatedC epsilon⁻¹ source.C0 := by
    calc
      scalar.target.factor.C0 = oneStepElevatedC scalar.distance
          source.positiveScalarPhaseAtParameter.factor.C0 := scalar.target_C0_eq
      _ = oneStepElevatedC epsilon⁻¹ source.C0 := by
        rw [hdistance]
        rfl
  have hcore' := scalar.target_coreRoot_eq_parametricLiteral source epsilon
    hdistance hcore hright
  have hphaseP :=
    spectralParametricTargetPhaseWeightP_eq_literalFull source
      source.parameter (source.germ.recovery source.parameter) epsilon
      scalar.target hQ hcore'
  have hphaseQ :=
    spectralParametricTargetPhaseWeightQ_eq_literalFull source
      source.parameter (source.germ.recovery source.parameter) epsilon
      scalar.target hP hcore'
  exact ⟨{
    epsilon := epsilon
    epsilon_pos := hepsilon
    scalar := scalar
    target_P_eq := hP
    target_Q_eq := hQ
    target_C0_eq := hC0
    target_recovery_eq := scalar.target_recovery_eq
    target_core_eq := hcore'
    target_phaseP_eq := hphaseP
    target_phaseQ_eq := hphaseQ }⟩

/-- The strengthened one-scale witness needed by the actual column.
Besides root/weight matching, it retains every punctured-locus
denominator and both opposite-sheet identities. -/
structure SpectralParametricActualColumnElevationWitness {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  matched : SpectralParametricMatchedElevationWitness source
  target_P_recovery_ne : matched.scalar.target.factor.P.eval
      (source.germ.recovery source.parameter) ≠ 0
  target_Q_recovery_ne : matched.scalar.target.factor.Q.eval
      (source.germ.recovery source.parameter) ≠ 0
  external_sheet : ∀ g : Fin 2,
    matched.scalar.target.factor.P.eval
          (spectralParametricExternalRoot source
            (source.parameter, matched.epsilon) g) *
        matched.scalar.target.factor.Q.eval
          (spectralParametricExternalRoot source
            (source.parameter, matched.epsilon) g) =
      -matched.scalar.target.factor.C0
  external_recovery_ne : ∀ g : Fin 2,
    spectralParametricExternalRoot source
        (source.parameter, matched.epsilon) g ≠
      source.germ.recovery source.parameter
  right_pos : 0 < spectralParametricRightNewRoot source
      (source.parameter, matched.epsilon)
  gramP_ne : (spectralParametricBoundedKernelGramP source
      ((source.parameter, source.germ.recovery source.parameter),
        matched.epsilon)).det ≠ 0
  schurP_ne : spectralParametricScaledKernelSchurDenominatorP source
      ((source.parameter, source.germ.recovery source.parameter),
        matched.epsilon) ≠ 0
  gramQ_ne : (spectralParametricBoundedKernelGramQ source
      ((source.parameter, source.germ.recovery source.parameter),
        matched.epsilon)).det ≠ 0
  schurQ_ne : spectralParametricScaledKernelSchurDenominatorQ source
      ((source.parameter, source.germ.recovery source.parameter),
        matched.epsilon) ≠ 0

private theorem spectralAnalyticAt_matrixDet_actualCompatibility
    {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro sigma _hsigma
  exact analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _hi ↦ hA (sigma i) i)

/-- The bounded Gram blocks and the two scaled Schur complements are all
non-singular on one common `epsilon`-collar through the selected source
parameter and recovery coordinate. -/
theorem spectralParametricKernelRegular_parameterSlice_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ epsilon in nhds (0 : ℝ),
      (spectralParametricBoundedKernelGramP source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon)).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorP source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon) ≠ 0 ∧
      (spectralParametricBoundedKernelGramQ source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon)).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorQ source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon) ≠ 0 := by
  let base : (ℝ × ℝ) × ℝ :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  let curve : ℝ → (ℝ × ℝ) × ℝ := fun epsilon ↦
    ((source.parameter, source.germ.recovery source.parameter), epsilon)
  have hcurve : Tendsto curve (nhds 0) (nhds base) := by
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  have hdetPAnalytic : AnalyticAt ℝ (fun qae ↦
      (spectralParametricBoundedKernelGramP source qae).det) base := by
    apply spectralAnalyticAt_matrixDet_actualCompatibility
    intro i j
    exact spectralParametricBoundedKernelGramP_analyticAt source
      (source.germ.recovery source.parameter) i j
  have hdetQAnalytic : AnalyticAt ℝ (fun qae ↦
      (spectralParametricBoundedKernelGramQ source qae).det) base := by
    apply spectralAnalyticAt_matrixDet_actualCompatibility
    intro i j
    exact spectralParametricBoundedKernelGramQ_analyticAt source
      (source.germ.recovery source.parameter) i j
  have hdetPBase :
      (spectralParametricBoundedKernelGramP source base).det ≠ 0 := by
    dsimp only [base]
    rw [spectralParametricBoundedKernelGramP_base]
    exact spectralCoreMomentGramP_det_ne_zero source
  have hdetQBase :
      (spectralParametricBoundedKernelGramQ source base).det ≠ 0 := by
    dsimp only [base]
    rw [spectralParametricBoundedKernelGramQ_base]
    exact spectralCoreMomentGramQ_det_ne_zero source
  have hdenPBase :
      spectralParametricScaledKernelSchurDenominatorP source base ≠ 0 := by
    dsimp only [base]
    rw [spectralParametricScaledKernelSchurDenominatorP_base]
    exact source.C0_pos.ne'
  have hdenQBase :
      spectralParametricScaledKernelSchurDenominatorQ source base ≠ 0 := by
    dsimp only [base]
    rw [spectralParametricScaledKernelSchurDenominatorQ_base]
    norm_num
  filter_upwards [hcurve.eventually
      (hdetPAnalytic.continuousAt.eventually_ne hdetPBase),
    hcurve.eventually
      ((spectralParametricScaledKernelSchurDenominatorP_analyticAt source
        ).continuousAt.eventually_ne hdenPBase),
    hcurve.eventually
      (hdetQAnalytic.continuousAt.eventually_ne hdetQBase),
    hcurve.eventually
      ((spectralParametricScaledKernelSchurDenominatorQ_analyticAt source
        ).continuousAt.eventually_ne hdenQBase)] with
      epsilon hGP hDP hGQ hDQ
  exact ⟨hGP, hDP, hGQ, hDQ⟩

/-- The scalar positivity collar, the joint root-identification collar, and
the analytic kernel regular locus admit one common positive inverse
distance.  At that exact scale the opposite-sheet branches are the actual
external roots of the retained successor. -/
theorem SpectralElevatableHopfConfiguration.exists_actualColumnElevation
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralParametricActualColumnElevationWitness source) := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hseed := source.externalElevationSeed_eventually
  have hcore :=
    (spectralParametricCoreRoot_parameterSlice_eventuallyEq source
      ).filter_mono hwithin
  have hright :=
    (spectralParametricRightNewRoot_parameterSlice_eventuallyEq source
      ).filter_mono hwithin
  have hexternal :=
    (spectralParametricExternalRoot_parameterSlice_eventuallyEq source
      ).filter_mono hwithin
  have hregular :=
    (spectralParametricKernelRegular_parameterSlice_eventually source
      ).filter_mono hwithin
  have hrightPos :=
    (oneStepRightNewRoot_tendsto_atTop source.restart_ge_two
      (source.P_monic_on source.parameter source.parameter_mem)
      (source.Q_monic_on source.parameter source.parameter_mem)
      source.C0 1).eventually_gt_atTop 0
  have hall : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∃ seed : SpectralExternalRootElevationSeed source,
        seed.inverseDistance = epsilon) ∧
      spectralParametricCoreRoot source
          (source.parameter, epsilon) =
        source.scalarFactorAtParameter.oneStepContinuedCoreRoot
          source.restart_ge_two epsilon ∧
      spectralParametricRightNewRoot source
          (source.parameter, epsilon) =
        oneStepRightNewRoot source.restart_ge_two
          (source.P_monic_on source.parameter source.parameter_mem)
          (source.Q_monic_on source.parameter source.parameter_mem)
          source.C0 1 epsilon ∧
      spectralParametricExternalRoot source
          (source.parameter, epsilon) =
        spectralFixedExternalElevationRoot source epsilon ∧
      ((spectralParametricBoundedKernelGramP source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon)).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorP source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon) ≠ 0 ∧
      (spectralParametricBoundedKernelGramQ source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon)).det ≠ 0 ∧
      spectralParametricScaledKernelSchurDenominatorQ source
        ((source.parameter, source.germ.recovery source.parameter),
          epsilon) ≠ 0) ∧
      0 < oneStepRightNewRoot source.restart_ge_two
        (source.P_monic_on source.parameter source.parameter_mem)
        (source.Q_monic_on source.parameter source.parameter_mem)
        source.C0 1 epsilon := by
    filter_upwards [hseed, hcore, hright, hexternal, hregular,
      hrightPos] with epsilon hseed hcore hright hexternal hregular hrightPos
    exact ⟨hseed, hcore, hright, hexternal, hregular, hrightPos⟩
  rcases hall.exists with
    ⟨epsilon, ⟨seed, hseed⟩, hcore, hright, hexternal,
      ⟨hGP, hDP, hGQ, hDQ⟩, hrightPos⟩
  have hepsilon : 0 < epsilon := by
    rw [← hseed]
    exact seed.inverseDistance_pos
  have hdistance : seed.scalar.distance = epsilon⁻¹ := by
    rw [← hseed]
    exact seed.distance_eq
  have hP : seed.scalar.target.factor.P =
      oneStepElevatedP epsilon⁻¹ (source.P source.parameter) := by
    calc
      seed.scalar.target.factor.P = oneStepElevatedP seed.scalar.distance
          source.positiveScalarPhaseAtParameter.factor.P :=
        seed.scalar.target_P_eq
      _ = oneStepElevatedP epsilon⁻¹ (source.P source.parameter) := by
        rw [hdistance]
        rfl
  have hQ : seed.scalar.target.factor.Q =
      oneStepElevatedQ epsilon⁻¹ (source.Q source.parameter) := by
    calc
      seed.scalar.target.factor.Q = oneStepElevatedQ seed.scalar.distance
          source.positiveScalarPhaseAtParameter.factor.Q :=
        seed.scalar.target_Q_eq
      _ = oneStepElevatedQ epsilon⁻¹ (source.Q source.parameter) := by
        rw [hdistance]
        rfl
  have hC0 : seed.scalar.target.factor.C0 =
      oneStepElevatedC epsilon⁻¹ source.C0 := by
    calc
      seed.scalar.target.factor.C0 = oneStepElevatedC seed.scalar.distance
          source.positiveScalarPhaseAtParameter.factor.C0 :=
        seed.scalar.target_C0_eq
      _ = oneStepElevatedC epsilon⁻¹ source.C0 := by
        rw [hdistance]
        rfl
  have hcore' := seed.scalar.target_coreRoot_eq_parametricLiteral source
    epsilon hdistance hcore hright
  have hphaseP :=
    spectralParametricTargetPhaseWeightP_eq_literalFull source
      source.parameter (source.germ.recovery source.parameter) epsilon
      seed.scalar.target hQ hcore'
  have hphaseQ :=
    spectralParametricTargetPhaseWeightQ_eq_literalFull source
      source.parameter (source.germ.recovery source.parameter) epsilon
      seed.scalar.target hP hcore'
  let matched : SpectralParametricMatchedElevationWitness source :=
    { epsilon := epsilon
      epsilon_pos := hepsilon
      scalar := seed.scalar
      target_P_eq := hP
      target_Q_eq := hQ
      target_C0_eq := hC0
      target_recovery_eq := seed.scalar.target_recovery_eq
      target_core_eq := hcore'
      target_phaseP_eq := hphaseP
      target_phaseQ_eq := hphaseQ }
  have hexternal' : spectralParametricExternalRoot source
      (source.parameter, epsilon) = seed.externalRoot := by
    rw [seed.externalRoot_eq, hseed]
    exact hexternal
  have haDistance : source.germ.recovery source.parameter < epsilon⁻¹ := by
    rw [← hdistance]
    exact seed.recovery_lt_distance
  have hPa : seed.scalar.target.factor.P.eval
      (source.germ.recovery source.parameter) ≠ 0 := by
    rw [hP]
    unfold oneStepElevatedP
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt haDistance))
      source.P_recovery_ne
  have hQa : seed.scalar.target.factor.Q.eval
      (source.germ.recovery source.parameter) ≠ 0 := by
    rw [hQ]
    unfold oneStepElevatedQ
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero
      (sub_ne_zero.mpr (ne_of_lt (haDistance.trans (lt_add_one epsilon⁻¹))))
      source.Q_recovery_ne
  have hextSheet : ∀ g : Fin 2,
      seed.scalar.target.factor.P.eval
            (spectralParametricExternalRoot source
              (source.parameter, epsilon) g) *
          seed.scalar.target.factor.Q.eval
            (spectralParametricExternalRoot source
              (source.parameter, epsilon) g) =
        -seed.scalar.target.factor.C0 := by
    intro g
    rw [hP, hQ, hC0, congrFun hexternal' g]
    simpa [hdistance] using seed.external_sheet g
  have hextRecovery : ∀ g : Fin 2,
      spectralParametricExternalRoot source
          (source.parameter, epsilon) g ≠
        source.germ.recovery source.parameter := by
    intro g
    rw [congrFun hexternal' g]
    exact seed.external_recovery_ne g
  have hparamRightPos : 0 < spectralParametricRightNewRoot source
      (source.parameter, epsilon) := by
    rw [hright]
    exact hrightPos
  exact ⟨{
    matched := matched
    target_P_recovery_ne := hPa
    target_Q_recovery_ne := hQa
    external_sheet := hextSheet
    external_recovery_ne := hextRecovery
    right_pos := hparamRightPos
    gramP_ne := hGP
    schurP_ne := hDP
    gramQ_ne := hGQ
    schurQ_ne := hDQ }⟩

theorem spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t : ℝ) (hepsilon : epsilon ≠ 0) :
    spectralParametricNormalizedPValue source ((q, a), epsilon) t =
      -epsilon *
        (oneStepElevatedP epsilon⁻¹ (source.P q)).eval t := by
  unfold spectralParametricNormalizedPValue oneStepElevatedP
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  field_simp [hepsilon]
  ring

/-- On the punctured regular locus, the analytic `P` kernel is any
degree-`≤r` polynomial with the appended-measure reproducing
moments. -/
theorem spectralParametricKernelExtensionP_eq_reproducingPolynomial
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t g : ℝ) (K : ℝ[X])
    (hepsilon : epsilon ≠ 0)
    (hQdeg : (source.Q q).natDegree ≤ r)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hrightGap : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j)
    (hrightZero : spectralParametricRightNewRoot source
      (q, epsilon) ≠ 0)
    (hG : (spectralParametricBoundedKernelGramP source
      ((q, a), epsilon)).det ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorP source
      ((q, a), epsilon) ≠ 0)
    (hdetMonomial : (finiteMomentGram (r + 1)
      (spectralParametricLiteralFullCoreRoot source q epsilon)
      (spectralParametricLiteralFullPhaseWeightP source
        q a epsilon)).det ≠ 0)
    (hKdegree : K.natDegree < r + 1)
    (hKmoment : ∀ j : Fin (r + 1),
      ∑ i, spectralParametricLiteralFullPhaseWeightP source
          q a epsilon i *
        K.eval (spectralParametricLiteralFullCoreRoot source
          q epsilon i) *
        spectralParametricLiteralFullCoreRoot source
          q epsilon i ^ (j : ℕ) = g ^ (j : ℕ)) :
    spectralParametricKernelExtensionP source
        ((q, a), epsilon) t g = K.eval t := by
  let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  let bounded := fun i ↦
    spectralParametricLiteralBoundedPhaseWeightP source i qae
  let far := spectralParametricFarPhaseWeightP source qae
  obtain ⟨hGram, hCross, hLast⟩ :=
    spectralParametricKernelBlockDataP_eq_literal
      source q a epsilon hepsilon hQdeg hrootInjective hrightGap
  have hsigma : reproducingKernelSchurScalar
      (spectralParametricLiteralKernelGramP source qae)
      (spectralParametricLiteralKernelCrossP source qae)
      (spectralParametricLiteralKernelLastP source qae) ≠ 0 := by
    rw [← hGram, ← hCross, ← hLast,
      spectralParametricKernelSchurScalarP_eq_pow_mul_denominator]
    exact mul_ne_zero (pow_ne_zero _ hepsilon) hden
  have hLiteralGram :
      (spectralParametricLiteralKernelGramP source qae).det ≠ 0 := by
    rw [← hGram]
    exact hG
  have hLiteralBlock :
      (reproducingKernelBlockGram
        (spectralParametricLiteralKernelGramP source qae)
        (spectralParametricLiteralKernelCrossP source qae)
        (spectralParametricLiteralKernelLastP source qae)).det ≠ 0 :=
    reproducingKernelBlockGram_det_ne_zero _ _ _ hLiteralGram hsigma
  have hdetBasis : (finiteBasisGram
      (adaptedSnocWeight bounded far)
      (fun i ↦ adaptedPolynomialBasisEvaluation r right
        (adaptedSnocRoot root right i))).det ≠ 0 := by
    rw [finiteBasisGram_adaptedSnoc_eq_block
      r root bounded right far hrightZero]
    rw [← spectralParametricLiteralKernelGramP_eq_adaptedSnoc
        source q a epsilon hepsilon,
      ← spectralParametricLiteralKernelCrossP_eq_adaptedSnoc
        source q a epsilon hepsilon,
      ← spectralParametricLiteralKernelLastP_eq_adaptedSnoc
        source q a epsilon]
    exact hLiteralBlock
  have hOldEval (u : ℝ) :
      spectralParametricOldKernelEvaluation source qae u =
        fun j ↦ adaptedPolynomialBasisEvaluation r right u (Sum.inl j) := by
    funext j
    exact spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon u j hepsilon
  have hLiteral : spectralParametricLiteralKernelValueP source
      qae t g = K.eval t := by
    unfold spectralParametricLiteralKernelValueP
    dsimp only
    rw [spectralParametricLiteralKernelGramP_eq_adaptedSnoc
        source q a epsilon hepsilon,
      spectralParametricLiteralKernelCrossP_eq_adaptedSnoc
        source q a epsilon hepsilon,
      spectralParametricLiteralKernelLastP_eq_adaptedSnoc
        source q a epsilon,
      hOldEval t, hOldEval g]
    exact reproducingKernelBlockValue_adaptedSnoc_eq_polynomial_eval
      r root bounded right far g t K hrightZero hdetBasis
      (by simpa [spectralParametricLiteralFullCoreRoot,
          spectralParametricLiteralFullPhaseWeightP,
          root, right, bounded, far, qae] using hdetMonomial)
      hKdegree (by simpa [spectralParametricLiteralFullCoreRoot,
          spectralParametricLiteralFullPhaseWeightP,
          root, right, bounded, far, qae] using hKmoment)
  rw [← spectralParametricLiteralKernelValueP_eq_extension
    source q a epsilon t g hepsilon hQdeg hrootInjective hrightGap hG hden]
  exact hLiteral

/-- The corresponding punctured-locus identification for the `Q` phase. -/
theorem spectralParametricKernelExtensionQ_eq_reproducingPolynomial
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t g : ℝ) (K : ℝ[X])
    (hepsilon : epsilon ≠ 0)
    (hPdeg : (source.P q).natDegree ≤ r)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hrightGap : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j)
    (hrightZero : spectralParametricRightNewRoot source
      (q, epsilon) ≠ 0)
    (hG : (spectralParametricBoundedKernelGramQ source
      ((q, a), epsilon)).det ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorQ source
      ((q, a), epsilon) ≠ 0)
    (hdetMonomial : (finiteMomentGram (r + 1)
      (spectralParametricLiteralFullCoreRoot source q epsilon)
      (spectralParametricLiteralFullPhaseWeightQ source
        q a epsilon)).det ≠ 0)
    (hKdegree : K.natDegree < r + 1)
    (hKmoment : ∀ j : Fin (r + 1),
      ∑ i, spectralParametricLiteralFullPhaseWeightQ source
          q a epsilon i *
        K.eval (spectralParametricLiteralFullCoreRoot source
          q epsilon i) *
        spectralParametricLiteralFullCoreRoot source
          q epsilon i ^ (j : ℕ) = g ^ (j : ℕ)) :
    spectralParametricKernelExtensionQ source
        ((q, a), epsilon) t g = K.eval t := by
  let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  let bounded := fun i ↦
    spectralParametricLiteralBoundedPhaseWeightQ source i qae
  let far := spectralParametricFarPhaseWeightQ source qae
  obtain ⟨hGram, hCross, hLast⟩ :=
    spectralParametricKernelBlockDataQ_eq_literal
      source q a epsilon hepsilon hPdeg hrootInjective hrightGap
  have hsigma : reproducingKernelSchurScalar
      (spectralParametricLiteralKernelGramQ source qae)
      (spectralParametricLiteralKernelCrossQ source qae)
      (spectralParametricLiteralKernelLastQ source qae) ≠ 0 := by
    rw [← hGram, ← hCross, ← hLast,
      spectralParametricKernelSchurScalarQ_eq_mul_denominator]
    exact mul_ne_zero hepsilon hden
  have hLiteralGram :
      (spectralParametricLiteralKernelGramQ source qae).det ≠ 0 := by
    rw [← hGram]
    exact hG
  have hLiteralBlock :
      (reproducingKernelBlockGram
        (spectralParametricLiteralKernelGramQ source qae)
        (spectralParametricLiteralKernelCrossQ source qae)
        (spectralParametricLiteralKernelLastQ source qae)).det ≠ 0 :=
    reproducingKernelBlockGram_det_ne_zero _ _ _ hLiteralGram hsigma
  have hdetBasis : (finiteBasisGram
      (adaptedSnocWeight bounded far)
      (fun i ↦ adaptedPolynomialBasisEvaluation r right
        (adaptedSnocRoot root right i))).det ≠ 0 := by
    rw [finiteBasisGram_adaptedSnoc_eq_block
      r root bounded right far hrightZero]
    rw [← spectralParametricLiteralKernelGramQ_eq_adaptedSnoc
        source q a epsilon hepsilon,
      ← spectralParametricLiteralKernelCrossQ_eq_adaptedSnoc
        source q a epsilon hepsilon,
      ← spectralParametricLiteralKernelLastQ_eq_adaptedSnoc
        source q a epsilon]
    exact hLiteralBlock
  have hOldEval (u : ℝ) :
      spectralParametricOldKernelEvaluation source qae u =
        fun j ↦ adaptedPolynomialBasisEvaluation r right u (Sum.inl j) := by
    funext j
    exact spectralParametricOldKernelBasis_eq_adapted
      source q a epsilon u j hepsilon
  have hLiteral : spectralParametricLiteralKernelValueQ source
      qae t g = K.eval t := by
    unfold spectralParametricLiteralKernelValueQ
    dsimp only
    rw [spectralParametricLiteralKernelGramQ_eq_adaptedSnoc
        source q a epsilon hepsilon,
      spectralParametricLiteralKernelCrossQ_eq_adaptedSnoc
        source q a epsilon hepsilon,
      spectralParametricLiteralKernelLastQ_eq_adaptedSnoc
        source q a epsilon,
      hOldEval t, hOldEval g]
    exact reproducingKernelBlockValue_adaptedSnoc_eq_polynomial_eval
      r root bounded right far g t K hrightZero hdetBasis
      (by simpa [spectralParametricLiteralFullCoreRoot,
          spectralParametricLiteralFullPhaseWeightQ,
          root, right, bounded, far, qae] using hdetMonomial)
      hKdegree (by simpa [spectralParametricLiteralFullCoreRoot,
          spectralParametricLiteralFullPhaseWeightQ,
          root, right, bounded, far, qae] using hKmoment)
  rw [← spectralParametricLiteralKernelValueQ_eq_extension
    source q a epsilon t g hepsilon hPdeg hrootInjective hrightGap hG hden]
  exact hLiteral

/-- First positive-elevation column bridge. Once a successor factor configuration has the parametric core labels and phase
weights, the analytic carrier kernels are its actual `KP/KQ` polynomials;
the two normalized returned jets have exactly the scaling of the
actual tangent-construction polynomials. -/
theorem exists_spectralParametricActualTangentColumnCompatibility
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (g : Fin 2)
    (target : PositiveScalarPhaseConfiguration (r + 1))
    (normal : ℝ) (tangent : Fin ((r + 1) - 1) → ℝ)
    (hq : q ∈ source.parameterDomain)
    (hepsilon : epsilon ≠ 0)
    (htargetRecovery : target.recovery = a)
    (hP : target.factor.P =
      oneStepElevatedP epsilon⁻¹ (source.P q))
    (hQ : target.factor.Q =
      oneStepElevatedQ epsilon⁻¹ (source.Q q))
    (hC0 : target.factor.C0 =
      oneStepElevatedC epsilon⁻¹ source.C0)
    (hcore : target.factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source q epsilon)
    (hconstruction : IsScalarHopfTangentConstruction
      source.restart_succ_ge_two target.factor.P target.factor.Q
      target.factor.C0 (target.factor.delta source.restart_succ_ge_two) a
      (spectralParametricExternalRoot source (q, epsilon) g)
      normal tangent)
    (hPa : target.factor.P.eval a ≠ 0)
    (hQa : target.factor.Q.eval a ≠ 0)
    (hcoreA : ∀ i,
      target.factor.coreRoot source.restart_succ_ge_two i ≠ a)
    (hproduct : target.factor.P.eval
          (spectralParametricExternalRoot source (q, epsilon) g) *
        target.factor.Q.eval
          (spectralParametricExternalRoot source (q, epsilon) g) =
      -target.factor.C0)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hrightGap : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j)
    (hrightZero : spectralParametricRightNewRoot source
      (q, epsilon) ≠ 0)
    (hGP : (spectralParametricBoundedKernelGramP source
      ((q, a), epsilon)).det ≠ 0)
    (hDP : spectralParametricScaledKernelSchurDenominatorP source
      ((q, a), epsilon) ≠ 0)
    (hGQ : (spectralParametricBoundedKernelGramQ source
      ((q, a), epsilon)).det ≠ 0)
    (hDQ : spectralParametricScaledKernelSchurDenominatorQ source
      ((q, a), epsilon) ≠ 0) :
    ∃ w : ScalarHopfTangentRateWitness source.restart_succ_ge_two
        target.factor.P target.factor.Q target.factor.C0
        (target.factor.delta source.restart_succ_ge_two) a
        (spectralParametricExternalRoot source (q, epsilon) g)
        normal tangent,
      ∀ t : ℝ,
        spectralParametricKernelExtensionP source
            ((q, a), epsilon) t
              (spectralParametricExternalRoot source (q, epsilon) g) =
            w.KP.eval t ∧
        spectralParametricKernelExtensionQ source
            ((q, a), epsilon) t
              (spectralParametricExternalRoot source (q, epsilon) g) =
            w.KQ.eval t ∧
        spectralParametricNormalizedTangentPValue source
            ((q, a), epsilon) g t =
          -epsilon * w.pPolynomial.eval t ∧
        spectralParametricNormalizedTangentQValue source
            ((q, a), epsilon) g t =
          -(epsilon / (1 + epsilon)) * w.qPolynomial.eval t := by
  let x := spectralParametricExternalRoot source (q, epsilon) g
  have hdegree : target.degree_ge_two = source.restart_succ_ge_two :=
    Subsingleton.elim _ _
  have hdetP : (finiteMomentGram (r + 1)
      (target.factor.coreRoot source.restart_succ_ge_two)
      (target.factor.phaseWeightP source.restart_succ_ge_two a)).det ≠ 0 := by
    rw [← hdegree, ← htargetRecovery]
    exact target.phaseP_momentGram_det_ne_zero
  have hdetQ : (finiteMomentGram (r + 1)
      (target.factor.coreRoot source.restart_succ_ge_two)
      (target.factor.phaseWeightQ source.restart_succ_ge_two a)).det ≠ 0 := by
    rw [← hdegree, ← htargetRecovery]
    exact target.phaseQ_momentGram_det_ne_zero
  have hphaseP := spectralParametricTargetPhaseWeightP_eq_literalFull
    source q a epsilon target hQ hcore
  have hphaseQ := spectralParametricTargetPhaseWeightQ_eq_literalFull
    source q a epsilon target hP hcore
  obtain ⟨w, hKPdegree, hKQdegree, hKPmoment, hKQmoment⟩ :=
    exists_tangentRateWitness_with_reproducingMoments
      source.restart_succ_ge_two target.factor a x normal tangent
      hconstruction hPa hQa hcoreA hproduct hdetP hdetQ
  have hdetPLiteral : (finiteMomentGram (r + 1)
      (spectralParametricLiteralFullCoreRoot source q epsilon)
      (spectralParametricLiteralFullPhaseWeightP source
        q a epsilon)).det ≠ 0 := by
    rw [← hcore, ← hphaseP]
    exact hdetP
  have hdetQLiteral : (finiteMomentGram (r + 1)
      (spectralParametricLiteralFullCoreRoot source q epsilon)
      (spectralParametricLiteralFullPhaseWeightQ source
        q a epsilon)).det ≠ 0 := by
    rw [← hcore, ← hphaseQ]
    exact hdetQ
  have hKPmomentLiteral : ∀ j : Fin (r + 1),
      ∑ i, spectralParametricLiteralFullPhaseWeightP source
          q a epsilon i *
        w.KP.eval (spectralParametricLiteralFullCoreRoot source
          q epsilon i) *
        spectralParametricLiteralFullCoreRoot source
          q epsilon i ^ (j : ℕ) = x ^ (j : ℕ) := by
    rw [← hcore, ← hphaseP]
    exact hKPmoment
  have hKQmomentLiteral : ∀ j : Fin (r + 1),
      ∑ i, spectralParametricLiteralFullPhaseWeightQ source
          q a epsilon i *
        w.KQ.eval (spectralParametricLiteralFullCoreRoot source
          q epsilon i) *
        spectralParametricLiteralFullCoreRoot source
          q epsilon i ^ (j : ℕ) = x ^ (j : ℕ) := by
    rw [← hcore, ← hphaseQ]
    exact hKQmoment
  have hPdeg : (source.P q).natDegree ≤ r :=
    (source.P_monic_on q hq).natDegree_eq.le
  have hQdeg : (source.Q q).natDegree ≤ r :=
    (source.Q_monic_on q hq).natDegree_eq.le
  have hKernelP (t : ℝ) :
      spectralParametricKernelExtensionP source
          ((q, a), epsilon) t x = w.KP.eval t :=
    spectralParametricKernelExtensionP_eq_reproducingPolynomial
      source q a epsilon t x w.KP hepsilon hQdeg hrootInjective
      hrightGap hrightZero hGP hDP hdetPLiteral hKPdegree
      hKPmomentLiteral
  have hKernelQ (t : ℝ) :
      spectralParametricKernelExtensionQ source
          ((q, a), epsilon) t x = w.KQ.eval t :=
    spectralParametricKernelExtensionQ_eq_reproducingPolynomial
      source q a epsilon t x w.KQ hepsilon hPdeg hrootInjective
      hrightGap hrightZero hGQ hDQ hdetQLiteral hKQdegree
      hKQmomentLiteral
  refine ⟨w, ?_⟩
  intro t
  refine ⟨hKernelP t, hKernelQ t, ?_, ?_⟩
  · unfold spectralParametricNormalizedTangentPValue
    dsimp only
    change (-4) * spectralParametricNormalizedPValue source
        ((q, a), epsilon) x *
          spectralParametricKernelExtensionP source
            ((q, a), epsilon) t x = -epsilon * w.pPolynomial.eval t
    rw [hKernelP t,
      spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
        source q a epsilon x hepsilon,
      ← hP]
    simp only [ScalarHopfTangentRateWitness.pPolynomial, eval_mul, eval_C]
    ring
  · unfold spectralParametricNormalizedTangentQValue
    dsimp only
    change 4 / (1 + epsilon) *
        spectralParametricNormalizedPValue source
          ((q, a), epsilon) x *
          spectralParametricKernelExtensionQ source
            ((q, a), epsilon) t x =
          -(epsilon / (1 + epsilon)) * w.qPolynomial.eval t
    rw [hKernelQ t,
      spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
        source q a epsilon x hepsilon,
      ← hP]
    simp only [ScalarHopfTangentRateWitness.qPolynomial, eval_mul, eval_C]
    ring

end

end ProofProject
