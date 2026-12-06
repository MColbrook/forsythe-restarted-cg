module

public import ProofProject.SpectralDisplacedAnalyticFullRootGerm
public import ProofProject.AnalyticImplicitFunctionLocalUniqueness

@[expose] public section


/-!
# Identifying displaced and normalized parametric root branches

The positive Hopf point retains the original normalized root branches on a
full neighborhood of the displaced point. Local implicit-function
uniqueness therefore identifies those branches with the newly recentered
elevated-polynomial roots.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 2000000

/-- At the fixed positive scale, the normalized parametric sheet equation
is exactly the elevated-polynomial sheet equation, uniformly in the
nearby family parameter. -/
theorem SpectralPositiveHopfElevationPoint.literal_sheet_of_normalized_at
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (q sheet x : ℝ)
    (hnormalized : oneStepParametricElevationSheetResidual
      (parameterizedPolynomialEval source.P)
      (parameterizedPolynomialEval source.Q) source.C0 sheet
      ((q, point.epsilon), x) = 0) :
    (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval x *
        (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval x =
      sheet * oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  have hepsilon : point.epsilon ≠ 0 := point.epsilon_pos.ne'
  have hone : 1 + point.epsilon ≠ 0 := by
    linarith [point.epsilon_pos]
  unfold oneStepParametricElevationSheetResidual
    parameterizedPolynomialEval at hnormalized
  unfold oneStepElevatedP oneStepElevatedQ oneStepElevatedC
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  field_simp [hepsilon, hone] at hnormalized ⊢
  nlinarith

/-- The old normalized equality-root branches, restricted to the selected
positive scale, remain equality-sheet roots near the displaced
parameter. -/
theorem SpectralPositiveHopfElevationPoint.literal_oldEquality_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    ∀ᶠ q in nhds point.parameter, ∀ i,
      (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval
            (spectralParametricEqualityRoot source
              (q, point.epsilon) i) *
          (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval
            (spectralParametricEqualityRoot source
              (q, point.epsilon) i) =
        oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  have hpair : Tendsto (fun q : ℝ ↦ (q, point.epsilon))
      (nhds point.parameter) (nhds (point.parameter, point.epsilon)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  filter_upwards [hpair.eventually point.equality_sheet_eventually] with q hq
  intro i
  simpa using point.literal_sheet_of_normalized_at q 1 _ (hq i)

/-- Each old normalized equality-root coordinate is analytic after fixing
the selected positive scale. -/
theorem SpectralPositiveHopfElevationPoint.oldEqualityRoot_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (i : Fin (2 * r)) :
    AnalyticAt ℝ (fun q ↦ spectralParametricEqualityRoot source
      (q, point.epsilon) i) point.parameter := by
  let proj : (Fin (2 * r) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) i
  have hcoord : AnalyticAt ℝ
      (proj ∘ spectralParametricEqualityRoot source)
      (point.parameter, point.epsilon) :=
    (proj.analyticAt _).comp point.equality_root_analyticAt_at_point
  have hpair : AnalyticAt ℝ (fun q : ℝ ↦ (q, point.epsilon))
      point.parameter := analyticAt_id.prod analyticAt_const
  exact hcoord.comp (f := fun q : ℝ ↦ (q, point.epsilon)) hpair

/-- A recentered equality-root coordinate agrees locally with an
old normalized parametric coordinate whenever their selected labels agree.
This is the branch-identification step needed to compare the normalized
carrier with the displaced scalar successor. -/
theorem SpectralDisplacedAnalyticRootGerm.root_eventuallyEq_oldParametric
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (j : Fin (2 * (r + 1))) (i : Fin (2 * r))
    (hlabel : point.successorEqualityRoot j =
      spectralParametricEqualityRoot source
        (point.parameter, point.epsilon) i) :
    (fun q ↦ germ.root q j) =ᶠ[nhds point.parameter]
      fun q ↦ spectralParametricEqualityRoot source
        (q, point.epsilon) i := by
  let x₀ := point.successorEqualityRoot j
  let f : ℝ × ℝ → ℝ := fun qt ↦
    spectralElevatedEvalP source point.epsilon⁻¹ qt *
      spectralElevatedEvalQ source point.epsilon⁻¹ qt -
        oneStepElevatedC point.epsilon⁻¹ source.C0
  have hf : AnalyticAt ℝ f (point.parameter, x₀) := by
    exact ((point.elevatedEvalP_analyticAt x₀).mul
      (point.elevatedEvalQ_analyticAt x₀)).sub analyticAt_const
  have hpartial : (fderiv ℝ f (point.parameter, x₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
    rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
    simpa [f, x₀, spectralElevatedEvalP,
      spectralElevatedEvalQ] using point.successorRoot_simple j
  let proj : (Fin (2 * (r + 1)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  have hgerm : AnalyticAt ℝ (fun q ↦ germ.root q j) point.parameter := by
    change AnalyticAt ℝ (proj ∘ germ.root) point.parameter
    exact (proj.analyticAt _).comp germ.root_analyticAt
  have hgermBase : germ.root point.parameter j = x₀ := by
    rw [congrFun germ.root_at_parameter]
  have hparam : AnalyticAt ℝ
      (fun q ↦ spectralParametricEqualityRoot source
        (q, point.epsilon) i) point.parameter :=
    point.oldEqualityRoot_analyticAt i
  have hparamBase : spectralParametricEqualityRoot source
      (point.parameter, point.epsilon) i = x₀ := hlabel.symm
  have hfBase : f (point.parameter, x₀) = 0 := by
    have hroot := point.successorRoot_eq j
    simpa [f, x₀, spectralElevatedEvalP,
      spectralElevatedEvalQ] using sub_eq_zero.mpr hroot
  have hgermSolve : ∀ᶠ q in nhds point.parameter,
      f (q, germ.root q j) = f (point.parameter, x₀) := by
    filter_upwards [germ.sheet_eventually] with q hq
    rw [hfBase]
    simpa [f, spectralElevatedEvalP,
      spectralElevatedEvalQ] using sub_eq_zero.mpr (hq j)
  have hparamSolve : ∀ᶠ q in nhds point.parameter,
      f (q, spectralParametricEqualityRoot source
        (q, point.epsilon) i) = f (point.parameter, x₀) := by
    filter_upwards [point.literal_oldEquality_sheet_eventually] with q hq
    rw [hfBase]
    simpa [f, spectralElevatedEvalP,
      spectralElevatedEvalQ] using sub_eq_zero.mpr (hq i)
  exact AnalyticAt.implicitFunctionOfProdDomain_eventuallyEq
    hf hpartial hgerm hgermBase hparam hparamBase hgermSolve hparamSolve

/-- Local uniqueness against an arbitrary analytic equality-sheet branch.
This form is used for the two new roots, whose normalized construction is
different from the old-root IFT but whose selected roots are simple. -/
theorem SpectralDisplacedAnalyticRootGerm.root_eventuallyEq_branch
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (j : Fin (2 * (r + 1))) (branch : ℝ → ℝ)
    (hbranch : AnalyticAt ℝ branch point.parameter)
    (hlabel : branch point.parameter = point.successorEqualityRoot j)
    (hsheet : ∀ᶠ q in nhds point.parameter,
      (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval (branch q) *
          (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval (branch q) =
        oneStepElevatedC point.epsilon⁻¹ source.C0) :
    (fun q ↦ germ.root q j) =ᶠ[nhds point.parameter] branch := by
  let x₀ := point.successorEqualityRoot j
  let f : ℝ × ℝ → ℝ := fun qt ↦
    spectralElevatedEvalP source point.epsilon⁻¹ qt *
      spectralElevatedEvalQ source point.epsilon⁻¹ qt -
        oneStepElevatedC point.epsilon⁻¹ source.C0
  have hf : AnalyticAt ℝ f (point.parameter, x₀) := by
    exact ((point.elevatedEvalP_analyticAt x₀).mul
      (point.elevatedEvalQ_analyticAt x₀)).sub analyticAt_const
  have hpartial : (fderiv ℝ f (point.parameter, x₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
    rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
    simpa [f, x₀, spectralElevatedEvalP,
      spectralElevatedEvalQ] using point.successorRoot_simple j
  let proj : (Fin (2 * (r + 1)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  have hgerm : AnalyticAt ℝ (fun q ↦ germ.root q j) point.parameter := by
    change AnalyticAt ℝ (proj ∘ germ.root) point.parameter
    exact (proj.analyticAt _).comp germ.root_analyticAt
  have hgermBase : germ.root point.parameter j = x₀ := by
    rw [congrFun germ.root_at_parameter]
  have hfBase : f (point.parameter, x₀) = 0 := by
    have hroot := point.successorRoot_eq j
    simpa [f, x₀, spectralElevatedEvalP,
      spectralElevatedEvalQ] using sub_eq_zero.mpr hroot
  have hgermSolve : ∀ᶠ q in nhds point.parameter,
      f (q, germ.root q j) = f (point.parameter, x₀) := by
    filter_upwards [germ.sheet_eventually] with q hq
    rw [hfBase]
    simpa [f, spectralElevatedEvalP,
      spectralElevatedEvalQ] using sub_eq_zero.mpr (hq j)
  have hbranchSolve : ∀ᶠ q in nhds point.parameter,
      f (q, branch q) = f (point.parameter, x₀) := by
    filter_upwards [hsheet] with q hq
    rw [hfBase]
    simpa [f, spectralElevatedEvalP,
      spectralElevatedEvalQ] using sub_eq_zero.mpr hq
  exact AnalyticAt.implicitFunctionOfProdDomain_eventuallyEq
    hf hpartial hgerm hgermBase hbranch hlabel hgermSolve hbranchSolve

theorem SpectralPositiveHopfElevationPoint.leftNewRoot_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    AnalyticAt ℝ (fun q ↦ spectralParametricLeftNewRoot source
      (q, point.epsilon)) point.parameter := by
  have hpair : AnalyticAt ℝ (fun q : ℝ ↦ (q, point.epsilon))
      point.parameter := analyticAt_id.prod analyticAt_const
  have hdisp := point.left_new_root_displacement_analyticAt_at_point.comp
    (f := fun q : ℝ ↦ (q, point.epsilon)) hpair
  unfold spectralParametricLeftNewRoot
  have h :=
    ((analyticAt_const : AnalyticAt ℝ
      (fun _ : ℝ ↦ point.epsilon⁻¹) point.parameter).add
      ((analyticAt_const : AnalyticAt ℝ
        (fun _ : ℝ ↦ point.epsilon ^ (2 * r - 2)) point.parameter).mul
        hdisp))
  have heq :
      (fun q : ℝ ↦ point.epsilon⁻¹ +
        point.epsilon ^ (2 * r - 2) *
          spectralParametricLeftNewRootDisplacement source
            (q, point.epsilon)) =
      (fun _ : ℝ ↦ point.epsilon⁻¹) +
        (fun _ : ℝ ↦ point.epsilon ^ (2 * r - 2)) *
          (spectralParametricLeftNewRootDisplacement source ∘
            fun q : ℝ ↦ (q, point.epsilon)) := by
    funext q
    rfl
  rw [heq]
  exact h

theorem SpectralPositiveHopfElevationPoint.rightNewRoot_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    AnalyticAt ℝ (fun q ↦ spectralParametricRightNewRoot source
      (q, point.epsilon)) point.parameter := by
  have hpair : AnalyticAt ℝ (fun q : ℝ ↦ (q, point.epsilon))
      point.parameter := analyticAt_id.prod analyticAt_const
  have hdisp := point.right_new_root_displacement_analyticAt_at_point.comp
    (f := fun q : ℝ ↦ (q, point.epsilon)) hpair
  unfold spectralParametricRightNewRoot
  have h :=
    (((analyticAt_const : AnalyticAt ℝ
      (fun _ : ℝ ↦ point.epsilon⁻¹) point.parameter).add
        (analyticAt_const : AnalyticAt ℝ
          (fun _ : ℝ ↦ (1 : ℝ)) point.parameter)).add
      ((analyticAt_const : AnalyticAt ℝ
        (fun _ : ℝ ↦ point.epsilon ^ (2 * r - 2)) point.parameter).mul
        hdisp))
  have heq :
      (fun q : ℝ ↦ point.epsilon⁻¹ + 1 +
        point.epsilon ^ (2 * r - 2) *
          spectralParametricRightNewRootDisplacement source
            (q, point.epsilon)) =
      ((fun _ : ℝ ↦ point.epsilon⁻¹) + (fun _ : ℝ ↦ (1 : ℝ))) +
        (fun _ : ℝ ↦ point.epsilon ^ (2 * r - 2)) *
          (spectralParametricRightNewRootDisplacement source ∘
            fun q : ℝ ↦ (q, point.epsilon)) := by
    funext q
    rfl
  rw [heq]
  exact h

theorem SpectralPositiveHopfElevationPoint.leftNewRoot_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    ∀ᶠ q in nhds point.parameter,
      (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval
            (spectralParametricLeftNewRoot source
              (q, point.epsilon)) *
          (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval
            (spectralParametricLeftNewRoot source
              (q, point.epsilon)) =
        oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  have hpair : Tendsto (fun q : ℝ ↦ (q, point.epsilon))
      (nhds point.parameter) (nhds (point.parameter, point.epsilon)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  have hdomain : ∀ᶠ q in nhds point.parameter,
      q ∈ source.parameterDomain := by
    filter_upwards [IsOpen.mem_nhds isOpen_interior
      point.parameter_interior] with q hq
    exact interior_subset hq
  filter_upwards [hpair.eventually point.left_new_root_residual_eventually,
    hdomain] with q hresidual hq
  have hfixed : oneStepLeftNewRootResidual r
      (source.P q) (source.Q q) source.C0 1
      (point.epsilon,
        spectralParametricLeftNewRootDisplacement source
          (q, point.epsilon)) = 0 := by
    simpa [oneStepLeftNewRootResidual,
      oneStepParametricLeftNewRootResidual,
      spectralParametricHomogenizedEvalP,
      spectralParametricHomogenizedEvalQ] using hresidual
  have hnormalized :=
    (oneStepLeftNewRootResidual_zero_iff_sheetResidual_zero
      source.restart_ge_two
      (source.P_monic_on q hq).natDegree_eq.le
      (source.Q_monic_on q hq).natDegree_eq.le
      source.C0 1 point.epsilon
      (spectralParametricLeftNewRootDisplacement source
        (q, point.epsilon)) point.epsilon_pos.ne'
      (by linarith [point.epsilon_pos])).mp hfixed
  have hparametric : oneStepParametricElevationSheetResidual
      (parameterizedPolynomialEval source.P)
      (parameterizedPolynomialEval source.Q) source.C0 1
      ((q, point.epsilon), spectralParametricLeftNewRoot source
        (q, point.epsilon)) = 0 := by
    change oneStepNormalizedElevationSheetResidual
      (source.P q) (source.Q q) source.C0 1
      (point.epsilon, spectralParametricLeftNewRoot source
        (q, point.epsilon)) = 0
    simpa [spectralParametricLeftNewRoot] using hnormalized
  simpa using point.literal_sheet_of_normalized_at q 1 _ hparametric

theorem SpectralPositiveHopfElevationPoint.rightNewRoot_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    ∀ᶠ q in nhds point.parameter,
      (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval
            (spectralParametricRightNewRoot source
              (q, point.epsilon)) *
          (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval
            (spectralParametricRightNewRoot source
              (q, point.epsilon)) =
        oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  have hpair : Tendsto (fun q : ℝ ↦ (q, point.epsilon))
      (nhds point.parameter) (nhds (point.parameter, point.epsilon)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  have hdomain : ∀ᶠ q in nhds point.parameter,
      q ∈ source.parameterDomain := by
    filter_upwards [IsOpen.mem_nhds isOpen_interior
      point.parameter_interior] with q hq
    exact interior_subset hq
  filter_upwards [hpair.eventually point.right_new_root_residual_eventually,
    hdomain] with q hresidual hq
  have hfixed : oneStepRightNewRootResidual r
      (source.P q) (source.Q q) source.C0 1
      (point.epsilon,
        spectralParametricRightNewRootDisplacement source
          (q, point.epsilon)) = 0 := by
    simpa [oneStepRightNewRootResidual,
      oneStepParametricRightNewRootResidual,
      spectralParametricHomogenizedEvalP,
      spectralParametricHomogenizedEvalQ] using hresidual
  have hnormalized :=
    (oneStepRightNewRootResidual_zero_iff_sheetResidual_zero
      source.restart_ge_two
      (source.P_monic_on q hq).natDegree_eq.le
      (source.Q_monic_on q hq).natDegree_eq.le
      source.C0 1 point.epsilon
      (spectralParametricRightNewRootDisplacement source
        (q, point.epsilon)) point.epsilon_pos.ne'
      (by linarith [point.epsilon_pos])).mp hfixed
  have hparametric : oneStepParametricElevationSheetResidual
      (parameterizedPolynomialEval source.P)
      (parameterizedPolynomialEval source.Q) source.C0 1
      ((q, point.epsilon), spectralParametricRightNewRoot source
        (q, point.epsilon)) = 0 := by
    change oneStepNormalizedElevationSheetResidual
      (source.P q) (source.Q q) source.C0 1
      (point.epsilon, spectralParametricRightNewRoot source
        (q, point.epsilon)) = 0
    simpa [spectralParametricRightNewRoot] using hnormalized
  simpa using point.literal_sheet_of_normalized_at q 1 _ hparametric

theorem SpectralDisplacedAnalyticRootGerm.root_eventuallyEq_leftNewRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (j : Fin (2 * (r + 1)))
    (hlabel : spectralParametricLeftNewRoot source
        (point.parameter, point.epsilon) = point.successorEqualityRoot j) :
    (fun q ↦ germ.root q j) =ᶠ[nhds point.parameter]
      fun q ↦ spectralParametricLeftNewRoot source
        (q, point.epsilon) :=
  germ.root_eventuallyEq_branch j _ point.leftNewRoot_analyticAt hlabel
    point.leftNewRoot_sheet_eventually

theorem SpectralDisplacedAnalyticRootGerm.root_eventuallyEq_rightNewRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (j : Fin (2 * (r + 1)))
    (hlabel : spectralParametricRightNewRoot source
        (point.parameter, point.epsilon) = point.successorEqualityRoot j) :
    (fun q ↦ germ.root q j) =ᶠ[nhds point.parameter]
      fun q ↦ spectralParametricRightNewRoot source
        (q, point.epsilon) :=
  germ.root_eventuallyEq_branch j _ point.rightNewRoot_analyticAt hlabel
    point.rightNewRoot_sheet_eventually

/-- Each retained opposite-sheet branch is analytic after fixing the
selected positive scale. -/
theorem SpectralPositiveHopfElevationPoint.externalRoot_fixed_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (g : Fin 2) :
    AnalyticAt ℝ (fun q ↦ spectralParametricExternalRoot source
      (q, point.epsilon) g) point.parameter := by
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) g
  have hcoord : AnalyticAt ℝ
      (proj ∘ spectralParametricExternalRoot source)
      (point.parameter, point.epsilon) :=
    (proj.analyticAt _).comp point.external_root_analyticAt_at_point
  have hpair : AnalyticAt ℝ (fun q : ℝ ↦ (q, point.epsilon))
      point.parameter := analyticAt_id.prod analyticAt_const
  exact hcoord.comp (f := fun q : ℝ ↦ (q, point.epsilon)) hpair

/-- The retained normalized external branches remain roots of the fixed
positive-scale normalized elevated product near the displaced parameter. -/
theorem SpectralPositiveHopfElevationPoint.normalized_external_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    ∀ᶠ q in nhds point.parameter, ∀ g,
      spectralNormalizedElevatedEvalP source point.epsilon⁻¹
            (q, spectralParametricExternalRoot source
              (q, point.epsilon) g) *
          spectralNormalizedElevatedEvalQ source point.epsilon⁻¹
            (q, spectralParametricExternalRoot source
              (q, point.epsilon) g) =
        (-1 : ℝ) * source.C0 := by
  have hpair : Tendsto (fun q : ℝ ↦ (q, point.epsilon))
      (nhds point.parameter) (nhds (point.parameter, point.epsilon)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  have hR : point.epsilon⁻¹ ≠ 0 := inv_ne_zero point.epsilon_pos.ne'
  have hRone : point.epsilon⁻¹ + 1 ≠ 0 := by
    have hRpos : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    linarith
  filter_upwards [hpair.eventually point.external_sheet_eventually] with q hq
  intro g
  let x := spectralParametricExternalRoot source
    (q, point.epsilon) g
  have hnormalized : oneStepNormalizedElevationSheetResidual
      (source.P q) (source.Q q) source.C0 (-1)
      (point.epsilon, x) = 0 := by
    simpa [oneStepParametricElevationSheetResidual,
      oneStepNormalizedElevationSheetResidual,
      parameterizedPolynomialEval, x] using hq g
  have hzero :
      (oneStepNormalizedElevatedP point.epsilon⁻¹ (source.P q) *
        oneStepNormalizedElevatedQ point.epsilon⁻¹ (source.Q q) -
          C ((-1 : ℝ) * source.C0)).eval x = 0 := by
    rw [← oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
      hR hRone]
    simpa [point.epsilon_pos.ne'] using hnormalized
  apply sub_eq_zero.mp
  simpa [spectralNormalizedElevatedEvalP,
    spectralNormalizedElevatedEvalQ, x] using hzero

/-- The independently recentered external-root germ satisfies that same
normalized sheet equation. -/
theorem SpectralDisplacedAnalyticFullRootGerm.normalized_external_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter, ∀ g,
      spectralNormalizedElevatedEvalP source point.epsilon⁻¹
            (q, germ.externalRoot q g) *
          spectralNormalizedElevatedEvalQ source point.epsilon⁻¹
            (q, germ.externalRoot q g) =
        (-1 : ℝ) * source.C0 := by
  have hR : point.epsilon⁻¹ ≠ 0 := inv_ne_zero point.epsilon_pos.ne'
  have hRone : point.epsilon⁻¹ + 1 ≠ 0 := by
    have hRpos : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    linarith
  filter_upwards [germ.external_sheet_eventually] with q hq
  intro g
  have hactualZero :
      (oneStepElevatedP point.epsilon⁻¹ (source.P q) *
        oneStepElevatedQ point.epsilon⁻¹ (source.Q q) -
          C ((-1 : ℝ) * oneStepElevatedC point.epsilon⁻¹ source.C0)).eval
            (germ.externalRoot q g) = 0 := by
    simpa only [eval_sub, eval_mul, eval_C, neg_mul, one_mul] using
      sub_eq_zero.mpr (hq g)
  have hnormalizedZero :=
    (oneStepNormalizedElevated_sheet_eval_eq_zero_iff
      (C0 := source.C0) (sheet := (-1 : ℝ))
      (t := germ.externalRoot q g) hR hRone
      (source.P q) (source.Q q)).mpr hactualZero
  apply sub_eq_zero.mp
  simpa [spectralNormalizedElevatedEvalP,
    spectralNormalizedElevatedEvalQ] using hnormalizedZero

/-- The displaced external-root continuation is locally the same branch as
the normalized carrier. -/
theorem SpectralDisplacedAnalyticFullRootGerm.externalRoot_eventuallyEq_parametric
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (g : Fin 2) :
    (fun q ↦ germ.externalRoot q g) =ᶠ[nhds point.parameter]
      fun q ↦ spectralParametricExternalRoot source
        (q, point.epsilon) g := by
  let x₀ := spectralParametricExternalRoot source
    (point.parameter, point.epsilon) g
  let f : ℝ × ℝ → ℝ := fun qt ↦
    spectralNormalizedElevatedEvalP source point.epsilon⁻¹ qt *
      spectralNormalizedElevatedEvalQ source point.epsilon⁻¹ qt -
        (-1 : ℝ) * source.C0
  have hf : AnalyticAt ℝ f (point.parameter, x₀) := by
    exact ((point.normalizedElevatedEvalP_analyticAt x₀).mul
      (point.normalizedElevatedEvalQ_analyticAt x₀)).sub analyticAt_const
  have hpartial : (fderiv ℝ f (point.parameter, x₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
    rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
    simpa [f, x₀] using point.external_normalized_product_simple g
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) g
  have hgerm : AnalyticAt ℝ (fun q ↦ germ.externalRoot q g)
      point.parameter := by
    change AnalyticAt ℝ (proj ∘ germ.externalRoot) point.parameter
    exact (proj.analyticAt _).comp germ.externalRoot_analyticAt
  have hgermBase : germ.externalRoot point.parameter g = x₀ := by
    rw [congrFun germ.externalRoot_at_parameter]
  have hparam := point.externalRoot_fixed_analyticAt g
  have hparamBase : spectralParametricExternalRoot source
      (point.parameter, point.epsilon) g = x₀ := rfl
  have hfBase : f (point.parameter, x₀) = 0 := by
    simpa [f, x₀] using sub_eq_zero.mpr
      (point.external_normalized_root_eq g)
  have hgermSolve : ∀ᶠ q in nhds point.parameter,
      f (q, germ.externalRoot q g) = f (point.parameter, x₀) := by
    filter_upwards [germ.normalized_external_sheet_eventually] with q hq
    rw [hfBase]
    simpa [f] using sub_eq_zero.mpr (hq g)
  have hparamSolve : ∀ᶠ q in nhds point.parameter,
      f (q, spectralParametricExternalRoot source
        (q, point.epsilon) g) = f (point.parameter, x₀) := by
    filter_upwards [point.normalized_external_sheet_eventually] with q hq
    rw [hfBase]
    simpa [f] using sub_eq_zero.mpr (hq g)
  exact AnalyticAt.implicitFunctionOfProdDomain_eventuallyEq
    hf hpartial hgerm hgermBase hparam hparamBase hgermSolve hparamSolve

end

end ProofProject
