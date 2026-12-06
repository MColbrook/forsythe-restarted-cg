module

public import ProofProject.RestartFourSpectralBranchCellDerivatives
public import ProofProject.RestartFourEndpointTransport
public import ProofProject.AnalyticImplicitFunction
public import ProofProject.RestartFourSpectralAlphaBranchBounds

@[expose] public section


/-!
# Assembly of the restart-four spectral derivative bounds

The exact branch jet gives the derivative values.  This module supplies the
independent analyticity argument needed at both closed-interval endpoints and
reduces `RestartFourBranchSpectralDerivativeBounds` to six inequalities on
the explicit arithmetic slopes.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

theorem restartFourAnalyticAt_deriv_snd
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun qa ↦ deriv (fun a ↦ f (qa.1, a)) qa.2) p := by
  let ev : ((ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  have hraw : AnalyticAt ℝ
      (fun qa ↦ fderiv ℝ f qa (0, 1)) p := by
    change AnalyticAt ℝ (ev ∘ fderiv ℝ f) p
    exact (ev.analyticAt (fderiv ℝ f p)).comp hf.fderiv
  have heq :
      (fun qa ↦ fderiv ℝ f qa (0, 1)) =ᶠ[nhds p]
        (fun qa ↦ deriv (fun a ↦ f (qa.1, a)) qa.2) := by
    filter_upwards [hf.eventually_analyticAt] with qa hqa
    simpa [Function.comp_def] using
      (AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hqa)
  exact hraw.congr heq

theorem restartFourBranchDeltaPair_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (restartFourDelta (restartFourBranchBaseData hb) qa.1).eval qa.2)
      (q, restartFourCriticalAlpha hb q) := by
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourMinusRootBranch qa.1 (restartFourCoreIndex i))
      (q, restartFourCriticalAlpha hb q) :=
    (restartFourMinusRootBranch_analyticOnNhd
      (restartFourCoreIndex i) q hq).comp analyticAt_fst
  have hprod := Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
    analyticAt_snd.sub (hroot i)
  simpa [restartFourDelta, restartFourBranchBaseData, restartFourDataOf,
    restartFourCoreRoot, eval_prod] using hprod

theorem restartFourBranchDeltaExternalPair_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (restartFourDelta (restartFourBranchBaseData hb) qa.1).eval
          (restartFourExternalRoot (restartFourBranchBaseData hb) qa.1 g))
      (q, restartFourCriticalAlpha hb q) := by
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourMinusRootBranch qa.1 (restartFourCoreIndex i))
      (q, restartFourCriticalAlpha hb q) :=
    (restartFourMinusRootBranch_analyticOnNhd
      (restartFourCoreIndex i) q hq).comp analyticAt_fst
  have hx : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourExternalScalar qa.1 g)
      (q, restartFourCriticalAlpha hb q) :=
    (restartFourPlusRootBranch_analyticOnNhd
      (restartFourExternalIndex g) q hq).comp analyticAt_fst
  have hprod := Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
    hx.sub (hroot i)
  simpa [restartFourDelta, restartFourBranchBaseData, restartFourDataOf,
    restartFourCoreRoot, restartFourExternalRoot, restartFourExternalScalar,
    eval_prod] using hprod

theorem restartFourBranchKappaPair_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourKappa
        (restartFourBranchBaseData hb) qa.1 qa.2)
      (q, restartFourCriticalAlpha hb q) := by
  have hd := restartFourBranchDeltaPair_analyticAt hb hq
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  unfold restartFourKappa
  exact (analyticAt_const.mul hd).div analyticAt_const hC

theorem restartFourBranchEllPair_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourEll
        (restartFourBranchBaseData hb) qa.1 qa.2 g)
      (q, restartFourCriticalAlpha hb q) := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  have hd := restartFourBranchDeltaPair_analyticAt hb hq
  have hdx := restartFourBranchDeltaExternalPair_analyticAt hb hq g
  have hx : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourExternalRoot (restartFourBranchBaseData hb) qa.1 g)
      (q, restartFourCriticalAlpha hb q) := by
    simpa [restartFourBranchBaseData, restartFourDataOf,
      restartFourExternalRoot, restartFourExternalScalar,
      restartFourPlusRootBranch, Function.comp_def] using
      (restartFourPlusRootBranch_analyticOnNhd
        (restartFourExternalIndex g) q hq).comp analyticAt_fst
  have hxne : restartFourExternalRoot (restartFourBranchBaseData hb) q g ≠
      restartFourCriticalAlpha hb q := by
    simpa [restartFourBranchBaseData, restartFourDataOf,
      restartFourExternalRoot, restartFourExternalScalar] using
      restartFourExternalScalar_ne_alpha hq ha g
  unfold restartFourEll
  exact (analyticAt_const.mul (hdx.sub hd)).div
    (hx.sub analyticAt_snd) (sub_ne_zero.mpr hxne)

theorem restartFourBranchNormalPair_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourNormalCoeff
        (restartFourBranchBaseData hb) qa.1 qa.2 g)
      (q, restartFourCriticalAlpha hb q) := by
  have hd := restartFourDirectNormal_analyticOnNhd g
    (q, restartFourCriticalAlpha hb q)
    ⟨hq, (restartFourCriticalAlpha_spec hb hq).1⟩
  apply hd.congr
  filter_upwards [] with qa
  exact restartFourDirectNormal_eq_data
    (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
    0 0 qa.1 qa.2 g

theorem restartFourBranchTangentRatePair_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourTangentRate
        (restartFourBranchBaseData hb) qa.1 qa.2 h g)
      (q, restartFourCriticalAlpha hb q) := by
  have hd := restartFourDirectTangentRate_analyticOnNhd h g
    (q, restartFourCriticalAlpha hb q)
    ⟨hq, (restartFourCriticalAlpha_spec hb hq).1⟩
  apply hd.congr
  filter_upwards [] with qa
  exact restartFourDirectTangentRate_eq
    (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
    0 0 qa.1 qa.2 h g

set_option maxHeartbeats 1000000 in
theorem restartFourBranchSpectral_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    AnalyticAt ℝ (restartFourThetaTrace (restartFourBranchBaseData hb)) q ∧
      AnalyticAt ℝ
        (restartFourThetaDiscriminant (restartFourBranchBaseData hb)) q ∧
      AnalyticAt ℝ
        (restartFourHopfFunctional (restartFourBranchBaseData hb)) q := by
  let d := restartFourBranchBaseData hb
  let alpha := restartFourCriticalAlpha hb
  have ha : AnalyticAt ℝ alpha q :=
    restartFourCriticalAlpha_analyticOnNhd hb q hq
  have hgraph : AnalyticAt ℝ (fun t ↦ (t, alpha t)) q :=
    analyticAt_id.prod ha
  have hampPi : AnalyticAt ℝ (restartFourCriticalAmplitudeBranch hb) q :=
    restartFourCriticalAmplitudeBranch_analyticOnNhd hb hp q hq
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ d.amplitude t g) q := by
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    change AnalyticAt ℝ (proj ∘ restartFourCriticalAmplitudeBranch hb) q
    exact (proj.analyticAt _).comp hampPi
  have hnormalPair (g : Fin 2) :=
    restartFourBranchNormalPair_analyticAt hb hq g
  have htangentPair (h g : Fin 2) :=
    restartFourBranchTangentRatePair_analyticAt hb hq h g
  have hnormal (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ restartFourNormalCoeff d t (alpha t) g) q := by
    exact (hnormalPair g).comp (f := fun t ↦ (t, alpha t)) hgraph
  have htangent (h g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ restartFourTangentRate d t (alpha t) h g) q := by
    exact (htangentPair h g).comp (f := fun t ↦ (t, alpha t)) hgraph
  have hdn (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ deriv (fun a ↦ restartFourNormalCoeff d t a g)
        (alpha t)) q := by
    exact (restartFourAnalyticAt_deriv_snd (hnormalPair g)).comp
      (f := fun t ↦ (t, alpha t)) hgraph
  have hta (h g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ deriv (fun a ↦ restartFourTangentRate d t a h g)
        (alpha t)) q := by
    exact (restartFourAnalyticAt_deriv_snd (htangentPair h g)).comp
      (f := fun t ↦ (t, alpha t)) hgraph
  have hkappa : AnalyticAt ℝ
      (fun t ↦ restartFourKappa d t (alpha t)) q := by
    exact (restartFourBranchKappaPair_analyticAt hb hq).comp
      (f := fun t ↦ (t, alpha t)) hgraph
  have hell (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ restartFourEll d t (alpha t) g) q := by
    exact (restartFourBranchEllPair_analyticAt hb hq g).comp
      (f := fun t ↦ (t, alpha t)) hgraph
  have hpLinear : AnalyticAt ℝ (restartFourPLinear d) q := by
    unfold restartFourPLinear
    apply Finset.analyticAt_fun_sum
    intro g hg
    exact (hamp g).mul (hdn g)
  have hgLinear (h : Fin 2) : AnalyticAt ℝ
      (fun t ↦ restartFourGLinear d t h) q := by
    unfold restartFourGLinear
    apply Finset.analyticAt_fun_sum
    intro g hg
    exact (hamp g).mul (hta h g)
  have htrace : AnalyticAt ℝ (restartFourThetaTrace d) q := by
    unfold restartFourThetaTrace
    exact ((hkappa.mul hpLinear).add
      (((hamp 0).mul (hnormal 0)).mul ((hell 0).sub (hell 1)))).add
      (analyticAt_const.sub
        (((hamp 1).mul (htangent 0 1)).add
          ((hamp 0).mul (htangent 1 0))))
  have hconstant : AnalyticAt ℝ (restartFourThetaConstant d) q := by
    unfold restartFourThetaConstant
    exact hkappa.mul
      (((analyticAt_const.sub
          (((hamp 1).mul (htangent 0 1)).add
            ((hamp 0).mul (htangent 1 0)))).mul hpLinear).sub
        (((hamp 0).mul (hnormal 0)).mul
          ((hgLinear 0).sub (hgLinear 1))))
  have hdisc : AnalyticAt ℝ (restartFourThetaDiscriminant d) q := by
    unfold restartFourThetaDiscriminant
    exact (htrace.pow 2).sub (analyticAt_const.mul hconstant)
  have hhopf : AnalyticAt ℝ (restartFourHopfFunctional d) q := by
    unfold restartFourHopfFunctional
    exact (htrace.div analyticAt_const (by norm_num)).sub
      (hdisc.div analyticAt_const (by norm_num))
  exact ⟨htrace, hdisc, hhopf⟩

theorem restartFourQInterval_uniqueDiffOn :
    UniqueDiffOn ℝ restartFourQInterval := by
  change UniqueDiffOn ℝ (Icc
    (-1851888497035 / 1000000000000 : ℝ)
    (-1851888497033 / 1000000000000 : ℝ))
  exact uniqueDiffOn_Icc (by norm_num)

theorem restartFourBranchThetaTrace_hasDerivWithinAt_arithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivWithinAt
      (restartFourThetaTrace (restartFourBranchBaseData hb))
      (restartFourTraceCriticalBranchDerivArithmetic hb q)
      restartFourQInterval q := by
  refine (restartFourTraceReducedCriticalBranch_hasDerivAt hb hq)
    |>.hasDerivWithinAt.congr_of_mem ?_ hq
  intro t ht
  exact restartFourBranchThetaTrace_eq_reduced hb ht

theorem restartFourBranchThetaDiscriminant_hasDerivWithinAt_arithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivWithinAt
      (restartFourThetaDiscriminant (restartFourBranchBaseData hb))
      (restartFourDiscriminantCriticalBranchDerivArithmetic hb q)
      restartFourQInterval q := by
  refine (restartFourDiscriminantReducedCriticalBranch_hasDerivAt hb hq)
    |>.hasDerivWithinAt.congr_of_mem ?_ hq
  intro t ht
  exact restartFourBranchThetaDiscriminant_eq_reduced hb ht

theorem restartFourBranchHopfFunctional_hasDerivWithinAt_arithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivWithinAt
      (restartFourHopfFunctional (restartFourBranchBaseData hb))
      (restartFourHopfCriticalBranchDerivArithmetic hb q)
      restartFourQInterval q := by
  refine (restartFourHopfReducedCriticalBranch_hasDerivAt hb hq)
    |>.hasDerivWithinAt.congr_of_mem ?_ hq
  intro t ht
  exact restartFourBranchHopfFunctional_eq_reduced hb ht

theorem restartFourBranchThetaTrace_deriv_eq_arithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (restartFourThetaTrace (restartFourBranchBaseData hb)) q =
      restartFourTraceCriticalBranchDerivArithmetic hb q := by
  have hdiff := (restartFourBranchSpectral_analyticAt hb
    restartFourCriticalPositivityBounds_certified hq).1.differentiableAt
  have hu := restartFourQInterval_uniqueDiffOn q hq
  calc
    deriv (restartFourThetaTrace (restartFourBranchBaseData hb)) q =
        derivWithin (restartFourThetaTrace (restartFourBranchBaseData hb))
          restartFourQInterval q := (hdiff.derivWithin hu).symm
    _ = restartFourTraceCriticalBranchDerivArithmetic hb q :=
      (restartFourBranchThetaTrace_hasDerivWithinAt_arithmetic hb hq).derivWithin hu

theorem restartFourBranchThetaDiscriminant_deriv_eq_arithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (restartFourThetaDiscriminant (restartFourBranchBaseData hb)) q =
      restartFourDiscriminantCriticalBranchDerivArithmetic hb q := by
  have hdiff := (restartFourBranchSpectral_analyticAt hb
    restartFourCriticalPositivityBounds_certified hq).2.1.differentiableAt
  have hu := restartFourQInterval_uniqueDiffOn q hq
  calc
    deriv (restartFourThetaDiscriminant (restartFourBranchBaseData hb)) q =
        derivWithin
          (restartFourThetaDiscriminant (restartFourBranchBaseData hb))
          restartFourQInterval q := (hdiff.derivWithin hu).symm
    _ = restartFourDiscriminantCriticalBranchDerivArithmetic hb q :=
      (restartFourBranchThetaDiscriminant_hasDerivWithinAt_arithmetic
        hb hq).derivWithin hu

theorem restartFourBranchHopfFunctional_deriv_eq_arithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (restartFourHopfFunctional (restartFourBranchBaseData hb)) q =
      restartFourHopfCriticalBranchDerivArithmetic hb q := by
  have hdiff := (restartFourBranchSpectral_analyticAt hb
    restartFourCriticalPositivityBounds_certified hq).2.2.differentiableAt
  have hu := restartFourQInterval_uniqueDiffOn q hq
  calc
    deriv (restartFourHopfFunctional (restartFourBranchBaseData hb)) q =
        derivWithin
          (restartFourHopfFunctional (restartFourBranchBaseData hb))
          restartFourQInterval q := (hdiff.derivWithin hu).symm
    _ = restartFourHopfCriticalBranchDerivArithmetic hb q :=
      (restartFourBranchHopfFunctional_hasDerivWithinAt_arithmetic
        hb hq).derivWithin hu

/-- The six and only six inequalities left after exact derivative assembly. -/
structure RestartFourBranchSpectralArithmeticDerivativeBounds
    (hb : RestartFourCriticalAlphaBounds) : Prop where
  traceLower : ∀ q ∈ restartFourQInterval,
    (-1000000 : ℝ) < restartFourTraceCriticalBranchDerivArithmetic hb q
  traceUpper : ∀ q ∈ restartFourQInterval,
    restartFourTraceCriticalBranchDerivArithmetic hb q < (1000000 : ℝ)
  discriminantLower : ∀ q ∈ restartFourQInterval,
    (-1000000 : ℝ) <
      restartFourDiscriminantCriticalBranchDerivArithmetic hb q
  discriminantUpper : ∀ q ∈ restartFourQInterval,
    restartFourDiscriminantCriticalBranchDerivArithmetic hb q < (1000000 : ℝ)
  hopfLower : ∀ q ∈ restartFourQInterval,
    10989 / 100 < restartFourHopfCriticalBranchDerivArithmetic hb q
  hopfUpper : ∀ q ∈ restartFourQInterval,
    restartFourHopfCriticalBranchDerivArithmetic hb q < 5541 / 50

theorem restartFourBranchSpectralDerivativeBounds_of_arithmetic
    (hb : RestartFourCriticalAlphaBounds)
    (hn : RestartFourBranchSpectralArithmeticDerivativeBounds hb) :
    RestartFourBranchSpectralDerivativeBounds hb where
  traceDifferentiable q hq :=
    (restartFourBranchSpectral_analyticAt hb
      restartFourCriticalPositivityBounds_certified hq).1.differentiableAt
  traceLower q hq := by
    rw [restartFourBranchThetaTrace_deriv_eq_arithmetic hb hq]
    exact hn.traceLower q hq
  traceUpper q hq := by
    rw [restartFourBranchThetaTrace_deriv_eq_arithmetic hb hq]
    exact hn.traceUpper q hq
  discriminantDifferentiable q hq :=
    (restartFourBranchSpectral_analyticAt hb
      restartFourCriticalPositivityBounds_certified hq).2.1.differentiableAt
  discriminantLower q hq := by
    rw [restartFourBranchThetaDiscriminant_deriv_eq_arithmetic hb hq]
    exact hn.discriminantLower q hq
  discriminantUpper q hq := by
    rw [restartFourBranchThetaDiscriminant_deriv_eq_arithmetic hb hq]
    exact hn.discriminantUpper q hq
  hopfDifferentiable q hq :=
    (restartFourBranchSpectral_analyticAt hb
      restartFourCriticalPositivityBounds_certified hq).2.2.differentiableAt
  hopfLower q hq := by
    rw [restartFourBranchHopfFunctional_deriv_eq_arithmetic hb hq]
    exact hn.hopfLower q hq
  hopfUpper q hq := by
    rw [restartFourBranchHopfFunctional_deriv_eq_arithmetic hb hq]
    exact hn.hopfUpper q hq

/-- Indexed access to the four tangent-value jets in row `(h,g)` order. -/
def restartFourCriticalTangentRateCellJet
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) (h g : Fin 2) :
    RestartFourScalarJet :=
  let c := restartFourCriticalSpectralCellJets hb q
  ![![c.t00, c.t01], ![c.t10, c.t11]] h g

theorem restartFourCriticalTangentRateCellJet_realizesAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    (restartFourCriticalTangentRateCellJet hb q h g).RealizesAt
      (fun t ↦ restartFourTangentRatePlusArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t g)
        (restartFourExternalScalar t h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch t 2)
          (restartFourMinusRootBranch t 5)
          (restartFourExternalScalar t h))) q := by
  have hc := restartFourCriticalSpectralCellJets_realizesAt hb hq
  fin_cases h <;> fin_cases g <;>
    simp [restartFourCriticalTangentRateCellJet,
      restartFourSpectralReducedCellValues] at hc ⊢
  · exact hc.t00
  · exact hc.t01
  · exact hc.t10
  · exact hc.t11

/-- The full rational jet slope is exactly the fixed-alpha q partial plus
the alpha partial times the implicit branch slope.  This is the interface
used by the collar-driven q-partial certificates. -/
theorem restartFourCriticalTangentRateCellJet_slope_eq_chain
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    (restartFourCriticalTangentRateCellJet hb q h g).slope =
      deriv (fun t ↦ restartFourDirectTangentRate t
        (restartFourCriticalAlpha hb q) h g) q +
      deriv (fun a ↦ restartFourDirectTangentRate q a h g)
          (restartFourCriticalAlpha hb q) *
        deriv (restartFourCriticalAlpha hb) q := by
  let f := fun t ↦ restartFourTangentRatePlusArithmetic t
    (restartFourCriticalAlpha hb t)
    (restartFourMinusRootBranch t 2)
    (restartFourMinusRootBranch t 5)
    (restartFourExternalScalar t g)
    (restartFourExternalScalar t h)
    (restartFourDeltaPlusArithmetic
      (restartFourMinusRootBranch t 2)
      (restartFourMinusRootBranch t 5)
      (restartFourExternalScalar t h))
  have hjet : HasDerivWithinAt f
      (restartFourCriticalTangentRateCellJet hb q h g).slope
      restartFourQInterval q :=
    (restartFourCriticalTangentRateCellJet_realizesAt hb hq h g).1.hasDerivWithinAt
  have hactual := restartFourDirectTangentRate_branch_hasDerivAt hb hq h g
  have hchain : HasDerivWithinAt f
      (deriv (fun t ↦ restartFourDirectTangentRate t
          (restartFourCriticalAlpha hb q) h g) q +
        deriv (fun a ↦ restartFourDirectTangentRate q a h g)
            (restartFourCriticalAlpha hb q) *
          deriv (restartFourCriticalAlpha hb) q)
      restartFourQInterval q := by
    refine hactual.hasDerivWithinAt.congr_of_mem ?_ hq
    intro t ht
    exact (restartFourDirectTangentRate_eq_plusArithmetic ht
      (restartFourCriticalAlpha_spec hb ht).1 h g).symm
  have hu := restartFourQInterval_uniqueDiffOn q hq
  exact (hjet.derivWithin hu).symm.trans (hchain.derivWithin hu)

end

end ProofProject
