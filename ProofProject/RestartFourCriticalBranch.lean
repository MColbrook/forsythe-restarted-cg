module

public import ProofProject.AnalyticImplicitFunction
public import ProofProject.RestartFourCriticalAnalyticity

@[expose] public section


/-!
# The restart-four critical alpha branch

The three fields of `RestartFourCriticalAlphaBounds` are exactly the numerical
input to this file.  Everything after those three inequalities is exact
analysis: the intermediate value theorem, strict monotonicity, and the
analytic implicit-function theorem.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

def restartFourQLowerEndpoint : ℝ :=
  -1851888497035 / 1000000000000

def restartFourQUpperEndpoint : ℝ :=
  -1851888497033 / 1000000000000

def restartFourAlphaLowerEndpoint : ℝ :=
  2952193 / 10000000

def restartFourAlphaUpperEndpoint : ℝ :=
  29521955 / 100000000

/-- The minimal numerical input for selecting the scalar critical branch.
The first two claims are one-dimensional boundary-face bounds.  The third is
the only two-dimensional claim and is made on the specified closed rectangle. -/
structure RestartFourCriticalAlphaBounds : Prop where
  lowerFace : ∀ q ∈ restartFourQInterval,
    0 < restartFourCriticalResidual q restartFourAlphaLowerEndpoint
  upperFace : ∀ q ∈ restartFourQInterval,
    restartFourCriticalResidual q restartFourAlphaUpperEndpoint < 0
  alphaDeriv : ∀ q ∈ restartFourQInterval,
    ∀ a ∈ restartFourAlphaInterval,
      deriv (fun x ↦ restartFourCriticalResidual q x) a < 0

/-- The unique zero in the specified alpha interval, with `0` as an irrelevant
fallback before the numerical bounds are supplied. -/
def restartFourCriticalAlphaCore (q : ℝ) : ℝ :=
  uniqueInverseIn (fun a ↦ restartFourCriticalResidual q a)
    restartFourAlphaInterval 0

theorem restartFourCriticalResidual_strictAntiOn
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    StrictAntiOn (fun a ↦ restartFourCriticalResidual q a)
      restartFourAlphaInterval := by
  apply strictAntiOn_of_deriv_neg
  · change Convex ℝ (Icc (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ))
    exact convex_Icc _ _
  · intro a ha
    have hp : AnalyticAt ℝ (fun x : ℝ ↦ (q, x)) a :=
      analyticAt_const.prod analyticAt_id
    exact ((restartFourCriticalResidual_analyticOnNhd (q, a) ⟨hq, ha⟩).comp hp)
      |>.continuousAt.continuousWithinAt
  · intro a ha
    exact hb.alphaDeriv q hq a (interior_subset ha)

theorem restartFourCriticalResidual_existsUnique
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    ∃! a, a ∈ restartFourAlphaInterval ∧
      restartFourCriticalResidual q a = 0 := by
  have hle : restartFourAlphaLowerEndpoint ≤
      restartFourAlphaUpperEndpoint := by
    norm_num [restartFourAlphaLowerEndpoint, restartFourAlphaUpperEndpoint]
  have hcont : ContinuousOn (fun a ↦ restartFourCriticalResidual q a)
      (Icc restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) := by
    intro a ha
    exact (restartFourCriticalResidual_analyticOnNhd (q, a)
      ⟨hq, by
        simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
          restartFourAlphaUpperEndpoint] using ha⟩).comp
        (analyticAt_const.prod analyticAt_id)
      |>.continuousAt.continuousWithinAt
  have hzero : (0 : ℝ) ∈ Icc
      (restartFourCriticalResidual q restartFourAlphaUpperEndpoint)
      (restartFourCriticalResidual q restartFourAlphaLowerEndpoint) :=
    ⟨le_of_lt (hb.upperFace q hq), le_of_lt (hb.lowerFace q hq)⟩
  obtain ⟨a, ha, ha0⟩ :=
    (intermediate_value_Icc' hle hcont hzero)
  have ha' : a ∈ restartFourAlphaInterval := by
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ha
  refine ⟨a, ⟨ha', ha0⟩, ?_⟩
  intro b hbzero
  exact (restartFourCriticalResidual_strictAntiOn hb hq).injOn
    hbzero.1 ha' (hbzero.2.trans ha0.symm)

theorem restartFourCriticalAlphaCore_spec
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAlphaCore q ∈ restartFourAlphaInterval ∧
      restartFourCriticalResidual q (restartFourCriticalAlphaCore q) = 0 := by
  exact uniqueInverseIn_spec
    (restartFourCriticalResidual_existsUnique hb hq)

theorem restartFourCriticalAlphaCore_mem_interior
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAlphaCore q ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint := by
  have hs := restartFourCriticalAlphaCore_spec hb hq
  have ha : restartFourAlphaLowerEndpoint ≤ restartFourCriticalAlphaCore q ∧
      restartFourCriticalAlphaCore q ≤ restartFourAlphaUpperEndpoint := by
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using hs.1
  constructor
  · apply lt_of_le_of_ne ha.1
    intro heq
    have hz := hs.2
    rw [← heq] at hz
    linarith [hb.lowerFace q hq]
  · apply lt_of_le_of_ne ha.2
    intro heq
    have hz := hs.2
    rw [heq] at hz
    linarith [hb.upperFace q hq]

theorem restartFourCriticalResidual_partial_isInvertible
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (fderiv ℝ
        (fun qa : ℝ × ℝ ↦ restartFourCriticalResidual qa.1 qa.2)
        (q, restartFourCriticalAlphaCore q) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  have ha := (restartFourCriticalAlphaCore_spec hb hq).1
  have hf := restartFourCriticalResidual_analyticOnNhd
    (q, restartFourCriticalAlphaCore q) ⟨hq, ha⟩
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  exact (hb.alphaDeriv q hq (restartFourCriticalAlphaCore q) ha).ne

/-- The local implicit branch based at a point of the specified q interval. -/
def restartFourCriticalLocalAlpha
    (hb : RestartFourCriticalAlphaBounds)
    (q : ℝ) (hq : q ∈ restartFourQInterval) : ℝ → ℝ :=
  let a := restartFourCriticalAlphaCore q
  let hf := restartFourCriticalResidual_analyticOnNhd (q, a)
    ⟨hq, (restartFourCriticalAlphaCore_spec hb hq).1⟩
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (restartFourCriticalResidual_partial_isInvertible hb hq)

theorem restartFourCriticalLocalAlpha_analyticAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    AnalyticAt ℝ (restartFourCriticalLocalAlpha hb q hq) q := by
  let a := restartFourCriticalAlphaCore q
  let hf := restartFourCriticalResidual_analyticOnNhd (q, a)
    ⟨hq, (restartFourCriticalAlphaCore_spec hb hq).1⟩
  simpa [restartFourCriticalLocalAlpha, a, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (restartFourCriticalResidual_partial_isInvertible hb hq)

theorem restartFourCriticalLocalAlpha_tendsto
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    Tendsto (restartFourCriticalLocalAlpha hb q hq) (nhds q)
      (nhds (restartFourCriticalAlphaCore q)) := by
  let a := restartFourCriticalAlphaCore q
  let hf := restartFourCriticalResidual_analyticOnNhd (q, a)
    ⟨hq, (restartFourCriticalAlphaCore_spec hb hq).1⟩
  simpa [restartFourCriticalLocalAlpha, a, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (restartFourCriticalResidual_partial_isInvertible hb hq)

theorem restartFourCriticalLocalAlpha_apply_self
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalLocalAlpha hb q hq q =
      restartFourCriticalAlphaCore q := by
  exact eq_of_tendsto_nhds (restartFourCriticalLocalAlpha_tendsto hb hq)

theorem restartFourCriticalLocalAlpha_eventually_residual_zero
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    ∀ᶠ x in nhds q,
      restartFourCriticalResidual x (restartFourCriticalLocalAlpha hb q hq x) = 0 := by
  let a := restartFourCriticalAlphaCore q
  let hf := restartFourCriticalResidual_analyticOnNhd (q, a)
    ⟨hq, (restartFourCriticalAlphaCore_spec hb hq).1⟩
  have heq := hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
    (restartFourCriticalResidual_partial_isInvertible hb hq)
  simpa [restartFourCriticalLocalAlpha, a, hf,
    (restartFourCriticalAlphaCore_spec hb hq).2] using heq

theorem restartFourCriticalLocalAlpha_eventually_mem_alphaInterior
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    ∀ᶠ x in nhds q, restartFourCriticalLocalAlpha hb q hq x ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint := by
  exact (restartFourCriticalLocalAlpha_tendsto hb hq).eventually
    (isOpen_Ioo.mem_nhds (restartFourCriticalAlphaCore_mem_interior hb hq))

theorem restartFourCriticalLocalAlpha_eventually_eq_core_on_interval
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    ∀ᶠ x in nhds q, x ∈ restartFourQInterval →
      restartFourCriticalLocalAlpha hb q hq x =
        restartFourCriticalAlphaCore x := by
  filter_upwards
    [restartFourCriticalLocalAlpha_eventually_residual_zero hb hq,
      restartFourCriticalLocalAlpha_eventually_mem_alphaInterior hb hq]
      with x hxzero hxmem hxq
  have hxmem' : restartFourCriticalLocalAlpha hb q hq x ∈
      restartFourAlphaInterval := by
    exact ⟨hxmem.1.le, hxmem.2.le⟩
  exact (uniqueInverseIn_eq_of_injOn
    (restartFourCriticalResidual_strictAntiOn hb hxq).injOn
    hxmem' hxzero).symm

theorem restartFourQLowerEndpoint_mem :
    restartFourQLowerEndpoint ∈ restartFourQInterval := by
  norm_num [restartFourQLowerEndpoint, restartFourQInterval]

theorem restartFourQUpperEndpoint_mem :
    restartFourQUpperEndpoint ∈ restartFourQInterval := by
  norm_num [restartFourQUpperEndpoint, restartFourQInterval]

theorem restartFourQEndpoints_lt :
    restartFourQLowerEndpoint < restartFourQUpperEndpoint := by
  norm_num [restartFourQLowerEndpoint, restartFourQUpperEndpoint]

/-- A globally defined representative of the analytic critical branch.  On
the specified interval it is the unique-zero selector.  Immediately outside the
two parameter faces it uses the corresponding local implicit continuation;
this is what supplies analyticity on a neighbourhood at both closed
endpoints. -/
def restartFourCriticalAlpha
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  if q < restartFourQLowerEndpoint then
    restartFourCriticalLocalAlpha hb restartFourQLowerEndpoint
      restartFourQLowerEndpoint_mem q
  else if restartFourQUpperEndpoint < q then
    restartFourCriticalLocalAlpha hb restartFourQUpperEndpoint
      restartFourQUpperEndpoint_mem q
  else restartFourCriticalAlphaCore q

theorem restartFourCriticalAlpha_eq_core
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAlpha hb q = restartFourCriticalAlphaCore q := by
  have hq' : restartFourQLowerEndpoint ≤ q ∧
      q ≤ restartFourQUpperEndpoint := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using hq
  simp [restartFourCriticalAlpha, not_lt.mpr hq'.1,
    not_lt.mpr hq'.2]

theorem restartFourCriticalAlpha_spec
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAlpha hb q ∈ restartFourAlphaInterval ∧
      restartFourCriticalResidual q (restartFourCriticalAlpha hb q) = 0 := by
  rw [restartFourCriticalAlpha_eq_core hb hq]
  exact restartFourCriticalAlphaCore_spec hb hq

private theorem restartFourCriticalAlpha_eventuallyEq_leftLocal
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourCriticalLocalAlpha hb restartFourQLowerEndpoint
        restartFourQLowerEndpoint_mem =ᶠ[nhds restartFourQLowerEndpoint]
      restartFourCriticalAlpha hb := by
  have hupper : ∀ᶠ x in nhds restartFourQLowerEndpoint,
      x < restartFourQUpperEndpoint :=
    eventually_lt_nhds restartFourQEndpoints_lt
  have hcore := restartFourCriticalLocalAlpha_eventually_eq_core_on_interval
    hb restartFourQLowerEndpoint_mem
  filter_upwards [hupper, hcore] with x hxupper hxcore
  by_cases hxlower : x < restartFourQLowerEndpoint
  · simp [restartFourCriticalAlpha, hxlower]
  · have hlower : restartFourQLowerEndpoint ≤ x := le_of_not_gt hxlower
    have hxq : x ∈ restartFourQInterval := by
      simpa [restartFourQInterval, restartFourQLowerEndpoint,
        restartFourQUpperEndpoint] using ⟨hlower, hxupper.le⟩
    have hnupper : ¬ restartFourQUpperEndpoint < x :=
      not_lt_of_ge hxupper.le
    simp only [restartFourCriticalAlpha, if_neg hxlower, if_neg hnupper]
    exact hxcore hxq

private theorem restartFourCriticalAlpha_eventuallyEq_rightLocal
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourCriticalLocalAlpha hb restartFourQUpperEndpoint
        restartFourQUpperEndpoint_mem =ᶠ[nhds restartFourQUpperEndpoint]
      restartFourCriticalAlpha hb := by
  have hlower : ∀ᶠ x in nhds restartFourQUpperEndpoint,
      restartFourQLowerEndpoint < x :=
    eventually_gt_nhds restartFourQEndpoints_lt
  have hcore := restartFourCriticalLocalAlpha_eventually_eq_core_on_interval
    hb restartFourQUpperEndpoint_mem
  filter_upwards [hlower, hcore] with x hxlower hxcore
  have hnfirst : ¬ x < restartFourQLowerEndpoint :=
    not_lt_of_ge hxlower.le
  by_cases hxupper : restartFourQUpperEndpoint < x
  · simp [restartFourCriticalAlpha, hnfirst, hxupper]
  · have hupper : x ≤ restartFourQUpperEndpoint := le_of_not_gt hxupper
    have hxq : x ∈ restartFourQInterval := by
      simpa [restartFourQInterval, restartFourQLowerEndpoint,
        restartFourQUpperEndpoint] using ⟨hxlower.le, hupper⟩
    simp only [restartFourCriticalAlpha, if_neg hnfirst, if_neg hxupper]
    exact hxcore hxq

private theorem restartFourCriticalAlpha_eventuallyEq_interiorLocal
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval)
    (hqlower : restartFourQLowerEndpoint < q)
    (hqupper : q < restartFourQUpperEndpoint) :
    restartFourCriticalLocalAlpha hb q hq =ᶠ[nhds q]
      restartFourCriticalAlpha hb := by
  have hlower : ∀ᶠ x in nhds q, restartFourQLowerEndpoint < x :=
    eventually_gt_nhds hqlower
  have hupper : ∀ᶠ x in nhds q, x < restartFourQUpperEndpoint :=
    eventually_lt_nhds hqupper
  have hcore := restartFourCriticalLocalAlpha_eventually_eq_core_on_interval hb hq
  filter_upwards [hlower, hupper, hcore] with x hxlower hxupper hxcore
  have hnfirst : ¬ x < restartFourQLowerEndpoint :=
    not_lt_of_ge hxlower.le
  have hnsecond : ¬ restartFourQUpperEndpoint < x :=
    not_lt_of_ge hxupper.le
  have hxq : x ∈ restartFourQInterval := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using ⟨hxlower.le, hxupper.le⟩
  simp only [restartFourCriticalAlpha, if_neg hnfirst, if_neg hnsecond]
  exact hxcore hxq

theorem restartFourCriticalAlpha_analyticOnNhd
    (hb : RestartFourCriticalAlphaBounds) :
    AnalyticOnNhd ℝ (restartFourCriticalAlpha hb) restartFourQInterval := by
  intro q hq
  have hq' : restartFourQLowerEndpoint ≤ q ∧
      q ≤ restartFourQUpperEndpoint := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using hq
  rcases hq'.1.eq_or_lt with hleft | hqlower
  · subst q
    exact (restartFourCriticalLocalAlpha_analyticAt hb
      restartFourQLowerEndpoint_mem).congr
        (restartFourCriticalAlpha_eventuallyEq_leftLocal hb)
  · rcases hq'.2.eq_or_lt with hright | hqupper
    · subst q
      exact (restartFourCriticalLocalAlpha_analyticAt hb
        restartFourQUpperEndpoint_mem).congr
          (restartFourCriticalAlpha_eventuallyEq_rightLocal hb)
    · exact (restartFourCriticalLocalAlpha_analyticAt hb hq).congr
        (restartFourCriticalAlpha_eventuallyEq_interiorLocal hb hq hqlower hqupper)

/-- The remaining sign information needed for positive amplitudes.  These are
three scalar inequalities on the same already-reduced `(q,a)` rectangle. -/
structure RestartFourCriticalPositivityBounds : Prop where
  normalZeroNeg : ∀ q ∈ restartFourQInterval,
    ∀ a ∈ restartFourAlphaInterval,
      restartFourDirectNormal q a 0 < 0
  normalOnePos : ∀ q ∈ restartFourQInterval,
    ∀ a ∈ restartFourAlphaInterval,
      0 < restartFourDirectNormal q a 1
  rateZeroPos : ∀ q ∈ restartFourQInterval,
    ∀ a ∈ restartFourAlphaInterval,
      0 < restartFourCriticalDirectionalRate q a 0

def restartFourCriticalAmplitudeBranch
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) (g : Fin 2) : ℝ :=
  restartFourCriticalAmplitude q (restartFourCriticalAlpha hb q) g

theorem restartFourCriticalAmplitudeBranch_analyticOnNhd
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds) :
    AnalyticOnNhd ℝ (restartFourCriticalAmplitudeBranch hb)
      restartFourQInterval := by
  apply AnalyticOnNhd.pi
  intro g q hq
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  have halpha := restartFourCriticalAlpha_analyticOnNhd hb q hq
  have hpair : AnalyticAt ℝ
      (fun x ↦ (x, restartFourCriticalAlpha hb x)) q :=
    analyticAt_id.prod halpha
  have hdir0 := (restartFourCriticalDirection_analyticOnNhd g
    (q, restartFourCriticalAlpha hb q) ⟨hq, ha⟩).comp
      (f := fun x : ℝ ↦ (x, restartFourCriticalAlpha hb x)) hpair
  have hdir : AnalyticAt ℝ
      (fun x ↦ restartFourCriticalDirection x
        (restartFourCriticalAlpha hb x) g) q := by
    simpa [Function.comp_def] using hdir0
  have hrate0 := (restartFourCriticalDirectionalRate_analyticOnNhd 0
    (q, restartFourCriticalAlpha hb q) ⟨hq, ha⟩).comp
      (f := fun x : ℝ ↦ (x, restartFourCriticalAlpha hb x)) hpair
  have hrate : AnalyticAt ℝ
      (fun x ↦ restartFourCriticalDirectionalRate x
        (restartFourCriticalAlpha hb x) 0) q := by
    simpa [Function.comp_def] using hrate0
  unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
  exact (analyticAt_const.mul hdir).div hrate
    (ne_of_gt (hp.rateZeroPos q hq (restartFourCriticalAlpha hb q) ha))

theorem restartFourCriticalAmplitudeBranch_pos
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    0 < restartFourCriticalAmplitudeBranch hb q g := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  have hrate := hp.rateZeroPos q hq (restartFourCriticalAlpha hb q) ha
  fin_cases g
  · unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
    simp only [restartFourCriticalDirection]
    exact div_pos (mul_pos (by norm_num) (hp.normalOnePos q hq _ ha)) hrate
  · unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
    simp only [restartFourCriticalDirection]
    exact div_pos (mul_pos (by norm_num)
      (neg_pos.mpr (hp.normalZeroNeg q hq _ ha))) hrate

theorem restartFourCriticalBranch_criticalEquations
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds)
    (qStar omegaStar : ℝ)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    RestartFourCriticalEquations
      (restartFourDataOf (restartFourCriticalAlpha hb)
        (restartFourCriticalAmplitudeBranch hb)
        restartFourDirectTangentVector qStar omegaStar)
      q (restartFourCriticalAlpha hb q)
      (restartFourCriticalAmplitudeBranch hb q) := by
  have ha := restartFourCriticalAlpha_spec hb hq
  change RestartFourCriticalEquations
    (restartFourDataOf (restartFourCriticalAlpha hb)
      (fun q g ↦ restartFourCriticalAmplitude q
        (restartFourCriticalAlpha hb q) g)
      restartFourDirectTangentVector qStar omegaStar)
    q (restartFourCriticalAlpha hb q)
      (restartFourCriticalAmplitude q (restartFourCriticalAlpha hb q))
  exact restartFourDataOf_criticalEquations_of_residual
    (restartFourCriticalAlpha hb) qStar omegaStar
    (ne_of_gt (hp.rateZeroPos q hq _ ha.1)) ha.2

/-- Exact two-by-two elimination behind uniqueness.  A positive solution of
the normal equation and both rate equations forces the scalar residual to
vanish and forces the amplitudes to be the explicit null-direction formula. -/
theorem restartFourPositiveCriticalSolution_reduction
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (qStar omegaStar : ℝ) {q a : ℝ} {c : Fin 2 → ℝ}
    (hA1 : 0 < restartFourDirectNormal q a 1)
    (hcpos : ∀ g, 0 < c g)
    (hcrit : RestartFourCriticalEquations
      (restartFourDataOf alpha amplitude restartFourDirectTangentVector
        qStar omegaStar) q a c) :
    restartFourCriticalResidual q a = 0 ∧
      c = restartFourCriticalAmplitude q a := by
  have hn := hcrit.1
  have hr0 := hcrit.2 0
  have hr1 := hcrit.2 1
  simp only [Fin.sum_univ_two, ← restartFourDirectNormal_eq_data] at hn
  simp only [Fin.sum_univ_two, ← restartFourDirectTangentRate_eq] at hr0 hr1
  let A0 := restartFourDirectNormal q a 0
  let A1 := restartFourDirectNormal q a 1
  let R00 := restartFourDirectTangentRate q a 0 0
  let R01 := restartFourDirectTangentRate q a 0 1
  let R10 := restartFourDirectTangentRate q a 1 0
  let R11 := restartFourDirectTangentRate q a 1 1
  let D0 := A1 * R00 - A0 * R01
  let D1 := A1 * R10 - A0 * R11
  change c 0 * A0 + c 1 * A1 = 0 at hn
  change c 0 * R00 + c 1 * R01 = 2 at hr0
  change c 0 * R10 + c 1 * R11 = 2 at hr1
  have hc0res : c 0 * (D0 - D1) = 0 := by
    dsimp [D0, D1]
    linear_combination A1 * (hr0 - hr1) - (R01 - R11) * hn
  have hresD : D0 - D1 = 0 :=
    (mul_eq_zero.mp hc0res).resolve_left (ne_of_gt (hcpos 0))
  have hres : restartFourCriticalResidual q a = 0 := by
    convert hresD using 1 <;>
      simp [restartFourCriticalResidual,
        restartFourCriticalDirectionalRate, restartFourCriticalDirection,
        Fin.sum_univ_two, D0, D1, A0, A1, R00, R01, R10, R11] <;>
      ring
  have hc0rate : c 0 * D0 = 2 * A1 := by
    dsimp [D0]
    linear_combination A1 * hr0 - R01 * hn
  have hc1rate : c 1 * D0 = 2 * (-A0) := by
    dsimp [D0]
    linear_combination (-A0) * hr0 + R00 * hn
  have hD0 : D0 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hc0rate
    dsimp [A1] at hc0rate
    linarith
  have hc0amp : c 0 = 2 * A1 / D0 := by
    rw [eq_div_iff hD0]
    exact hc0rate
  have hc1amp : c 1 = 2 * (-A0) / D0 := by
    rw [eq_div_iff hD0]
    exact hc1rate
  refine ⟨hres, funext fun g ↦ ?_⟩
  fin_cases g
  · convert hc0amp using 1 <;>
      simp [restartFourCriticalAmplitude, restartFourCriticalDirection,
        restartFourCriticalDirectionalRate, Fin.sum_univ_two,
        D0, A0, A1, R00, R01] <;> ring
  · convert hc1amp using 1 <;>
      simp [restartFourCriticalAmplitude, restartFourCriticalDirection,
        restartFourCriticalDirectionalRate, Fin.sum_univ_two,
        D0, A0, A1, R00, R01] <;> ring

/-- Global uniqueness on exactly the specified alpha interval, among exactly the
positive amplitudes quantified by the target certificate. -/
theorem restartFourCriticalBranch_unique_positive_solution
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds)
    (qStar omegaStar : ℝ)
    {q : ℝ} (hq : q ∈ restartFourQInterval)
    {a : ℝ} (ha : a ∈ restartFourAlphaInterval)
    {c : Fin 2 → ℝ} (hcpos : ∀ g, 0 < c g)
    (hcrit : RestartFourCriticalEquations
      (restartFourDataOf (restartFourCriticalAlpha hb)
        (restartFourCriticalAmplitudeBranch hb)
        restartFourDirectTangentVector qStar omegaStar) q a c) :
    a = restartFourCriticalAlpha hb q ∧
      c = restartFourCriticalAmplitudeBranch hb q := by
  have hreduce := restartFourPositiveCriticalSolution_reduction
    (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
    qStar omegaStar (hp.normalOnePos q hq a ha) hcpos hcrit
  have hcore := restartFourCriticalAlphaCore_spec hb hq
  have haCore : a = restartFourCriticalAlphaCore q :=
    (restartFourCriticalResidual_strictAntiOn hb hq).injOn
      ha hcore.1 (hreduce.1.trans hcore.2.symm)
  have haAlpha : a = restartFourCriticalAlpha hb q :=
    haCore.trans (restartFourCriticalAlpha_eq_core hb hq).symm
  refine ⟨haAlpha, ?_⟩
  change c = restartFourCriticalAmplitude q (restartFourCriticalAlpha hb q)
  simpa [haAlpha] using hreduce.2

/-- The complete exact critical-branch block consumed by the restart-four
algebraic certificate once the six reduced numerical inequalities are given. -/
theorem restartFourCriticalBranch_exactPackage
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds)
    (qStar omegaStar : ℝ) :
    AnalyticOnNhd ℝ (restartFourCriticalAlpha hb) restartFourQInterval ∧
    AnalyticOnNhd ℝ (restartFourCriticalAmplitudeBranch hb)
      restartFourQInterval ∧
    ∀ q ∈ restartFourQInterval,
      restartFourCriticalAlpha hb q ∈ restartFourAlphaInterval ∧
      RestartFourCriticalEquations
        (restartFourDataOf (restartFourCriticalAlpha hb)
          (restartFourCriticalAmplitudeBranch hb)
          restartFourDirectTangentVector qStar omegaStar)
        q (restartFourCriticalAlpha hb q)
          (restartFourCriticalAmplitudeBranch hb q) ∧
      (∀ a ∈ restartFourAlphaInterval, ∀ c : Fin 2 → ℝ,
        (∀ g, 0 < c g) →
        RestartFourCriticalEquations
          (restartFourDataOf (restartFourCriticalAlpha hb)
            (restartFourCriticalAmplitudeBranch hb)
            restartFourDirectTangentVector qStar omegaStar) q a c →
          a = restartFourCriticalAlpha hb q ∧
            c = restartFourCriticalAmplitudeBranch hb q) ∧
      (∀ g : Fin 2, 0 < restartFourCriticalAmplitudeBranch hb q g) := by
  refine ⟨restartFourCriticalAlpha_analyticOnNhd hb,
    restartFourCriticalAmplitudeBranch_analyticOnNhd hb hp, ?_⟩
  intro q hq
  refine ⟨(restartFourCriticalAlpha_spec hb hq).1,
    restartFourCriticalBranch_criticalEquations hb hp qStar omegaStar hq,
    ?_, restartFourCriticalAmplitudeBranch_pos hb hp hq⟩
  intro a ha c hcpos hcrit
  exact restartFourCriticalBranch_unique_positive_solution
    hb hp qStar omegaStar hq ha hcpos hcrit

end

end ProofProject
