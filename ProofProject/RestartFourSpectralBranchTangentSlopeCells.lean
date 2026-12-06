module

public import ProofProject.RestartFourCriticalAlphaQSharperNumerators1
public import ProofProject.RestartFourCriticalAlphaQTightNumerators0
public import ProofProject.RestartFourCriticalAlphaQTightNumerators1
public import ProofProject.RestartFourCriticalAlphaQTightNumeratorValues
public import ProofProject.RestartFourCriticalAlphaQTightBasicCells
public import ProofProject.RestartFourCriticalAlphaTightRateBranchBounds
public import ProofProject.RestartFourCriticalAlphaTightRateCertificate
public import ProofProject.RestartFourSpectralDerivativeAssembly

@[expose] public section


/-!
# Total-q tangent-value slopes on the restart-four critical branch

The fixed-alpha part is evaluated only from the already certified endpoint
numerator jets.  The exact chain rule then adds the certified alpha partial
times the implicit branch slope.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

lemma restartFourTangentRatePlusFixedAlphaQDeriv_eq_scalarCells
    (q a h0 h1 x y : ℝ) :
    restartFourTangentRatePlusFixedAlphaQDerivArithmetic q a h0 h1 x y =
      restartFourTangentRateQScalarCellsArithmetic
        (restartFourDeltaQuotientArithmetic q h0 h1 0)
        (restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 0)
        (restartFourDeltaQuotientArithmetic q h0 h1 1)
        (restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 1)
        (restartFourDeltaPlusArithmetic h0 h1 y)
        (restartFourDeltaPlusFixedAlphaQDerivArithmetic h0 h1 y)
        y (restartFourPlusRootQDerivArithmetic y)
        (restartFourVCArithmetic x)
        (restartFourNumeratorVCFixedAlphaQDerivArithmetic x)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x 0)
        (restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x 1)
        (restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x 1) := by
  simp only [restartFourTangentRatePlusFixedAlphaQDerivArithmetic,
    restartFourTangentRatePlusJet,
    restartFourTangentRateQScalarCellsArithmetic,
    restartFourDeltaQuotientFixedAlphaQDerivArithmetic,
    restartFourDeltaPlusFixedAlphaQDerivArithmetic,
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic,
    restartFourNumeratorVCFixedAlphaQDerivArithmetic,
    restartFourNumeratorVCJet,
    restartFourDeltaQuotientJet_value,
    restartFourDeltaPlusJet_value,
    restartFourNumeratorPlusJet_value,
    restartFourVCJet_value,
    restartFourEndpointLinearJet,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div]

/-- Exact fixed-alpha q derivative underlying the tangent-cell chain rule. -/
theorem restartFourDirectTangentRateFixedAlphaQ_hasDerivWithinAt_explicit
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    HasDerivWithinAt
      (fun t ↦ restartFourDirectTangentRate t
        (restartFourCriticalAlpha hb q) h g)
      (restartFourTangentRatePlusFixedAlphaQDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h))
      restartFourQInterval q := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let y := restartFourExternalScalar q h
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet := ⟨a, 0⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx : RestartFourScalarJet :=
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
  let jy : RestartFourScalarJet :=
    ⟨y, restartFourPlusRootQDerivArithmetic y⟩
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hjq : jq.RealizesAt id q := by
    simpa [jq] using realizesAt_mk (hasDerivAt_id q)
  have hja : ja.RealizesAt (fun _ : ℝ ↦ a) q := by
    simpa [ja, RestartFourScalarJet.const] using realizesAt_const a q
  have hjh0 : jh0.RealizesAt
      (fun t ↦ restartFourMinusRootBranch t 2) q := by
    simpa [jh0, h0] using
      realizesAt_mk (restartFourMinusRootBranch_hasDerivAt hq 2)
  have hjh1 : jh1.RealizesAt
      (fun t ↦ restartFourMinusRootBranch t 5) q := by
    simpa [jh1, h1] using
      realizesAt_mk (restartFourMinusRootBranch_hasDerivAt hq 5)
  have hjx : jx.RealizesAt
      (fun t ↦ restartFourExternalScalar t g) q := by
    simpa [jx, x, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex g))
  have hjy : jy.RealizesAt
      (fun t ↦ restartFourExternalScalar t h) q := by
    simpa [jy, y, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex h))
  have hdena : (a - h0) * (a - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num [restartFourAlphaInterval] at haClosed hh0 hh1 ⊢ <;> linarith
  have hdenx : (x - h0) * (x - h1) ≠ 0 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [x] at hx hh0 hh1 ⊢ <;> linarith
    · have hx := restartFourCritical_externalOne_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [x] at hx hh0 hh1 ⊢ <;> linarith
  have hdeny : (y - h0) * (y - h1) ≠ 0 := by
    fin_cases h
    · have hy := restartFourCritical_externalZero_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [y] at hy hh0 hh1 ⊢ <;> linarith
    · have hy := restartFourCritical_externalOne_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [y] at hy hh0 hh1 ⊢ <;> linarith
  have hden0 : ((0 : ℝ) - h0) * ((0 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hden1 : ((1 : ℝ) - h0) * ((1 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hxa : x ≠ a := by
    simpa [x, a] using restartFourExternalScalar_ne_alpha hq haClosed g
  have hzeroa : (0 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at haClosed ⊢
    linarith
  have honea : (1 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at haClosed ⊢
    linarith
  have hxzero : x ≠ 0 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      norm_num [x] at hx ⊢
      linarith
    · have hx := restartFourCritical_externalOne_mem hq
      norm_num [x] at hx ⊢
      linarith
  have hxone : x ≠ 1 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      norm_num [x] at hx ⊢
      linarith
    · have hx := restartFourCritical_externalOne_mem hq
      norm_num [x] at hx ⊢
      linarith
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have hd0ne : restartFourDeltaQuotientArithmetic q h0 h1 0 ≠ 0 := by
    have hd0 := restartFourCritical_alphaDeriv_d0_raw q hq' h0 hh0 h1 hh1
    intro hz
    rw [hz] at hd0
    norm_num at hd0
  have hd1ne : restartFourDeltaQuotientArithmetic q h0 h1 1 ≠ 0 := by
    have hd1 := restartFourCritical_alphaDeriv_d1_raw q hq' h0 hh0 h1 hh1
    intro hz
    rw [hz] at hd1
    norm_num at hd1
  have hjdy := restartFourDeltaPlusJet_realizesAt hjh0 hjh1 hjy hdeny
  have hj := restartFourTangentRatePlusJet_realizesAt
    hjq hja hjh0 hjh1 hjx hjy hjdy
    hdena hdenx hden0 hden1 hpa hqa hxa hzeroa honea
    hxzero hxone hd0ne hd1ne
  have hexplicit : HasDerivAt
      (fun t ↦ restartFourTangentRatePlusArithmetic t a
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t g)
        (restartFourExternalScalar t h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch t 2)
          (restartFourMinusRootBranch t 5)
          (restartFourExternalScalar t h)))
      (restartFourTangentRatePlusFixedAlphaQDerivArithmetic
        q a h0 h1 x y) q := by
    simpa [restartFourTangentRatePlusFixedAlphaQDerivArithmetic,
      jq, ja, jh0, jh1, jx, jy, a, h0, h1, x, y] using hj.1
  refine hexplicit.hasDerivWithinAt.congr_of_mem ?_ hq
  intro t ht
  simpa [a] using restartFourDirectTangentRate_eq_plusArithmetic
    ht haClosed h g

theorem restartFourDirectTangentRateFixedAlphaQ_deriv_eq_explicit
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    deriv (fun t ↦ restartFourDirectTangentRate t
        (restartFourCriticalAlpha hb q) h g) q =
      restartFourTangentRatePlusFixedAlphaQDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  have hpair : AnalyticAt ℝ
      (fun t : ℝ ↦ (t, restartFourCriticalAlpha hb q)) q :=
    analyticAt_id.prod analyticAt_const
  have hf := restartFourDirectTangentRate_analyticOnNhd h g
    (q, restartFourCriticalAlpha hb q) ⟨hq, ha⟩
  have hcomp : AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ restartFourDirectTangentRate qa.1 qa.2 h g) ∘
        (fun t : ℝ ↦ (t, restartFourCriticalAlpha hb q))) q :=
    AnalyticAt.comp
      (g := fun qa : ℝ × ℝ ↦ restartFourDirectTangentRate qa.1 qa.2 h g)
      (f := fun t : ℝ ↦ (t, restartFourCriticalAlpha hb q)) hf hpair
  change AnalyticAt ℝ (fun t : ℝ ↦ restartFourDirectTangentRate t
    (restartFourCriticalAlpha hb q) h g) q at hcomp
  have hdiff := hcomp.differentiableAt
  have hu := restartFourQInterval_uniqueDiffOn q hq
  calc
    deriv (fun t ↦ restartFourDirectTangentRate t
        (restartFourCriticalAlpha hb q) h g) q =
        derivWithin (fun t ↦ restartFourDirectTangentRate t
          (restartFourCriticalAlpha hb q) h g) restartFourQInterval q :=
      (hdiff.derivWithin hu).symm
    _ = restartFourTangentRatePlusFixedAlphaQDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) :=
      (restartFourDirectTangentRateFixedAlphaQ_hasDerivWithinAt_explicit
        hb hq h g).derivWithin hu

macro "restart_four_tangent_q_slope_cells_certificate" : tactic =>
  `(tactic| simp only [restartFourTangentRateQScalarCellsArithmetic,
      restartFourEndpointLinearJet,
      restartFourVCArithmetic, restartFourNumeratorVCFixedAlphaQDerivArithmetic,
      restartFourNumeratorVCJet, restartFourVCJet,
      restartFourPArithmeticJet, restartFourPArithmeticValue,
      restartFourPlusRootQDerivArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
      restartFourRDerivativeArithmetic, restartFourRArithmetic,
      RestartFourScalarJet.const, RestartFourScalarJet.add,
      RestartFourScalarJet.neg, RestartFourScalarJet.sub,
      RestartFourScalarJet.mul, RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

private theorem restartFourTangentFixedQSlope00_cells_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ dy0 ∈ Icc (-3417331 / 10000000 : ℝ) (-3417330 / 10000000 : ℝ),
    ∀ dy0q ∈ Icc (7143347 / 10000000 : ℝ) (7143348 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d0q ∈ Icc (6320527 / 100000000 : ℝ) (6320528 / 100000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ d1q ∈ Icc (5580015 / 100000000 : ℝ) (5580016 / 100000000 : ℝ),
    ∀ n00 ∈ Icc (-2294520237 / 1000 : ℝ) (-2294520236 / 1000 : ℝ),
    ∀ n00q ∈ Icc (1247207 : ℝ) (1247209 : ℝ),
    ∀ n01 ∈ Icc (5152333775 / 1000 : ℝ) (5152333776 / 1000 : ℝ),
    ∀ n01q ∈ Icc (-17949887 / 10 : ℝ) (-17949883 / 10 : ℝ),
    restartFourTangentRateQScalarCellsArithmetic
        d0 d0q d1 d1q dy0 dy0q x0
        (restartFourPlusRootQDerivArithmetic x0)
        (restartFourVCArithmetic x0)
        (restartFourNumeratorVCFixedAlphaQDerivArithmetic x0)
        n00 n00q n01 n01q ∈ Icc (4406.8 : ℝ) (4407.9 : ℝ) := by
  restart_four_tangent_q_slope_cells_certificate

set_option maxHeartbeats 800000 in
private theorem restartFourTangentFixedQSlope01_cells_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ dy0 ∈ Icc (-3417331 / 10000000 : ℝ) (-3417330 / 10000000 : ℝ),
    ∀ dy0q ∈ Icc (7143347 / 10000000 : ℝ) (7143348 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d0q ∈ Icc (6320527 / 100000000 : ℝ) (6320528 / 100000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ d1q ∈ Icc (5580015 / 100000000 : ℝ) (5580016 / 100000000 : ℝ),
    ∀ n10 ∈ Icc (-15824417 / 100000 : ℝ) (-15824415 / 100000 : ℝ),
    ∀ n10q ∈ Icc (-49.82977 : ℝ) (-49.82965 : ℝ),
    ∀ n11 ∈ Icc (7513789 / 100000 : ℝ) (7513791 / 100000 : ℝ),
    ∀ n11q ∈ Icc (23.98095 : ℝ) (23.98110 : ℝ),
    restartFourTangentRateQScalarCellsArithmetic
        d0 d0q d1 d1q dy0 dy0q x0
        (restartFourPlusRootQDerivArithmetic x0)
        (restartFourVCArithmetic x1)
        (restartFourNumeratorVCFixedAlphaQDerivArithmetic x1)
        n10 n10q n11 n11q ∈ Icc (-81.971 : ℝ) (-81.9706 : ℝ) := by
  restart_four_tangent_q_slope_cells_certificate

set_option maxHeartbeats 800000 in
private theorem restartFourTangentFixedQSlope10_cells_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ dy1 ∈ Icc (-2265996 / 10000000 : ℝ) (-2265995 / 10000000 : ℝ),
    ∀ dy1q ∈ Icc (-561826 / 10000000 : ℝ) (-561825 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d0q ∈ Icc (6320527 / 100000000 : ℝ) (6320528 / 100000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ d1q ∈ Icc (5580015 / 100000000 : ℝ) (5580016 / 100000000 : ℝ),
    ∀ n00 ∈ Icc (-2294520237 / 1000 : ℝ) (-2294520236 / 1000 : ℝ),
    ∀ n00q ∈ Icc (1247207 : ℝ) (1247209 : ℝ),
    ∀ n01 ∈ Icc (5152333775 / 1000 : ℝ) (5152333776 / 1000 : ℝ),
    ∀ n01q ∈ Icc (-17949887 / 10 : ℝ) (-17949883 / 10 : ℝ),
    restartFourTangentRateQScalarCellsArithmetic
        d0 d0q d1 d1q dy1 dy1q x1
        (restartFourPlusRootQDerivArithmetic x1)
        (restartFourVCArithmetic x0)
        (restartFourNumeratorVCFixedAlphaQDerivArithmetic x0)
        n00 n00q n01 n01q ∈ Icc (446.0 : ℝ) (446.9 : ℝ) := by
  restart_four_tangent_q_slope_cells_certificate

private theorem restartFourTangentFixedQSlope11_cells_raw :
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ dy1 ∈ Icc (-2265996 / 10000000 : ℝ) (-2265995 / 10000000 : ℝ),
    ∀ dy1q ∈ Icc (-561826 / 10000000 : ℝ) (-561825 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d0q ∈ Icc (6320527 / 100000000 : ℝ) (6320528 / 100000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ d1q ∈ Icc (5580015 / 100000000 : ℝ) (5580016 / 100000000 : ℝ),
    ∀ n10 ∈ Icc (-15824417 / 100000 : ℝ) (-15824415 / 100000 : ℝ),
    ∀ n10q ∈ Icc (-49.82977 : ℝ) (-49.82965 : ℝ),
    ∀ n11 ∈ Icc (7513789 / 100000 : ℝ) (7513791 / 100000 : ℝ),
    ∀ n11q ∈ Icc (23.98095 : ℝ) (23.98110 : ℝ),
    restartFourTangentRateQScalarCellsArithmetic
        d0 d0q d1 d1q dy1 dy1q x1
        (restartFourPlusRootQDerivArithmetic x1)
        (restartFourVCArithmetic x1)
        (restartFourNumeratorVCFixedAlphaQDerivArithmetic x1)
        n10 n10q n11 n11q ∈ Icc (-3.2284 : ℝ) (-3.2282 : ℝ) := by
  restart_four_tangent_q_slope_cells_certificate

private theorem restartFourTangentTotalSlope00_cells_raw :
    ∀ tq ∈ Icc (4406.8 : ℝ) (4407.9 : ℝ),
    ∀ ta ∈ Icc (-54080.8 : ℝ) (-54080.4 : ℝ),
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    tq + ta * alphaSlope ∈ Icc (27214.1 : ℝ) (27215.7 : ℝ) := by
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourTangentTotalSlope01_cells_raw :
    ∀ tq ∈ Icc (-81.971 : ℝ) (-81.9706 : ℝ),
    ∀ ta ∈ Icc (-21.20067 : ℝ) (-21.20063 : ℝ),
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    tq + ta * alphaSlope ∈ Icc (-73.0301 : ℝ) (-73.0295 : ℝ) := by
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourTangentTotalSlope10_cells_raw :
    ∀ tq ∈ Icc (446.0 : ℝ) (446.9 : ℝ),
    ∀ ta ∈ Icc (311467.5 : ℝ) (311467.9 : ℝ),
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    tq + ta * alphaSlope ∈ Icc (-130910.9 : ℝ) (-130908.3 : ℝ) := by
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourTangentTotalSlope11_cells_raw :
    ∀ tq ∈ Icc (-3.2284 : ℝ) (-3.2282 : ℝ),
    ∀ ta ∈ Icc (2.04988 : ℝ) (2.04992 : ℝ),
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    tq + ta * alphaSlope ∈ Icc (-4.0930 : ℝ) (-4.0926 : ℝ) := by
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalSpectralTangentSlopeBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let c := restartFourCriticalSpectralCellJets hb q
    c.t00.slope ∈ Icc (27214.1 : ℝ) (27215.7 : ℝ) ∧
      c.t01.slope ∈ Icc (-73.0301 : ℝ) (-73.0295 : ℝ) ∧
      c.t10.slope ∈ Icc (-130910.9 : ℝ) (-130908.3 : ℝ) ∧
      c.t11.slope ∈ Icc (-4.0930 : ℝ) (-4.0926 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha := restartFourCriticalAlpha_mem_transported hb hq
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hd0 := restartFourCriticalAlphaQTightD0Value_raw
    q hq' h0 hh0 h1 hh1
  have hd0q := restartFourCriticalAlphaQTightD0Slope_raw
    q hq' h0 hh0 h1 hh1
  have hd1 := restartFourCriticalAlphaQTightD1Value_raw
    q hq' h0 hh0 h1 hh1
  have hd1q := restartFourCriticalAlphaQTightD1Slope_raw
    q hq' h0 hh0 h1 hh1
  have hdy0 := restartFourCriticalAlphaQTightDX0Value_raw
    h0 hh0 h1 hh1 x0 hx0
  have hdy0q := restartFourCriticalAlphaQTightDX0Slope_raw
    h0 hh0 h1 hh1 x0 hx0
  have hdy1 := restartFourCriticalAlphaQTightDX1Value_raw
    h0 hh0 h1 hh1 x1 hx1
  have hdy1q := restartFourCriticalAlphaQTightDX1Slope_raw
    h0 hh0 h1 hh1 x1 hx1
  have hn00 := restartFourCriticalAlphaQTightNumeratorValue00_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hn01 := restartFourCriticalAlphaQTightNumeratorValue01_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hn10 := restartFourCriticalAlphaQTightNumeratorValue10_raw
    q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hn11 := restartFourCriticalAlphaQTightNumeratorValue11_raw
    q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hn00q := restartFourCriticalAlphaQTightNumerator00_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hn01q := restartFourCriticalAlphaQTightNumerator01_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hn10q := restartFourCriticalAlphaQSharperNumerator10_raw
    q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hn11q := restartFourCriticalAlphaQSharperNumerator11_raw
    q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hfixed00 :
      restartFourTangentRatePlusFixedAlphaQDerivArithmetic
        q a h0 h1 x0 x0 ∈ Icc (4406.8 : ℝ) (4407.9 : ℝ) := by
    rw [restartFourTangentRatePlusFixedAlphaQDeriv_eq_scalarCells]
    exact restartFourTangentFixedQSlope00_cells_raw
      x0 hx0 _ hdy0 _ hdy0q _ hd0 _ hd0q _ hd1 _ hd1q
      _ hn00 _ hn00q _ hn01 _ hn01q
  have hfixed01 :
      restartFourTangentRatePlusFixedAlphaQDerivArithmetic
        q a h0 h1 x1 x0 ∈ Icc (-81.971 : ℝ) (-81.9706 : ℝ) := by
    rw [restartFourTangentRatePlusFixedAlphaQDeriv_eq_scalarCells]
    exact restartFourTangentFixedQSlope01_cells_raw
      x0 hx0 x1 hx1 _ hdy0 _ hdy0q _ hd0 _ hd0q _ hd1 _ hd1q
      _ hn10 _ hn10q _ hn11 _ hn11q
  have hfixed10 :
      restartFourTangentRatePlusFixedAlphaQDerivArithmetic
        q a h0 h1 x0 x1 ∈ Icc (446.0 : ℝ) (446.9 : ℝ) := by
    rw [restartFourTangentRatePlusFixedAlphaQDeriv_eq_scalarCells]
    exact restartFourTangentFixedQSlope10_cells_raw
      x0 hx0 x1 hx1 _ hdy1 _ hdy1q _ hd0 _ hd0q _ hd1 _ hd1q
      _ hn00 _ hn00q _ hn01 _ hn01q
  have hfixed11 :
      restartFourTangentRatePlusFixedAlphaQDerivArithmetic
        q a h0 h1 x1 x1 ∈ Icc (-3.2284 : ℝ) (-3.2282 : ℝ) := by
    rw [restartFourTangentRatePlusFixedAlphaQDeriv_eq_scalarCells]
    exact restartFourTangentFixedQSlope11_cells_raw
      x1 hx1 _ hdy1 _ hdy1q _ hd0 _ hd0q _ hd1 _ hd1q
      _ hn10 _ hn10q _ hn11 _ hn11q
  have halpha := restartFourCriticalAlpha_deriv_tightBounds hb hq
  have ht00 :
      (restartFourCriticalTangentRateCellJet hb q 0 0).slope ∈
        Icc (27214.1 : ℝ) (27215.7 : ℝ) := by
    rw [restartFourCriticalTangentRateCellJet_slope_eq_chain hb hq 0 0,
      restartFourDirectTangentRateFixedAlphaQ_deriv_eq_explicit hb hq 0 0]
    exact restartFourTangentTotalSlope00_cells_raw _ (by simpa [a, h0, h1, x0] using hfixed00)
      _ (restartFourDirectTangentRateAlpha00_tightBounds hb hq) _ halpha
  have ht01 :
      (restartFourCriticalTangentRateCellJet hb q 0 1).slope ∈
        Icc (-73.0301 : ℝ) (-73.0295 : ℝ) := by
    rw [restartFourCriticalTangentRateCellJet_slope_eq_chain hb hq 0 1,
      restartFourDirectTangentRateFixedAlphaQ_deriv_eq_explicit hb hq 0 1]
    exact restartFourTangentTotalSlope01_cells_raw _ (by simpa [a, h0, h1, x0, x1] using hfixed01)
      _ (restartFourDirectTangentRateAlpha01_tightBounds hb hq) _ halpha
  have ht10 :
      (restartFourCriticalTangentRateCellJet hb q 1 0).slope ∈
        Icc (-130910.9 : ℝ) (-130908.3 : ℝ) := by
    rw [restartFourCriticalTangentRateCellJet_slope_eq_chain hb hq 1 0,
      restartFourDirectTangentRateFixedAlphaQ_deriv_eq_explicit hb hq 1 0]
    exact restartFourTangentTotalSlope10_cells_raw _ (by simpa [a, h0, h1, x0, x1] using hfixed10)
      _ (restartFourDirectTangentRateAlpha10_tightBounds hb hq) _ halpha
  have ht11 :
      (restartFourCriticalTangentRateCellJet hb q 1 1).slope ∈
        Icc (-4.0930 : ℝ) (-4.0926 : ℝ) := by
    rw [restartFourCriticalTangentRateCellJet_slope_eq_chain hb hq 1 1,
      restartFourDirectTangentRateFixedAlphaQ_deriv_eq_explicit hb hq 1 1]
    exact restartFourTangentTotalSlope11_cells_raw _ (by simpa [a, h0, h1, x1] using hfixed11)
      _ (restartFourDirectTangentRateAlpha11_tightBounds hb hq) _ halpha
  simpa [restartFourCriticalTangentRateCellJet] using
    And.intro ht00 (And.intro ht01 (And.intro ht10 ht11))

end

end ProofProject
