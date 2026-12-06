module

public import ProofProject.SpectralNormalizedElevationZeroSlice

@[expose] public section


/-!
# A normalized tangent-rate carrier for elevation

This module separates the analytic kernel limit from the algebraic
tangent contraction. A carrier supplies the two normalized polynomial
jets and their joint analyticity. Its zero slice is required to be an actual
witness tangent construction; the equality with
`scalarHopfDApply` is then proved below, rather than stored as an assumption.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 1000000

/-! ## The part of a tangent construction used by the rate formula -/

/-- The three polynomial witnesses from `IsScalarHopfTangentConstruction`
which enter the external tangent-rate calculation. -/
structure ScalarHopfTangentRateWitness {r : ℕ} (hr : 2 ≤ r)
    (P Q : ℝ[X]) (C0 : ℝ) (Delta : ℝ[X]) (a x normal : ℝ)
    (tangent : Fin (r - 1) → ℝ) where
  KP : ℝ[X]
  KQ : ℝ[X]
  L : ℝ[X]
  L_identity : (X - C a) * L = Delta - C (Delta.eval a)
  tangent_C : tangent (scalarHopfCIndex hr) =
    4 * (P.eval x ^ 2 + C0)
  factor_identity :
    let pG := C (-4 * P.eval x) * KP
    let qG := C (4 * P.eval x) * KQ
    let VH := scalarHopfHVariation hr tangent
    pG * Q + P * qG - C (tangent (scalarHopfCIndex hr)) -
      C normal * L = Delta * VH

namespace ScalarHopfTangentRateWitness

def pPolynomial {r : ℕ} {hr : 2 ≤ r}
    {P Q : ℝ[X]} {C0 : ℝ} {Delta : ℝ[X]} {a x normal : ℝ}
    {tangent : Fin (r - 1) → ℝ}
    (w : ScalarHopfTangentRateWitness hr P Q C0 Delta a x normal tangent) :
    ℝ[X] := C (-4 * P.eval x) * w.KP

def qPolynomial {r : ℕ} {hr : 2 ≤ r}
    {P Q : ℝ[X]} {C0 : ℝ} {Delta : ℝ[X]} {a x normal : ℝ}
    {tangent : Fin (r - 1) → ℝ}
    (w : ScalarHopfTangentRateWitness hr P Q C0 Delta a x normal tangent) :
    ℝ[X] := C (4 * P.eval x) * w.KQ

end ScalarHopfTangentRateWitness

/-- Every full tangent construction contains the smaller witness needed
for its external-rate formula. -/
theorem nonempty_scalarHopfTangentRateWitness_of_construction
    {r : ℕ} {hr : 2 ≤ r} {P Q : ℝ[X]} {C0 : ℝ} {Delta : ℝ[X]}
    {a x normal : ℝ} {tangent : Fin (r - 1) → ℝ}
    (hconstruction :
      IsScalarHopfTangentConstruction hr P Q C0 Delta a x normal tangent) :
    Nonempty
      (ScalarHopfTangentRateWitness hr P Q C0 Delta a x normal tangent) := by
  rcases hconstruction with
    ⟨_AP, _BP, _AQ, _BQ, _UP, _UQ, KP, KQ, L,
      _hPfactor, _hBPdegree, _hQfactor, _hBQdegree,
      _hUPidentity, _hUQidentity, _hKPidentity, _hKQidentity,
      hLidentity, hVC, hfactor⟩
  exact ⟨{
    KP := KP
    KQ := KQ
    L := L
    L_identity := hLidentity
    tangent_C := hVC
    factor_identity := hfactor }⟩

/-- Algebraic identity at an arbitrary second external node.
No limiting or analytic assumption occurs here. -/
theorem scalarHopfDApply_eq_rateFormula_of_witness
    {r : ℕ} (hr : 2 ≤ r)
    (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (externalRoot : ℝ → Fin 2 → ℝ)
    (P Q : ℝ[X]) (C0 q a : ℝ) (h g : Fin 2)
    (normal : ℝ) (tangent : Fin (r - 1) → ℝ)
    (w : ScalarHopfTangentRateWitness hr P Q C0
      (scalarHopfDelta coreRoot q) a (externalRoot q g) normal tangent)
    (hha : externalRoot q h ≠ a) :
    scalarHopfDApply hr coreRoot externalRoot C0 q h tangent =
      (-2 / C0) *
        (w.pPolynomial.eval (externalRoot q h) *
              Q.eval (externalRoot q h) +
          P.eval (externalRoot q h) *
              w.qPolynomial.eval (externalRoot q h) +
          tangent (scalarHopfCIndex hr) -
          normal *
            (((scalarHopfDelta coreRoot q).eval (externalRoot q h) -
                (scalarHopfDelta coreRoot q).eval a) /
              (externalRoot q h - a))) := by
  let xh := externalRoot q h
  let Delta := scalarHopfDelta coreRoot q
  have hL := congrArg (fun p : ℝ[X] ↦ p.eval xh) w.L_identity
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hL
  have hLeval : w.L.eval xh =
      (Delta.eval xh - Delta.eval a) / (xh - a) := by
    apply (eq_div_iff (sub_ne_zero.mpr hha)).2
    simpa [mul_comm] using hL
  have hfactor := congrArg (fun p : ℝ[X] ↦ p.eval xh) w.factor_identity
  simp only [eval_sub, eval_add, eval_mul, eval_C] at hfactor
  have hfactor' : w.pPolynomial.eval xh * Q.eval xh +
        P.eval xh * w.qPolynomial.eval xh -
          tangent (scalarHopfCIndex hr) - normal * w.L.eval xh =
        Delta.eval xh * (scalarHopfHVariation hr tangent).eval xh := by
    simpa [ScalarHopfTangentRateWitness.pPolynomial,
      ScalarHopfTangentRateWitness.qPolynomial, Delta] using hfactor
  rw [hLeval] at hfactor'
  unfold scalarHopfDApply
  dsimp only
  change (-2 / C0) *
      (Delta.eval xh * (scalarHopfHVariation hr tangent).eval xh +
        2 * tangent (scalarHopfCIndex hr)) = _
  apply congrArg (fun z : ℝ ↦ (-2 / C0) * z)
  linarith

/-! ## Analytic normalized jet carrier -/

/-- The exact analytic datum left by the Gram matrix reduction. The zero-slice witness condition
is a polynomial identity, not a pre-assumed equality of tangent rates. -/
structure SpectralNormalizedTangentJetCarrier {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  pValue : ((ℝ × ℝ) × ℝ) → Fin 2 → ℝ → ℝ
  qValue : ((ℝ × ℝ) × ℝ) → Fin 2 → ℝ → ℝ
  p_joint_analyticAt : ∀ g t,
    AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦ pValue z.1 g z.2)
      (((source.parameter, source.germ.recovery source.parameter), 0), t)
  q_joint_analyticAt : ∀ g t,
    AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦ qValue z.1 g z.2)
      (((source.parameter, source.germ.recovery source.parameter), 0), t)
  zeroSlice_witness : ∀ᶠ qa in
      nhds (source.parameter, source.germ.recovery source.parameter),
    ∀ g : Fin 2, ∃ w : ScalarHopfTangentRateWitness
        (by have hr := source.restart_ge_four; omega : 2 ≤ r)
        (source.P qa.1) (source.Q qa.1) source.C0
        (scalarHopfDelta source.germ.coreRoot qa.1) qa.2
        (source.germ.externalRoot qa.1 g)
        (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
          qa.1 qa.2 g)
        (source.germ.tangent qa.1 qa.2 g),
      ∀ t,
        pValue ((qa.1, qa.2), 0) g t = w.pPolynomial.eval t ∧
        qValue ((qa.1, qa.2), 0) g t = w.qPolynomial.eval t

namespace SpectralNormalizedTangentJetCarrier

/-- The normalized external tangent contraction built from a carrier. -/
def rate {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (qae : (ℝ × ℝ) × ℝ) (h g : Fin 2) : ℝ :=
  let x := spectralParametricExternalRoot source
    (qae.1.1, qae.2) h
  (-2 / source.C0) *
    (carrier.pValue qae g x *
          spectralParametricNormalizedQValue source qae x +
      spectralParametricNormalizedPValue source qae x *
          carrier.qValue qae g x +
      spectralParametricNormalizedVC source qae g -
      spectralParametricNormalizedNormalCoeff source qae g *
        ((spectralParametricNormalizedDeltaValue source qae x -
            spectralParametricNormalizedDeltaValue source qae qae.1.2) /
          (x - qae.1.2)))

/-- Joint analyticity of the complete normalized two-by-two tangent-rate
matrix follows from joint analyticity of its two kernel jets. -/
theorem rate_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (h g : Fin 2) :
    AnalyticAt ℝ (fun qae ↦ carrier.rate qae h g)
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  let a := source.germ.recovery source.parameter
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  let xh : ((ℝ × ℝ) × ℝ) → ℝ := fun qae ↦
    spectralParametricExternalRoot source (qae.1.1, qae.2) h
  have hxh : AnalyticAt ℝ xh base :=
    spectralParametricExternalRoot_apply_analyticAt source a h
  have hxhBase : xh base = source.germ.externalRoot source.parameter h := by
    simp [xh, base, a]
  have ha : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base :=
    analyticAt_snd.comp analyticAt_fst
  have hjetMap : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae, xh qae)) base :=
    analyticAt_id.prod hxh
  have hp : AnalyticAt ℝ
      (fun qae ↦ carrier.pValue qae g (xh qae)) base := by
    have hjoint := carrier.p_joint_analyticAt g
      (source.germ.externalRoot source.parameter h)
    change AnalyticAt ℝ
      ((fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
          carrier.pValue z.1 g z.2) ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae, xh qae)) base
    exact hjoint.comp_of_eq hjetMap (by simp [base, a, hxhBase])
  have hq : AnalyticAt ℝ
      (fun qae ↦ carrier.qValue qae g (xh qae)) base := by
    have hjoint := carrier.q_joint_analyticAt g
      (source.germ.externalRoot source.parameter h)
    change AnalyticAt ℝ
      ((fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
          carrier.qValue z.1 g z.2) ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae, xh qae)) base
    exact hjoint.comp_of_eq hjetMap (by simp [base, a, hxhBase])
  have hPx := spectralParametricNormalizedPValue_analyticAt_comp
    source a hxh
  have hQx := spectralParametricNormalizedQValue_analyticAt_comp
    source a hxh
  have hVC := spectralParametricNormalizedVC_analyticAt source g
  have hA := spectralParametricNormalizedNormalCoeff_analyticAt source g
  have hDx := spectralParametricNormalizedDeltaValue_analyticAt_comp
    source a hxh
  have hDa := spectralParametricNormalizedDeltaValue_analyticAt_comp
    source a ha
  have hxma : xh base - base.1.2 ≠ 0 := by
    simpa [base, a, hxhBase] using
      sub_ne_zero.mpr (source.recovery_external_ne h)
  have hquotient := (hDx.sub hDa).div (hxh.sub ha) hxma
  unfold rate
  exact analyticAt_const.mul
    ((((hp.mul hQx).add (hPx.mul hq)).add hVC).sub
      (hA.mul hquotient))

/-- The source external roots stay separated from an independently varying
nearby recovery coordinate. -/
private theorem source_external_recovery_ne_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      ∀ h : Fin 2, source.germ.externalRoot qa.1 h ≠ qa.2 := by
  rw [Filter.eventually_all]
  intro h
  have hroot : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ source.germ.externalRoot qa.1 h)
      (source.parameter, source.germ.recovery source.parameter) := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.externalRoot q h) ∘ Prod.fst)
        (source.parameter, source.germ.recovery source.parameter)
    exact (source.externalRoot_analyticAt h).comp
      (f := Prod.fst) analyticAt_fst
  have hdiff := (hroot.sub analyticAt_snd).continuousAt
  have hbase : source.germ.externalRoot source.parameter h -
      source.germ.recovery source.parameter ≠ 0 :=
    sub_ne_zero.mpr (source.recovery_external_ne h)
  filter_upwards [hdiff.eventually_ne hbase] with qa hqa
  exact sub_ne_zero.mp hqa

/-- The analytically extended rate has the actual source tangent rate on its
entire zero-elevation germ.  This is the derivative-preserving strengthening
of the pointwise base identity. -/
theorem rate_zeroSlice_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      ∀ h g : Fin 2,
        carrier.rate ((qa.1, qa.2), 0) h g =
          scalarHopfDApply
            (by have hr := source.restart_ge_four; omega : 2 ≤ r)
            source.germ.coreRoot source.germ.externalRoot source.C0 qa.1 h
            (source.germ.tangent qa.1 qa.2 g) := by
  have hfst : Tendsto (fun qa : ℝ × ℝ ↦ qa.1)
      (nhds (source.parameter, source.germ.recovery source.parameter))
      (nhds source.parameter) := continuousAt_fst
  have hrootsPair := hfst.eventually
    (spectralParametricExternalRoot_zeroSlice_eventuallyEq source)
  have hdeltaPair := hfst.eventually
    (spectralParametricNormalizedDeltaValue_zero_eventually source)
  filter_upwards [carrier.zeroSlice_witness,
    hrootsPair, hdeltaPair,
    source_external_recovery_ne_eventually source] with qa hwitness hroots
      hdelta hseparated
  intro h g
  rcases hwitness g with ⟨w, hw⟩
  have hp := (hw (source.germ.externalRoot qa.1 h)).1
  have hq := (hw (source.germ.externalRoot qa.1 h)).2
  have hrootH : spectralParametricExternalRoot source (qa.1, 0) h =
      source.germ.externalRoot qa.1 h := congrFun hroots h
  have hrootG : spectralParametricExternalRoot source (qa.1, 0) g =
      source.germ.externalRoot qa.1 g := congrFun hroots g
  have hA :=
    spectralParametricNormalizedNormalCoeff_zero_of_externalRoot_eq
      source qa.1 qa.2 g hrootG
  have hVC := spectralParametricNormalizedVC_zero_of_externalRoot_eq
    source qa.1 qa.2 g hrootG
  have hformula := scalarHopfDApply_eq_rateFormula_of_witness
    (by have hr := source.restart_ge_four; omega : 2 ≤ r)
    source.germ.coreRoot source.germ.externalRoot
    (source.P qa.1) (source.Q qa.1) source.C0 qa.1 qa.2 h g
    (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
      qa.1 qa.2 g)
    (source.germ.tangent qa.1 qa.2 g) w (hseparated h)
  rw [w.tangent_C] at hformula
  unfold rate
  dsimp only
  rw [hrootH, hp, hq, hA, hVC,
    spectralParametricNormalizedPValue_zero,
    spectralParametricNormalizedQValue_zero,
    hdelta qa.2 (source.germ.externalRoot qa.1 h),
    hdelta qa.2 qa.2]
  exact hformula.symm

end SpectralNormalizedTangentJetCarrier

end

end ProofProject
