module

public import ProofProject.ElevatableTransverseHopfConfiguration
public import ProofProject.RestartFourActualLeadingHopfFamily
public import ProofProject.RestartFourCenteredStateFamily

@[expose] public section


/-!
# Scalar Hopf germs for degree elevation

The first elevation carrier retained a positive fixed phase and an
analytic Hopf family, but did not identify that Hopf family with the scalar
field constructed from the polynomial/root germs. In particular, an
unrelated Hopf family could be paired with the scalar data. This module
records the missing compatibility literally:

* analytic germs of the core, removed, and external roots;
* the equality- and opposite-sheet identities near the selected parameter;
* the exact polynomial tangent-construction identity; and
* equality of the retained Hopf field with the scalar leading
 field built from those data.

These definitions record the data used in the degree-elevation construction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

/-! ## Generic scalar algebra -/

/-- The core factor of a scalar configuration. -/
def scalarHopfDelta {r : ℕ}
    (coreRoot : ℝ → Fin (r + 2) → ℝ) (q : ℝ) : ℝ[X] :=
  ∏ i : Fin (r + 2), (X - C (coreRoot q i))

/-- The complementary equality-sheet factor. -/
def scalarHopfH {r : ℕ}
    (removedRoot : ℝ → Fin (r - 2) → ℝ) (q : ℝ) : ℝ[X] :=
  ∏ i : Fin (r - 2), (X - C (removedRoot q i))

/-- Normal coefficient, expressed only in retained scalar data. -/
def scalarHopfNormalCoeff
    (P Q : ℝ → ℝ[X]) (externalRoot : ℝ → Fin 2 → ℝ)
    (q a : ℝ) (g : Fin 2) : ℝ :=
  let x := externalRoot q g
  4 * (P q).eval x / (x - a) *
    ((P q).eval x / (P q).eval a - (Q q).eval x / (Q q).eval a)

/-- External linear coefficient. -/
def scalarHopfEll {r : ℕ}
    (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (externalRoot : ℝ → Fin 2 → ℝ) (C0 q a : ℝ)
    (g : Fin 2) : ℝ :=
  let x := externalRoot q g
  (-2 / C0) *
    ((scalarHopfDelta coreRoot q).eval x -
      (scalarHopfDelta coreRoot q).eval a) / (x - a)

/-- The `delta H` coefficient index inside `B = (delta C, delta H)`. -/
def scalarHopfHIndex {r : ℕ} (hr : 2 ≤ r)
    (j : Fin (r - 2)) : Fin (r - 1) :=
  Fin.cast (by omega) j.succ

/-- The `delta C` coordinate inside `B = (delta C, delta H)`. -/
def scalarHopfCIndex {r : ℕ} (hr : 2 ≤ r) : Fin (r - 1) :=
  ⟨0, by omega⟩

/-- The polynomial represented by the `delta H` part of `B`. -/
def scalarHopfHVariation {r : ℕ} (hr : 2 ≤ r)
    (B : Fin (r - 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (r - 2), C (B (scalarHopfHIndex hr j)) * X ^ (j : ℕ)

/-- The external linear coefficient applied to a normal-coordinate vector. -/
def scalarHopfDApply {r : ℕ} (hr : 2 ≤ r)
    (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (externalRoot : ℝ → Fin 2 → ℝ) (C0 q : ℝ)
    (h : Fin 2) (B : Fin (r - 1) → ℝ) : ℝ :=
  let x := externalRoot q h
  (-2 / C0) *
    ((scalarHopfDelta coreRoot q).eval x *
        (scalarHopfHVariation hr B).eval x + 2 * B (scalarHopfCIndex hr))

/-- The exact polynomial construction of one external
tangent column. This is the arbitrary-degree version of
`IsRestartFourTangentConstruction`. -/
def IsScalarHopfTangentConstruction {r : ℕ} (hr : 2 ≤ r)
    (P Q : ℝ[X]) (C0 : ℝ) (Delta : ℝ[X])
    (a x : ℝ) (normal : ℝ) (tangent : Fin (r - 1) → ℝ) : Prop :=
  ∃ AP BP AQ BQ UP UQ KP KQ L : ℝ[X],
    Delta = AP * P + BP ∧ BP.natDegree < r ∧
    Delta = AQ * Q + BQ ∧ BQ.natDegree < r ∧
    C C0 * (X - C a) * UP = C (BP.eval a / P.eval a) * P - BP ∧
    C C0 * (X - C a) * UQ = C (BQ.eval a / Q.eval a) * Q - BQ ∧
    (X - C x) * KP = C (UP.eval x) * P - C (P.eval x) * UP ∧
    (X - C x) * KQ = C (UQ.eval x) * Q - C (Q.eval x) * UQ ∧
    (X - C a) * L = Delta - C (Delta.eval a) ∧
    tangent (scalarHopfCIndex hr) = 4 * (P.eval x ^ 2 + C0) ∧
    let pG := C (-4 * P.eval x) * KP
    let qG := C (4 * P.eval x) * KQ
    let VH := scalarHopfHVariation hr tangent
    pG * Q + P * qG - C (tangent (scalarHopfCIndex hr)) -
      C normal * L = Delta * VH

/-! ## Generic leading field -/

/-- Flatten `(a,u,B,phi)` into the state order. -/
def scalarHopfStateJoin {r : ℕ} (hr : 2 ≤ r)
    (a u : ℝ) (B : Fin (r - 1) → ℝ) (phi : Fin 2 → ℝ) :
    Fin (r + 3) → ℝ :=
  (Fin.append (![a, u]) (Fin.append B phi)) ∘ Fin.cast (by omega)

/-- Recovery-root coordinate. -/
def scalarHopfStateA {r : ℕ} (z : Fin (r + 3) → ℝ) : ℝ := z 0

/-- Intrinsic-normal coordinate. -/
def scalarHopfStateU {r : ℕ} (z : Fin (r + 3) → ℝ) : ℝ := z 1

/-- Factor-normal coordinates. -/
def scalarHopfStateB {r : ℕ} (z : Fin (r + 3) → ℝ) :
    Fin (r - 1) → ℝ :=
  fun j ↦ z ⟨j + 2, by omega⟩

/-- Logarithmic external-amplitude coordinates. -/
def scalarHopfStatePhi {r : ℕ} (z : Fin (r + 3) → ℝ) :
    Fin 2 → ℝ :=
  fun g ↦ z ⟨r + 1 + g, by omega⟩

/-- The coefficient germs occurring in the exact scalar leading field. -/
structure ScalarHopfLeadingGerm (r : ℕ) where
  coreRoot : ℝ → Fin (r + 2) → ℝ
  externalRoot : ℝ → Fin 2 → ℝ
  recovery : ℝ → ℝ
  amplitude : ℝ → Fin 2 → ℝ
  tangent : ℝ → ℝ → Fin 2 → Fin (r - 1) → ℝ
  beta : ℝ × ℝ → ℝ
  qTwo : ℝ × ℝ → Fin (r - 1) → ℝ

/-- Critical factor-normal coordinate determined by the two external
amplitudes. -/
def ScalarHopfLeadingGerm.criticalB {r : ℕ}
    (germ : ScalarHopfLeadingGerm r) (q : ℝ) (j : Fin (r - 1)) : ℝ :=
  -∑ g : Fin 2,
    germ.amplitude q g * germ.tangent q (germ.recovery q) g j

/-- Critical equilibrium in the flattened scalar coordinates. -/
def ScalarHopfLeadingGerm.equilibrium {r : ℕ} (hr : 2 ≤ r)
    (germ : ScalarHopfLeadingGerm r) (q : ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin hr (germ.recovery q) 0 (germ.criticalB q) 0

/-- The exact arbitrary-degree version of the two-restart expansion. -/
def scalarHopfLeadingField {r : ℕ} (hr : 2 ≤ r)
    (P Q : ℝ → ℝ[X]) (C0 : ℝ) (germ : ScalarHopfLeadingGerm r)
    (qz : ℝ × (Fin (r + 3) → ℝ)) : Fin (r + 3) → ℝ :=
  let q := qz.1
  let z := qz.2
  let a := scalarHopfStateA z
  let u := scalarHopfStateU z
  let B := scalarHopfStateB z
  let phi := scalarHopfStatePhi z
  let Delta := scalarHopfDelta germ.coreRoot q
  let kappa := 2 * Delta.eval a / C0
  scalarHopfStateJoin hr
    (kappa * u)
    (u + germ.beta (q, a) * u ^ 2 +
      ∑ g : Fin 2, germ.amplitude q g * Real.exp (phi g) *
        scalarHopfNormalCoeff P Q germ.externalRoot q a g)
    (fun j ↦ B j + germ.qTwo (q, a) j * u ^ 2 +
      ∑ g : Fin 2, germ.amplitude q g * Real.exp (phi g) *
        germ.tangent q a g j)
    (fun h ↦ 2 + scalarHopfEll germ.coreRoot germ.externalRoot C0 q a h * u +
      scalarHopfDApply hr germ.coreRoot germ.externalRoot C0 q h B)

/-! ## The analytic Hopf characteristic germ -/

/-- The discriminant of the nonreal quadratic factor in the
`theta = lambda * (lambda - 1)` variable. -/
def scalarHopfThetaDiscriminant (thetaTrace thetaConstant : ℝ) : ℝ :=
  thetaTrace ^ 2 - 4 * thetaConstant

/-- The source's explicit Hopf functional attached to the quadratic
`theta` factor. -/
def scalarHopfFunctionalFromTheta (thetaTrace thetaConstant : ℝ) : ℝ :=
  thetaTrace / 2 -
    scalarHopfThetaDiscriminant thetaTrace thetaConstant / 4

/-- The characteristic polynomial forced by linearization at restart
length `r`. The factor `(X - 1)^(r-3)` consists of the neutral real modes;
the other real theta root is `2`, and the remaining quadratic is the Hopf
factor. -/
def scalarHopfExpectedCharpoly (r : ℕ)
    (thetaTrace thetaConstant : ℝ) : ℝ[X] :=
  (X - C 1) ^ (r - 3) * (X + C 1) * (X - C 2) *
    ((X * (X - C 1)) ^ 2 -
      C thetaTrace * (X * (X - C 1)) + C thetaConstant)

/-- A Hopf-functional germ for an analytic scalar family.

Unlike `VisibleTransverseHopfLinearData.crossingSpeed`, all transverse data
here are linked to the actual state derivative. The matrix germ is the
state derivative of the centered field, its characteristic polynomial has
the exact scalar factorization, and the derivative asserted nonzero is the
derivative of that very factor's Hopf functional. -/
structure SpectralHopfCharacteristicGerm (r : ℕ)
    (seed : AnalyticVisibleHopfFamilySeed (r + 3)) where
  linearization : ℝ → Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ
  thetaTrace : ℝ → ℝ
  thetaConstant : ℝ → ℝ
  linearization_zero : linearization 0 = seed.linearData.linearization
  stateDerivative_eventuallyEq :
    parameterizedStateFDeriv (centeredAnalyticHopfField seed) =ᶠ[nhds 0]
      fun mu ↦ ((linearization mu).toLin').toContinuousLinearMap
  thetaTrace_analyticAt : AnalyticAt ℝ thetaTrace 0
  thetaConstant_analyticAt : AnalyticAt ℝ thetaConstant 0
  characteristic_eventuallyEq : ∀ᶠ mu in nhds 0,
    (linearization mu).charpoly =
      scalarHopfExpectedCharpoly r (thetaTrace mu) (thetaConstant mu)
  discriminant_neg :
    scalarHopfThetaDiscriminant (thetaTrace 0) (thetaConstant 0) < 0
  functional_zero :
    scalarHopfFunctionalFromTheta (thetaTrace 0) (thetaConstant 0) = 0
  functional_deriv_ne_zero :
    deriv (fun mu ↦
      scalarHopfFunctionalFromTheta (thetaTrace mu) (thetaConstant mu)) 0 ≠ 0

/-- The retained Hopf functional is analytic, rather than merely carrying a
formally nonzero unconstrained scalar. -/
theorem SpectralHopfCharacteristicGerm.functional_analyticAt
    {r : ℕ} {seed : AnalyticVisibleHopfFamilySeed (r + 3)}
    (germ : SpectralHopfCharacteristicGerm r seed) :
    AnalyticAt ℝ (fun mu ↦
      scalarHopfFunctionalFromTheta
        (germ.thetaTrace mu) (germ.thetaConstant mu)) 0 := by
  unfold scalarHopfFunctionalFromTheta scalarHopfThetaDiscriminant
  exact (germ.thetaTrace_analyticAt.div analyticAt_const (by norm_num)).sub
    (((germ.thetaTrace_analyticAt.pow 2).sub
      (analyticAt_const.mul germ.thetaConstant_analyticAt)).div
        analyticAt_const (by norm_num))

private theorem spectralAnalyticAt_deriv_snd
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

/-! ## The strengthened configuration -/

/-- Weight in the phase whose monic residual polynomial is `P`. -/
def scalarHopfPhaseWeightP {r : ℕ}
    (Q : ℝ → ℝ[X]) (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (q a : ℝ) (i : Fin (r + 2)) : ℝ :=
  let xi := coreRoot q i
  (xi - a) * (Q q).eval xi /
    (scalarHopfDelta coreRoot q).derivative.eval xi

/-- Weight in the phase whose monic residual polynomial is `Q`. -/
def scalarHopfPhaseWeightQ {r : ℕ}
    (P : ℝ → ℝ[X]) (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (q a : ℝ) (i : Fin (r + 2)) : ℝ :=
  let xi := coreRoot q i
  (xi - a) * (P q).eval xi /
    (scalarHopfDelta coreRoot q).derivative.eval xi

/-- A configuration whose retained Hopf family is the
leading field derived from its scalar germs. -/
structure SpectralElevatableHopfConfiguration (r : ℕ) where
  restart_ge_four : 4 ≤ r
  parameter : ℝ
  parameterDomain : Set ℝ
  recoveryDomain : Set ℝ
  parameter_mem : parameter ∈ parameterDomain
  parameterDomain_mem_nhds : parameterDomain ∈ nhds parameter
  P : ℝ → ℝ[X]
  Q : ℝ → ℝ[X]
  C0 : ℝ
  C0_pos : 0 < C0
  removedRoot : ℝ → Fin (r - 2) → ℝ
  germ : ScalarHopfLeadingGerm r
  recovery_mem : germ.recovery parameter ∈ recoveryDomain
  /-- The recovery coordinate is an two-sided local chart coordinate.
 Point membership alone is insufficient for the joint `(q,a)` analytic
 identities used by the normalized tangent construction. -/
  recoveryDomain_mem_nhds :
    recoveryDomain ∈ nhds (germ.recovery parameter)
  recovery_external_ne : ∀ g,
    germ.externalRoot parameter g ≠ germ.recovery parameter
  P_recovery_ne : (P parameter).eval (germ.recovery parameter) ≠ 0
  Q_recovery_ne : (Q parameter).eval (germ.recovery parameter) ≠ 0
  amplitude_pos : ∀ g, 0 < germ.amplitude parameter g
  P_monic_on : ∀ q ∈ parameterDomain, IsMonicOfDegree (P q) r
  Q_monic_on : ∀ q ∈ parameterDomain, IsMonicOfDegree (Q q) r
  factorization_on : ∀ q ∈ parameterDomain,
    P q * Q q - C C0 =
      scalarHopfDelta germ.coreRoot q * scalarHopfH removedRoot q
  external_sheet_on : ∀ q ∈ parameterDomain, ∀ g : Fin 2,
      (P q).eval (germ.externalRoot q g) *
        (Q q).eval (germ.externalRoot q g) = -C0
  coreRoot_injective_on : ∀ q ∈ parameterDomain,
    Function.Injective (germ.coreRoot q)
  removedRoot_injective_on : ∀ q ∈ parameterDomain,
    Function.Injective (removedRoot q)
  core_removed_ne_on : ∀ q ∈ parameterDomain, ∀ i j,
    germ.coreRoot q i ≠ removedRoot q j
  externalRoot_injective_on : ∀ q ∈ parameterDomain,
    Function.Injective (germ.externalRoot q)
  core_external_ne_on : ∀ q ∈ parameterDomain, ∀ i g,
    germ.coreRoot q i ≠ germ.externalRoot q g
  externalRoot_simple_on : ∀ q ∈ parameterDomain, ∀ g,
    deriv (fun t ↦ (P q).eval t * (Q q).eval t)
      (germ.externalRoot q g) ≠ 0
  phaseP_pos : ∀ i, 0 < scalarHopfPhaseWeightP Q germ.coreRoot
    parameter (germ.recovery parameter) i
  phaseQ_pos : ∀ i, 0 < scalarHopfPhaseWeightQ P germ.coreRoot
    parameter (germ.recovery parameter) i
  evalP_analyticAt : ∀ t,
    AnalyticAt ℝ (parameterizedPolynomialEval P) (parameter, t)
  evalQ_analyticAt : ∀ t,
    AnalyticAt ℝ (parameterizedPolynomialEval Q) (parameter, t)
  recovery_analyticAt : AnalyticAt ℝ germ.recovery parameter
  coreRoot_analyticAt : ∀ i,
    AnalyticAt ℝ (fun q ↦ germ.coreRoot q i) parameter
  removedRoot_analyticAt : ∀ i,
    AnalyticAt ℝ (fun q ↦ removedRoot q i) parameter
  externalRoot_analyticAt : ∀ g,
    AnalyticAt ℝ (fun q ↦ germ.externalRoot q g) parameter
  amplitude_analyticAt : ∀ g,
    AnalyticAt ℝ (fun q ↦ germ.amplitude q g) parameter
  tangent_analyticAt : ∀ g j,
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j)
      (parameter, germ.recovery parameter)
  beta_analyticAt :
    AnalyticAt ℝ germ.beta (parameter, germ.recovery parameter)
  qTwo_analyticAt : ∀ j,
    AnalyticAt ℝ (fun qa ↦ germ.qTwo qa j)
      (parameter, germ.recovery parameter)
  tangentConstruction_on : ∀ q ∈ parameterDomain,
    ∀ a ∈ recoveryDomain, ∀ g : Fin 2,
        IsScalarHopfTangentConstruction (by omega : 2 ≤ r)
          (P q) (Q q) C0
          (scalarHopfDelta germ.coreRoot q) a
          (germ.externalRoot q g)
          (scalarHopfNormalCoeff P Q germ.externalRoot q a g)
          (germ.tangent q a g)
  hopfFamily : AnalyticVisibleHopfFamilySeed (r + 3)
  hopf_parameter : hopfFamily.parameter = parameter
  hopf_visible_recovery : hopfFamily.linearData.visibleIndex = 0
  hopf_field_eq : hopfFamily.field =
    scalarHopfLeadingField (by omega : 2 ≤ r) P Q C0 germ
  hopf_equilibrium_eq : hopfFamily.equilibrium =
    germ.equilibrium (by omega : 2 ≤ r)
  hopfCharacteristic : SpectralHopfCharacteristicGerm r hopfFamily

/-- The selected core nodes followed by the two external nodes. -/
def SpectralElevatableHopfConfiguration.uncastSpectrum {r : ℕ}
    (data : SpectralElevatableHopfConfiguration r) :
    Fin ((r + 2) + 2) → ℝ :=
  Fin.append (data.germ.coreRoot data.parameter)
    (data.germ.externalRoot data.parameter)

/-- The same spectrum at the specified cardinality `r+4`. -/
def SpectralElevatableHopfConfiguration.spectrum {r : ℕ}
    (data : SpectralElevatableHopfConfiguration r) :
    Fin (r + 4) → ℝ :=
  data.uncastSpectrum ∘ Fin.cast (by omega)

theorem SpectralElevatableHopfConfiguration.spectrum_injective {r : ℕ}
    (data : SpectralElevatableHopfConfiguration r) :
    Function.Injective data.spectrum := by
  apply (Fin.append_injective_iff.mpr
    ⟨data.coreRoot_injective_on data.parameter data.parameter_mem,
      data.externalRoot_injective_on data.parameter data.parameter_mem,
      data.core_external_ne_on data.parameter data.parameter_mem⟩).comp
  exact Fin.cast_injective _

/-! ## The certified restart-four germ -/

@[simp] theorem restartFour_scalarHopfThetaDiscriminant
    (d : RestartFourAlgebraicData) (q : ℝ) :
    scalarHopfThetaDiscriminant (restartFourThetaTrace d q)
        (restartFourThetaConstant d q) =
      restartFourThetaDiscriminant d q := by
  rfl

@[simp] theorem restartFour_scalarHopfFunctionalFromTheta
    (d : RestartFourAlgebraicData) (q : ℝ) :
    scalarHopfFunctionalFromTheta (restartFourThetaTrace d q)
        (restartFourThetaConstant d q) =
      restartFourHopfFunctional d q := by
  rfl

theorem scalarHopfExpectedCharpoly_four
    (d : RestartFourAlgebraicData) (q : ℝ) :
    scalarHopfExpectedCharpoly 4 (restartFourThetaTrace d q)
        (restartFourThetaConstant d q) =
      restartFourExpectedCharpoly d q := by
  simp only [scalarHopfExpectedCharpoly, restartFourExpectedCharpoly,
    Nat.reduceSubDiff, pow_one]
  ring

/-- The two scalar coefficients in the specified restart-four characteristic
factor are analytic along the actual certified critical curve. -/
theorem restartFourThetaCoefficients_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourThetaTrace d) d.qStar ∧
      AnalyticAt ℝ (restartFourThetaConstant d) d.qStar := by
  have hd' := hd
  rcases hd with
    ⟨_hminusAnalytic, _hplusAnalytic, halphaAnalytic,
      _hamplitudeAnalytic, _htangentAnalytic, _hall, hqStar,
      _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
      _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  let q := d.qStar
  let a := d.alpha q
  have halpha : AnalyticAt ℝ d.alpha q := halphaAnalytic q hqStar
  have hgraph : AnalyticAt ℝ (fun t ↦ (t, d.alpha t)) q :=
    analyticAt_id.prod halpha
  have hreg := restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd'
  have hcomp {f : ℝ × ℝ → ℝ}
      (hf : AnalyticAt ℝ f (q, a)) :
      AnalyticAt ℝ (fun t ↦ f (t, d.alpha t)) q := by
    change AnalyticAt ℝ (f ∘ fun t ↦ (t, d.alpha t)) q
    exact hf.comp (f := fun t ↦ (t, d.alpha t)) hgraph
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ d.amplitude t g) q := by
    simpa only using hcomp (hreg.amplitude g)
  have hkappa : AnalyticAt ℝ
      (fun t ↦ restartFourKappa d t (d.alpha t)) q :=
    hcomp hreg.kappa
  have hnormalPair (g : Fin 2) := hreg.normal g
  have hnormal (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ restartFourNormalCoeff d t (d.alpha t) g) q :=
    hcomp (hnormalPair g)
  have htangentRatePair (h g : Fin 2) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourTangentRate d qa.1 qa.2 h g) (q, a) := by
    have hcalc : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ (-2 / restartFourC) *
          (((
              (restartFourDelta d qa.1).eval
                (restartFourExternalRoot d qa.1 h)) *
            (d.tangent qa.1 qa.2 g 2 *
                restartFourExternalRoot d qa.1 h +
              d.tangent qa.1 qa.2 g 1)) +
            2 * d.tangent qa.1 qa.2 g 0)) (q, a) :=
      analyticAt_const.mul
        (((hreg.deltaExternal h).mul
          (((hreg.tangent g 2).mul (hreg.externalRoot h)).add
            (hreg.tangent g 1))).add
          (analyticAt_const.mul (hreg.tangent g 0)))
    simpa only [restartFourTangentRate, restartFourDApply] using hcalc
  have htangentRate (h g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ restartFourTangentRate d t (d.alpha t) h g) q :=
    hcomp (htangentRatePair h g)
  have hell (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ restartFourEll d t (d.alpha t) g) q :=
    hcomp (hreg.ell g)
  have hdn (g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ deriv (fun x ↦ restartFourNormalCoeff d t x g)
        (d.alpha t)) q :=
    hcomp (spectralAnalyticAt_deriv_snd (hnormalPair g))
  have hta (h g : Fin 2) : AnalyticAt ℝ
      (fun t ↦ deriv (fun x ↦ restartFourTangentRate d t x h g)
        (d.alpha t)) q :=
    hcomp (spectralAnalyticAt_deriv_snd (htangentRatePair h g))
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
        (((hamp 1).mul (htangentRate 0 1)).add
          ((hamp 0).mul (htangentRate 1 0))))
  have hconstant : AnalyticAt ℝ (restartFourThetaConstant d) q := by
    unfold restartFourThetaConstant
    exact hkappa.mul
      (((analyticAt_const.sub
          (((hamp 1).mul (htangentRate 0 1)).add
            ((hamp 0).mul (htangentRate 1 0)))).mul hpLinear).sub
        (((hamp 0).mul (hnormal 0)).mul
          ((hgLinear 0).sub (hgLinear 1))))
  exact ⟨htrace, hconstant⟩

/-- The specified restart-four data instantiate the characteristic
germ of their actual leading vector field. -/
def restartFourSpectralHopfCharacteristicGerm
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    SpectralHopfCharacteristicGerm 4
      (restartFourAnalyticVisibleHopfFamilySeed d hd) := by
  have hd' := hd
  rcases hd with
    ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
      _hamplitudeAnalytic, _htangentAnalytic, hall, hqStar,
      _hleftMargin, _hrightMargin, hunique, _htrace, _hconstant,
      _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  obtain ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _htangent, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, hdiscriminant, _hcharpoly,
      hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
  have hanalytic := restartFourThetaCoefficients_analyticAt hd'
  refine
    { linearization := fun mu ↦
        restartFourScalarJacobian d (d.qStar + mu)
      thetaTrace := fun mu ↦ restartFourThetaTrace d (d.qStar + mu)
      thetaConstant := fun mu ↦ restartFourThetaConstant d (d.qStar + mu)
      linearization_zero := ?_
      stateDerivative_eventuallyEq :=
        centeredRestartFourStateFDeriv_eventuallyEq_scalarJacobian hd'
      thetaTrace_analyticAt := ?_
      thetaConstant_analyticAt := ?_
      characteristic_eventuallyEq := ?_
      discriminant_neg := ?_
      functional_zero := ?_
      functional_deriv_ne_zero := ?_ }
  · simp [restartFourAnalyticVisibleHopfFamilySeed,
      restartFourVisibleTransverseHopfLinearData]
  · have hshift : AnalyticAt ℝ (fun mu : ℝ ↦ d.qStar + mu) 0 := by
      fun_prop
    have hout : AnalyticAt ℝ (restartFourThetaTrace d) (d.qStar + 0) := by
      simpa only [add_zero] using hanalytic.1
    change AnalyticAt ℝ
      ((restartFourThetaTrace d) ∘ fun mu : ℝ ↦ d.qStar + mu) 0
    exact hout.comp
      (f := fun mu : ℝ ↦ d.qStar + mu) hshift
  · have hshift : AnalyticAt ℝ (fun mu : ℝ ↦ d.qStar + mu) 0 := by
      fun_prop
    have hout : AnalyticAt ℝ (restartFourThetaConstant d) (d.qStar + 0) := by
      simpa only [add_zero] using hanalytic.2
    change AnalyticAt ℝ
      ((restartFourThetaConstant d) ∘ fun mu : ℝ ↦ d.qStar + mu) 0
    exact hout.comp
      (f := fun mu : ℝ ↦ d.qStar + mu) hshift
  · have htend : Tendsto (fun mu : ℝ ↦ d.qStar + mu)
        (nhds 0) (nhds d.qStar) := by
      have hc : Tendsto (fun _ : ℝ ↦ d.qStar)
          (nhds 0) (nhds d.qStar) := tendsto_const_nhds
      have hi : Tendsto (fun mu : ℝ ↦ mu) (nhds 0) (nhds 0) :=
        tendsto_id
      simpa using hc.add hi
    have hmem := htend.eventually (restartFour_eventually_parameter_mem hd')
    filter_upwards [hmem] with mu hmu
    rw [(hall (d.qStar + mu) hmu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (scalarHopfExpectedCharpoly_four d (d.qStar + mu)).symm
  · have hneg : restartFourThetaDiscriminant d d.qStar < 0 := by
      linarith
    simpa only [add_zero, restartFour_scalarHopfThetaDiscriminant] using hneg
  ·
    have hzero : restartFourHopfFunctional d d.qStar = 0 :=
      (hunique d.qStar hqStar).2 rfl
    simpa using hzero
  · have hHAnalytic : AnalyticAt ℝ
        (restartFourHopfFunctional d) d.qStar := by
      unfold restartFourHopfFunctional restartFourThetaDiscriminant
      exact (hanalytic.1.div analyticAt_const (by norm_num)).sub
        (((hanalytic.1.pow 2).sub
          (analyticAt_const.mul hanalytic.2)).div analyticAt_const
            (by norm_num))
    have hcomp : HasDerivAt
        (fun mu ↦ restartFourHopfFunctional d (d.qStar + mu))
        (deriv (restartFourHopfFunctional d) d.qStar) 0 := by
      have hout : HasDerivAt (restartFourHopfFunctional d)
          (deriv (restartFourHopfFunctional d) d.qStar)
          (d.qStar + 0) := by
        simpa only [add_zero] using hHAnalytic.differentiableAt.hasDerivAt
      exact hout.comp_const_add d.qStar 0
    have heq : (fun mu ↦
        scalarHopfFunctionalFromTheta
          (restartFourThetaTrace d (d.qStar + mu))
          (restartFourThetaConstant d (d.qStar + mu))) =
        (fun mu ↦ restartFourHopfFunctional d (d.qStar + mu)) := by
      funext mu
      exact restartFour_scalarHopfFunctionalFromTheta d (d.qStar + mu)
    rw [heq, hcomp.deriv]
    linarith

/-- The coefficient germ already certified at restart four, with the
quadratic coefficients set to zero. -/
def restartFourScalarHopfLeadingGerm
    (d : RestartFourAlgebraicData) : ScalarHopfLeadingGerm 4 where
  coreRoot := restartFourCoreRoot d
  externalRoot := restartFourExternalRoot d
  recovery := d.alpha
  amplitude := d.amplitude
  tangent := d.tangent
  beta := 0
  qTwo := 0

@[simp] theorem restartFour_scalarHopfDelta
    (d : RestartFourAlgebraicData) (q : ℝ) :
    scalarHopfDelta (restartFourCoreRoot d) q =
      restartFourDelta d q := by
  rfl

@[simp] theorem restartFour_scalarHopfH
    (d : RestartFourAlgebraicData) (q : ℝ) :
    scalarHopfH (r := 4) (restartFourRemovedRoot d) q = restartFourH d q := by
  rfl

@[simp] theorem restartFour_scalarHopfNormalCoeff
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    scalarHopfNormalCoeff (fun _ ↦ restartFourP) restartFourQ
        (restartFourExternalRoot d) q a g =
      restartFourNormalCoeff d q a g := by
  rfl

@[simp] theorem restartFour_scalarHopfEll
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    scalarHopfEll (restartFourCoreRoot d) (restartFourExternalRoot d)
        restartFourC q a g = restartFourEll d q a g := by
  rfl

theorem scalarHopfHVariation_four (B : Fin 3 → ℝ) :
    scalarHopfHVariation (r := 4) (by omega) B =
      C (B 1) + C (B 2) * X := by
  simp [scalarHopfHVariation, scalarHopfHIndex, Fin.sum_univ_two]

@[simp] theorem restartFour_scalarHopfDApply
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2)
    (B : Fin 3 → ℝ) :
    scalarHopfDApply (r := 4) (by omega) (restartFourCoreRoot d)
        (restartFourExternalRoot d) restartFourC q h B =
      restartFourDApply d q h B := by
  unfold scalarHopfDApply restartFourDApply
  rw [restartFour_scalarHopfDelta, scalarHopfHVariation_four]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  change (-2 / restartFourC) *
      ((restartFourDelta d q).eval (restartFourExternalRoot d q h) *
          (B 1 + B 2 * restartFourExternalRoot d q h) + 2 * B 0) = _
  ring

theorem scalarHopfStateJoin_four
    (a u : ℝ) (B : Fin 3 → ℝ) (phi : Fin 2 → ℝ) :
    scalarHopfStateJoin (r := 4) (by omega) a u B phi =
      ![a, u, B 0, B 1, B 2, phi 0, phi 1] := by
  funext i
  fin_cases i <;> rfl

theorem scalarHopfStateB_four (z : Fin 7 → ℝ) :
    scalarHopfStateB (r := 4) z = ![z 2, z 3, z 4] := by
  funext i
  fin_cases i <;> rfl

theorem scalarHopfStatePhi_four (z : Fin 7 → ℝ) :
    scalarHopfStatePhi (r := 4) z = ![z 5, z 6] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem restartFour_scalarHopfCriticalB
    (d : RestartFourAlgebraicData) (q : ℝ) :
    (restartFourScalarHopfLeadingGerm d).criticalB q =
      restartFourCriticalB d q := by
  rfl

theorem restartFour_scalarHopfEquilibrium
    (d : RestartFourAlgebraicData) :
    (restartFourScalarHopfLeadingGerm d).equilibrium (by omega) =
      restartFourLeadingEquilibrium d := by
  funext q
  rw [ScalarHopfLeadingGerm.equilibrium, scalarHopfStateJoin_four]
  rfl

theorem restartFour_scalarHopfLeadingField
    (d : RestartFourAlgebraicData) :
    scalarHopfLeadingField (r := 4) (by omega)
        (fun _ ↦ restartFourP) restartFourQ restartFourC
        (restartFourScalarHopfLeadingGerm d) =
      restartFourLeadingFamily d := by
  funext qz
  rw [scalarHopfLeadingField, scalarHopfStateJoin_four]
  funext i
  fin_cases i <;>
    simp [restartFourScalarHopfLeadingGerm, restartFourLeadingFamily,
      restartFourLeadingField, restartFourKappa,
      scalarHopfStateA, scalarHopfStateU, scalarHopfStateB,
      scalarHopfStatePhi, scalarHopfStateB_four, scalarHopfStatePhi_four,
      Fin.sum_univ_two]

theorem restartFour_isScalarHopfTangentConstruction
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2)
    (h : IsRestartFourTangentConstruction d q a g) :
    IsScalarHopfTangentConstruction (r := 4) (by omega)
      restartFourP (restartFourQ q) restartFourC (restartFourDelta d q)
      a (restartFourExternalRoot d q g) (restartFourNormalCoeff d q a g)
      (d.tangent q a g) := by
  simpa [IsScalarHopfTangentConstruction,
    IsRestartFourTangentConstruction, scalarHopfCIndex,
    scalarHopfHVariation_four] using h

theorem restartFourCoreIndex_injective_sf :
    Function.Injective restartFourCoreIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourCoreIndex] at hij ⊢

theorem restartFourRemovedIndex_injective_sf :
    Function.Injective restartFourRemovedIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourRemovedIndex] at hij ⊢

theorem restartFourExternalIndex_injective_sf :
    Function.Injective restartFourExternalIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourExternalIndex] at hij ⊢

/-- The specified restart-four certificate supplies the complete
scalar Hopf germ. -/
def restartFourSpectralElevatableHopfConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    SpectralElevatableHopfConfiguration 4 := by
  have hd' := hd
  rcases hd with
    ⟨hminusAnalytic, hplusAnalytic, halphaAnalytic,
      hamplitudeAnalytic, htangentAnalytic, hall, hqStar,
      _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
      _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  obtain ⟨_hminus, _hplus, _hfactor, halphaMem, _hcritical,
      _hcriticalUnique, _htangent, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
  let germ := restartFourScalarHopfLeadingGerm d
  refine
    { restart_ge_four := by omega
      parameter := d.qStar
      parameterDomain := restartFourQInterval
      recoveryDomain := restartFourAlphaInterval
      parameter_mem := hqStar
      parameterDomain_mem_nhds := restartFour_eventually_parameter_mem hd'
      P := fun _ ↦ restartFourP
      Q := restartFourQ
      C0 := restartFourC
      C0_pos := by norm_num [restartFourC]
      removedRoot := restartFourRemovedRoot d
      germ := germ
      recovery_mem := halphaMem
      recoveryDomain_mem_nhds := ?_
      recovery_external_ne := ?_
      P_recovery_ne := ?_
      Q_recovery_ne := ?_
      amplitude_pos := ?_
      P_monic_on := by
        intro q hq
        exact restartFourP_isMonicOfDegree
      Q_monic_on := by
        intro q hq
        exact restartFourQ_isMonicOfDegree q
      factorization_on := ?_
      external_sheet_on := ?_
      coreRoot_injective_on := ?_
      removedRoot_injective_on := ?_
      core_removed_ne_on := ?_
      externalRoot_injective_on := ?_
      core_external_ne_on := ?_
      externalRoot_simple_on := ?_
      phaseP_pos := ?_
      phaseQ_pos := ?_
      evalP_analyticAt := ?_
      evalQ_analyticAt := ?_
      recovery_analyticAt := halphaAnalytic d.qStar hqStar
      coreRoot_analyticAt := ?_
      removedRoot_analyticAt := ?_
      externalRoot_analyticAt := ?_
      amplitude_analyticAt := ?_
      tangent_analyticAt := ?_
      beta_analyticAt := analyticAt_const
      qTwo_analyticAt := fun _ ↦ analyticAt_const
      tangentConstruction_on := ?_
      hopfFamily := restartFourAnalyticVisibleHopfFamilySeed d hd'
      hopf_parameter := rfl
      hopf_visible_recovery := rfl
      hopf_field_eq := ?_
      hopf_equilibrium_eq := ?_
      hopfCharacteristic :=
        restartFourSpectralHopfCharacteristicGerm d hd' }
  · apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds halphaInterior)
    intro a ha
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ⟨ha.1.le, ha.2.le⟩
  · intro g
    dsimp [germ, restartFourScalarHopfLeadingGerm]
    exact (_htangent (d.alpha d.qStar) halphaMem g).1
  · dsimp [germ, restartFourScalarHopfLeadingGerm]
    exact (_htangent (d.alpha d.qStar) halphaMem 0).2.1
  · dsimp [germ, restartFourScalarHopfLeadingGerm]
    exact (_htangent (d.alpha d.qStar) halphaMem 0).2.2.1
  · intro g
    dsimp [germ, restartFourScalarHopfLeadingGerm]
    fin_cases g
    · exact (by positivity : 0 < (1 / (2 : ℝ) ^ 15)).trans _hampZero
    · exact (by norm_num : 0 < (1 / 4 : ℝ)).trans _hampOne
  · intro q hq
    have hf := (hall q hq).2.2.1
    change restartFourP * restartFourQ q - C restartFourC =
      restartFourDelta d q * restartFourH d q
    simpa [restartFourFminus] using hf.trans (mul_comm _ _)
  · intro q hq g
    dsimp [germ, restartFourScalarHopfLeadingGerm]
    have hplus := (hall q hq).2.1
    have hfactor : restartFourP * restartFourQ q + C restartFourC =
        ∏ i : Fin 8, (X - C (d.plusRoots q i)) := by
      simpa [restartFourFplus] using hplus.2
    exact eval_mul_eq_neg_C_of_ordered_add_factorization
      hfactor (restartFourExternalIndex g)
  · intro q hq
    exact (hall q hq).1.1.injective.comp
      restartFourCoreIndex_injective_sf
  · intro q hq
    exact (hall q hq).1.1.injective.comp
      restartFourRemovedIndex_injective_sf
  · intro q hq i j
    change d.minusRoots q (restartFourCoreIndex i) ≠
      d.minusRoots q (restartFourRemovedIndex j)
    intro heq
    have hindex := (hall q hq).1.1.injective heq
    fin_cases i <;> fin_cases j <;>
      simp [restartFourCoreIndex, restartFourRemovedIndex] at hindex
  · intro q hq
    exact (hall q hq).2.1.1.injective.comp
      restartFourExternalIndex_injective_sf
  · intro q hq i g heq
    dsimp [germ, restartFourScalarHopfLeadingGerm] at heq
    have hminus := (hall q hq).1
    have hcoreEval := congrArg
      (fun p : ℝ[X] ↦ p.eval (restartFourCoreRoot d q i)) hminus.2
    have hcoreZero :
        (∏ j : Fin 8, (X - C (d.minusRoots q j))).eval
          (restartFourCoreRoot d q i) = 0 := by
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (restartFourCoreIndex i))
      simp [restartFourCoreRoot]
    have hcore : restartFourP.eval (restartFourCoreRoot d q i) *
        (restartFourQ q).eval (restartFourCoreRoot d q i) = restartFourC := by
      rw [hcoreZero] at hcoreEval
      apply sub_eq_zero.mp
      simpa [restartFourFminus, eval_sub, eval_mul, eval_C] using hcoreEval
    have hplus := (hall q hq).2.1
    have hplusFactor : restartFourP * restartFourQ q + C restartFourC =
        ∏ j : Fin 8, (X - C (d.plusRoots q j)) := by
      simpa [restartFourFplus] using hplus.2
    have hext := eval_mul_eq_neg_C_of_ordered_add_factorization
      hplusFactor (restartFourExternalIndex g)
    change restartFourP.eval (restartFourExternalRoot d q g) *
      (restartFourQ q).eval (restartFourExternalRoot d q g) =
        -restartFourC at hext
    rw [heq] at hcore
    have hC : 0 < restartFourC := by norm_num [restartFourC]
    linarith
  · intro q hq g
    dsimp [germ, restartFourScalarHopfLeadingGerm]
    let root : Fin 8 → ℝ := d.plusRoots q
    let nodal : ℝ[X] := Lagrange.nodal Finset.univ root
    have hplus := (hall q hq).2.1
    have hfactor : restartFourP * restartFourQ q + C restartFourC =
        nodal := by
      simpa [nodal, root, Lagrange.nodal, restartFourFplus] using hplus.2
    have hnodalWeight :
        Lagrange.nodalWeight Finset.univ root
          (restartFourExternalIndex g) ≠ 0 :=
      Lagrange.nodalWeight_ne_zero hplus.1.injective.injOn
        (Finset.mem_univ (restartFourExternalIndex g))
    have hnodalDerivative :
        nodal.derivative.eval
          (root (restartFourExternalIndex g)) ≠ 0 := by
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
        (s := Finset.univ) (v := root)
        (i := restartFourExternalIndex g)
        (Finset.mem_univ (restartFourExternalIndex g))] at hnodalWeight
      intro hzero
      exact hnodalWeight (by simpa [nodal] using hzero)
    have hpqDerivative :
        (restartFourP * restartFourQ q).derivative = nodal.derivative := by
      have hderivative := congrArg Polynomial.derivative hfactor
      simpa using hderivative
    have hfun :
        (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t) =
          fun t ↦ (restartFourP * restartFourQ q).eval t := by
      funext t
      simp
    rw [hfun, Polynomial.deriv, hpqDerivative]
    simpa [root, restartFourExternalRoot] using hnodalDerivative
  · intro i
    have hw := (hall d.qStar hqStar).2.2.2.2.2.2.2.1 i
    dsimp [germ, restartFourScalarHopfLeadingGerm]
    simpa [scalarHopfPhaseWeightP, restartFourWeightP]
      using (show 0 < restartFourWeightP d d.qStar (d.alpha d.qStar) i by
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans hw.1)
  · intro i
    have hw := (hall d.qStar hqStar).2.2.2.2.2.2.2.1 i
    dsimp [germ, restartFourScalarHopfLeadingGerm]
    simpa [scalarHopfPhaseWeightQ, restartFourWeightQ]
      using (show 0 < restartFourWeightQ d d.qStar (d.alpha d.qStar) i by
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans hw.2.1)
  · intro t
    have hfun : parameterizedPolynomialEval (fun _ : ℝ ↦ restartFourP) =
        restartFourParametricEvalP := by
      funext qt
      exact (restartFourParametricEvalP_eq qt.1 qt.2).symm
    rw [hfun]
    exact restartFourParametricEvalP_analyticAt d.qStar t
  · intro t
    have hfun : parameterizedPolynomialEval restartFourQ =
        restartFourParametricEvalQ := by
      funext qt
      exact (restartFourParametricEvalQ_eq qt.1 qt.2).symm
    rw [hfun]
    exact restartFourParametricEvalQ_analyticAt d.qStar t
  · intro i
    have hminusAt : AnalyticAt ℝ d.minusRoots d.qStar :=
      hminusAnalytic d.qStar hqStar
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourCoreIndex i)
    change AnalyticAt ℝ (proj ∘ d.minusRoots) d.qStar
    exact (proj.analyticAt (d.minusRoots d.qStar)).comp hminusAt
  · intro i
    have hminusAt : AnalyticAt ℝ d.minusRoots d.qStar :=
      hminusAnalytic d.qStar hqStar
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourRemovedIndex i)
    change AnalyticAt ℝ (proj ∘ d.minusRoots) d.qStar
    exact (proj.analyticAt (d.minusRoots d.qStar)).comp hminusAt
  · intro g
    have hplusAt : AnalyticAt ℝ d.plusRoots d.qStar :=
      hplusAnalytic d.qStar hqStar
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourExternalIndex g)
    change AnalyticAt ℝ (proj ∘ d.plusRoots) d.qStar
    exact (proj.analyticAt (d.plusRoots d.qStar)).comp hplusAt
  · intro g
    have hampAt : AnalyticAt ℝ d.amplitude d.qStar :=
      hamplitudeAnalytic d.qStar hqStar
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    change AnalyticAt ℝ (proj ∘ d.amplitude) d.qStar
    exact (proj.analyticAt (d.amplitude d.qStar)).comp hampAt
  · intro g j
    have htAt : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2)
        (d.qStar, d.alpha d.qStar) :=
      htangentAnalytic _ ⟨hqStar, halphaMem⟩
    let projg : (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) g
    let projj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (projj ∘ projg ∘ fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2)
        (d.qStar, d.alpha d.qStar)
    exact (projj.analyticAt _).comp ((projg.analyticAt _).comp htAt)
  · intro q hq a ha g
    have ht := (hall q hq).2.2.2.2.2.2.1 a ha g
    dsimp [germ, restartFourScalarHopfLeadingGerm]
    simpa using
      restartFour_isScalarHopfTangentConstruction d q a g ht.2.2.2
  · change restartFourLeadingFamily d = _
    exact (restartFour_scalarHopfLeadingField d).symm
  · change restartFourLeadingEquilibrium d = _
    exact (restartFour_scalarHopfEquilibrium d).symm

/-! ## Residual identities -/

/-- A one-step successor is required to elevate the scalar polynomial germs
and retain all compatibility fields. -/
structure SpectralElevatableHopfOneStep {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  target : SpectralElevatableHopfConfiguration (r + 1)
  distance : ℝ
  distance_pos : 0 < distance
  P_eventuallyEq : target.P =ᶠ[nhds target.parameter]
    fun q ↦ oneStepElevatedP distance (source.P q)
  Q_eventuallyEq : target.Q =ᶠ[nhds target.parameter]
    fun q ↦ oneStepElevatedQ distance (source.Q q)
  C0_eq : target.C0 = oneStepElevatedC distance source.C0

/-- A one-step successor retains the analytic
characteristic germ, including the characteristic identity and the
nonvanishing derivative of its actual Hopf functional. -/
def SpectralElevatableHopfOneStep.targetHopfCharacteristic
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (step : SpectralElevatableHopfOneStep source) :
    SpectralHopfCharacteristicGerm (r + 1) step.target.hopfFamily :=
  step.target.hopfCharacteristic

theorem SpectralElevatableHopfOneStep.target_hopfFunctional_deriv_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (step : SpectralElevatableHopfOneStep source) :
    deriv (fun mu ↦
      scalarHopfFunctionalFromTheta
        (step.target.hopfCharacteristic.thetaTrace mu)
        (step.target.hopfCharacteristic.thetaConstant mu)) 0 ≠ 0 :=
  step.target.hopfCharacteristic.functional_deriv_ne_zero

/-- This is now the missing theorem. -/
abbrev SpectralElevatableHopfOneStepPersistence : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (source : SpectralElevatableHopfConfiguration r) →
      Nonempty (SpectralElevatableHopfOneStep source)

/-- Exact realization, with the scalar spectrum identified. -/
structure SpectralElevatableHopfShadowRealization {r : ℕ}
    (configuration : SpectralElevatableHopfConfiguration r) where
  shadow : CenteredCanonicalPeriodicShadow r
  spectrum_eq : shadow.lam = configuration.spectrum

abbrev SpectralElevatableHopfShadowRealizationTheorem : Type :=
  ∀ r : ℕ, 4 ≤ r →
    (configuration : SpectralElevatableHopfConfiguration r) →
      SpectralElevatableHopfShadowRealization configuration

end

end ProofProject
