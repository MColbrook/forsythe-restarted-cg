module

public import RestartedCG.QuarticExampleDerivativesStatement
public import RestartedCG.QuarticExamplePeriodicParsevalStatement

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace ForsytheCG

/-- The functions needed to evaluate (S.6.3). The mode and perturbation
derivatives are supplied as periodic functions in their Fourier space. -/
structure PrescribedHopfProfiles (X Z : Type) where
  mode : PrescribedPeriodCircle → Z
  modeDerivative : PrescribedPeriodCircle → Z
  perturbation : X → PrescribedPeriodCircle → Z
  perturbationDerivative : X → PrescribedPeriodCircle → Z

/-- The equilibrium-translated field of (S.6.3). -/
def prescribedTranslatedField {Z : Type} [Add Z]
    (G : ℝ → Z → Z) (equilibrium : ℝ → Z) (qStar μ : ℝ) (x : Z) : Z :=
  G (qStar + μ) (equilibrium (qStar + μ) + x)

/-- The residual in (S.6.3), including the integral form at zero amplitude. -/
noncomputable def prescribedHopfPointwise {X Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : ℝ → Z → Z) (equilibrium : ℝ → Z) (qStar omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z) (u : X × ℝ × ℝ) (ε : ℝ)
    (t : PrescribedPeriodCircle) : Z :=
  let W := profiles.mode t + profiles.perturbation u.1 t
  let Wprime := profiles.modeDerivative t + profiles.perturbationDerivative u.1 t
  (omega + u.2.2) • Wprime -
    ∫ s in (0 : ℝ)..1, fderiv ℝ (prescribedTranslatedField G equilibrium qStar u.2.1)
      ((s * ε) • W) W

noncomputable abbrev PrescribedStateL2 (Z : Type) [NormedAddCommGroup Z] :=
  Lp Z 2 (volume : Measure PrescribedPeriodCircle)

/-- Realize the residual in the unnormalized periodic `L²` space. The local integrability
condition selects this representative throughout the ball used in the Newton proof. -/
noncomputable def prescribedHopfOperator {X Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : ℝ → Z → Z) (equilibrium : ℝ → Z) (qStar omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z) (u : X × ℝ × ℝ) (ε : ℝ) : PrescribedStateL2 Z := by
  classical
  exact if h : MemLp (prescribedHopfPointwise G equilibrium qStar omega profiles u ε) 2 volume then
    h.toLp _
  else 0

/-- At the prescribed amplitude the periodic operator has a unique zero in the closed Newton ball,
and the corresponding residual vanishes almost everywhere. The derivative bounds give the two
mean-value estimates in (S.6.14). -/
def PrescribedLiteralHopfNewton : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (G : ℝ → Z → Z) (equilibrium : ℝ → Z) (qStar omega : ℝ)
      (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let Y := PrescribedStateL2 Z
    let R := prescribedHopfPointwise G equilibrium qStar omega profiles
    let H := prescribedHopfOperator G equilibrium qStar omega profiles
    ∀ (D₀ : E ≃L[ℝ] Y) (Du : E → ℝ → E →L[ℝ] Y)
      (Dε : ℝ → ℝ →L[ℝ] Y) (Duu : E → E →L[ℝ] (E →L[ℝ] Y))
      (Duε : ℝ → ℝ →L[ℝ] (E →L[ℝ] Y)),
    let S := Metric.closedBall (0 : E) prescribedHopfRadius
    let I := Set.Icc (0 : ℝ) prescribedAmplitude
    let C := supplementDyadic 70000000
    ‖D₀.symm.toContinuousLinearMap‖ ≤ C → H 0 0 = 0 →
    Du 0 0 = D₀.toContinuousLinearMap →
    (∀ u ∈ S, MemLp (R u prescribedAmplitude) 2 volume) →
    (∀ a ∈ I, HasFDerivWithinAt (H 0) (Dε a) I a ∧ ‖Dε a‖ ≤ C) →
    (∀ u ∈ S, HasFDerivWithinAt (fun x ↦ H x prescribedAmplitude)
      (Du u prescribedAmplitude) S u) →
    (∀ u ∈ S, HasFDerivWithinAt (fun x ↦ Du x prescribedAmplitude)
      (Duu u) S u ∧ ‖Duu u‖ ≤ C) →
    (∀ a ∈ I, HasFDerivWithinAt (Du 0) (Duε a) I a ∧ ‖Duε a‖ ≤ C) →
    ∃! u : E, ‖u‖ ≤ prescribedHopfRadius ∧ H u prescribedAmplitude = 0 ∧
      (∀ᵐ t ∂(volume : Measure PrescribedPeriodCircle), R u prescribedAmplitude t = 0)

/-- Integrating the derivative on the ray gives the unscaled shifted
field and hence the physical differential equation almost everywhere. -/
def PrescribedHopfRayEquation : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
    ∀ (G : ℝ → Z → Z) (equilibrium : ℝ → Z) (qStar omega : ℝ)
      (profiles : PrescribedHopfProfiles X Z) (u : X × ℝ × ℝ) (ε : ℝ),
    let f := prescribedTranslatedField G equilibrium qStar u.2.1
    let W := fun t ↦ profiles.mode t + profiles.perturbation u.1 t
    let Wprime := fun t ↦ profiles.modeDerivative t + profiles.perturbationDerivative u.1 t
    f 0 = 0 →
    (∀ t : PrescribedPeriodCircle, ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f ((s * ε) • W t)) →
    (∀ᵐ t ∂(volume : Measure PrescribedPeriodCircle),
      prescribedHopfPointwise G equilibrium qStar omega profiles u ε t = 0) →
    (∀ᵐ t ∂(volume : Measure PrescribedPeriodCircle),
      (omega + u.2.2) • (ε • Wprime t) =
        G (qStar + u.2.1) (equilibrium (qStar + u.2.1) + ε • W t))

end ForsytheCG
