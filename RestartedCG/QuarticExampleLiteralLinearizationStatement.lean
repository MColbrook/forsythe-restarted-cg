module

public import RestartedCG.QuarticExampleLiteralNewtonStatement

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace ForsytheCG

instance prescribedStateL2AtLeastOne : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The pointwise action of a state operator on the periodic range. -/
noncomputable def prescribedL2Operator {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    (Z →L[ℝ] Z) →L[ℝ] PrescribedStateL2 Z →L[ℝ] PrescribedStateL2 Z :=
  ContinuousLinearMap.compLpL₂ 2 volume (ContinuousLinearMap.id ℝ (Z →L[ℝ] Z))

/-- The three columns of the linearization of (S.6.3) in physical
weight coordinates. Here E and E' map h to its profile and Fourier derivative. -/
noncomputable def prescribedHopfLinearization {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (E E' : X →L[ℝ] PrescribedStateL2 Z) (ψ ψ' : PrescribedStateL2 Z)
    (J J' : Z →L[ℝ] Z) (ω : ℝ) : (X × ℝ × ℝ) →L[ℝ] PrescribedStateL2 Z :=
  let h := ContinuousLinearMap.fst ℝ X (ℝ × ℝ)
  let p := ContinuousLinearMap.snd ℝ X (ℝ × ℝ)
  let μ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p
  let ν := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p
  (ω • E' - (prescribedL2Operator J).comp E).comp h -
    μ.smulRight (prescribedL2Operator J' ψ) + ν.smulRight ψ'

/-- Linearisation of (S.6.3) at zero amplitude and zero corrections. The curve J is the derivative
of the translated field at equilibrium. The two profile maps represent the Sobolev
perturbation and its derivative. -/
def PrescribedLiteralHopfLinearization : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
    ∀ (G : ℝ → Z → Z) (equilibrium : ℝ → Z) (qStar ω : ℝ)
      (profiles : PrescribedHopfProfiles X Z)
      (E E' : X →L[ℝ] PrescribedStateL2 Z) (ψ ψ' : PrescribedStateL2 Z)
      (J : ℝ → Z →L[ℝ] Z) (J' : Z →L[ℝ] Z),
    let H := prescribedHopfOperator G equilibrium qStar ω profiles
    let Y := PrescribedStateL2 Z
    (ψ : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.mode →
    (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
    (∀ x, (E x : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbation x) →
    (∀ x, (E' x : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative x) →
    (∀ μ, fderiv ℝ (prescribedTranslatedField G equilibrium qStar μ) 0 = J μ) →
    HasDerivAt J J' 0 →
    (∀ u : X × ℝ × ℝ, H u 0 =
      (ω + u.2.2) • (ψ' + E' u.1) - prescribedL2Operator (J u.2.1) (ψ + E u.1)) ∧
    H 0 0 = (ω • ψ' - prescribedL2Operator (J 0) ψ : Y) ∧
    HasFDerivAt (fun u ↦ H u 0) (prescribedHopfLinearization E E' ψ ψ' (J 0) J' ω) 0

end ForsytheCG
