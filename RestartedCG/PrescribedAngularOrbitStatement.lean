module

public import RestartedCG.PrescribedPeriodicProfilesStatement
public import RestartedCG.QuarticExampleHopfRegularityStatement
public import RestartedCG.QuarticExampleCosineAmplitudeStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The Newton zero gives a periodic orbit with prescribed phase and amplitude in its first weight
coordinate. -/
def PrescribedAngularOrbit : Prop :=
  let Z := PeriodicRealVector 7
  let Y := PrescribedStateL2 Z
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    ∀ (C : PrescribedComplexVectorCoordinates 7) (F : PrescribedVectorFourier 7)
      (G : ℝ → Z → Z) (z : ℝ → Z) (q₀ Ω₀ : ℝ) (profiles : PrescribedHopfProfiles X Z)
      (u : X × ℝ × ℝ) (ε : ℝ) (Wlp Vlp : Y),
      let q := q₀+u.2.1
      let Ω := Ω₀+u.2.2
      let T := 2*Real.pi / Ω
      let W := fun θ ↦ profiles.mode θ+profiles.perturbation u.1 θ
      let V := fun θ ↦ profiles.modeDerivative θ+profiles.perturbationDerivative u.1 θ
      let Γ := fun θ ↦ z q+ε • W θ
      let γ := fun t : ℝ ↦ Γ ((Ω*t : ℝ) : PrescribedPeriodCircle)
      0 < Ω → ε ≠ 0 → Continuous W → 
      (∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 1 (prescribedTranslatedField G z q₀ u.2.1) ((s*ε) • W θ)) →
      G q (z q) = 0 →
      (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle),
        prescribedHopfPointwise G z q₀ Ω₀ profiles u ε θ = 0) →
      (Wlp : PrescribedPeriodCircle → Z) =ᵐ[volume] W →
      (Vlp : PrescribedPeriodCircle → Z) =ᵐ[volume] V →
      (∀ k, F.coefficient Vlp k = ((k : ℂ)*Complex.I) • F.coefficient Wlp k) →
      (F.coefficient Wlp 1).ofLp 0 = 1 →
      Continuous γ ∧ Function.Periodic γ T ∧ (∀ t, HasDerivAt γ (G q (γ t)) t) ∧
      fourierCoeff (fun θ ↦ ((Γ θ).ofLp 0 : ℂ)) 1 = (ε : ℂ) ∧
      (2*Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2*Real.pi), (γ (T*θ/(2*Real.pi))).ofLp 0*Real.cos θ) = ε

end ForsytheCG
