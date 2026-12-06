module

public import RestartedCG.QuarticExampleLiteralNewtonStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The continuous representative of the angular equation gives exactly
the physical orbit and period asserted after (S.6.14). -/
def PrescribedClassicalHopfOrbit : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (G : ℝ → Z → Z) (z : Z) (q Ω ε : ℝ)
      (W V : PrescribedPeriodCircle → Z),
    let γ := fun t : ℝ ↦ z + ε • W ((Ω * t : ℝ) : PrescribedPeriodCircle)
    0 < Ω → Continuous W → Continuous V →
    (∀ t, ContinuousAt (G q) (z + ε • W t)) →
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ W (s : PrescribedPeriodCircle))
      (V (t : PrescribedPeriodCircle)) t) →
    (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), Ω • (ε • V θ) = G q (z + ε • W θ)) →
    Function.Periodic γ (2 * Real.pi / Ω) ∧ ∀ t : ℝ, HasDerivAt γ (G q (γ t)) t

/-- In angular time the exact first Fourier coefficient in the visible
coordinate is the prescribed amplitude. Its nonzero value proves
nonconstancy of the same coordinate in physical time. -/
def PrescribedHopfVisibility : Prop :=
  ∀ (aStar : ℂ) (ε Ω : ℝ) (h : PrescribedPeriodCircle → ℂ),
    Continuous h → fourierCoeff h 1 = 0 → ε ≠ 0 → Ω ≠ 0 →
    let A := fun θ : PrescribedPeriodCircle ↦
      aStar + (ε : ℂ) * (fourier 1 θ + fourier (-1) θ + h θ)
    fourierCoeff A 1 = (ε : ℂ) ∧
      ¬ ∃ b : ℂ, ∀ t : ℝ, A ((Ω * t : ℝ) : PrescribedPeriodCircle) = b

end ForsytheCG
