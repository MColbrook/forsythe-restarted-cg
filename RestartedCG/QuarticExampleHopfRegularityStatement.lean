module

public import RestartedCG.QuarticExampleHopfOrbitStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The weak Fourier equation at a nonzero amplitude promotes to the
classical physical orbit. The derivative representative needs only its
Fourier coefficients and the almost-everywhere equation. -/
def PrescribedFourierHopfRegularity : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (n : ℕ) (coordinates : Z ≃L[ℝ] (Fin n → ℝ))
      (G : ℝ → Z → Z) (z : Z) (q Ω ε : ℝ) (W V : PrescribedPeriodCircle → Z),
    let γ := fun t : ℝ ↦ z + ε • W ((Ω * t : ℝ) : PrescribedPeriodCircle)
    0 < Ω → ε ≠ 0 → Continuous W →
    (∀ θ, ContinuousAt (G q) (z + ε • W θ)) →
    (∀ j : Fin n, ∀ k : ℤ,
      fourierCoeff (fun θ ↦ (coordinates (V θ) j : ℂ)) k =
        (k : ℂ) * Complex.I * fourierCoeff (fun θ ↦ (coordinates (W θ) j : ℂ)) k) →
    (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), Ω • (ε • V θ) = G q (z + ε • W θ)) →
    Function.Periodic γ (2 * Real.pi / Ω) ∧ ∀ t : ℝ, HasDerivAt γ (G q (γ t)) t

end ForsytheCG
