module

public import RestartedCG.PrescribedHopfRayJetStatement
public import RestartedCG.QuarticExampleLiteralNewtonStatement

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

/-- The actual ray and its derivative have the continuity and
integrability required for the periodic realization. Only the
profile evaluated on fixed vectors needs to be continuous. -/
def HopfRayContinuity : Prop :=
  ∀ (U Z : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (p e : U →L[ℝ] ℝ) (W₁ : PrescribedPeriodCircle → U →L[ℝ] Z) (W₀ : PrescribedPeriodCircle → Z)
    (z z₁ : ℝ → Z) (q₀ : ℝ) (x : U)
    (J : (ℝ × Z) → Z →L[ℝ] Z) (J₁ : (ℝ × Z) → (ℝ × Z) →L[ℝ] Z →L[ℝ] Z),
    let W := fun θ ↦ W₀ θ+W₁ θ x
    let φ := fun θ s ↦ hopfRayArgument p e (W₁ θ) (W₀ θ) z q₀ s x
    let f := fun θ s ↦ J (φ θ s) (W θ)
    let L := fun θ s ↦ hopfRayIntegrandDifferential p e (W₁ θ) (W₀ θ) z z₁ q₀ s J J₁ x
    let B := univ ×ˢ Icc (0 : ℝ) 1
    Continuous W₀ → (∀ v, Continuous (fun θ ↦ W₁ θ v)) →
    (∀ θ s, s ∈ Icc (0 : ℝ) 1 → ContinuousAt J (φ θ s) ∧ ContinuousAt J₁ (φ θ s)) →
    ContinuousOn (Function.uncurry f) B ∧
    (∀ v, ContinuousOn (Function.uncurry (fun θ s ↦ L θ s v)) B) ∧
    (∀ θ, IntervalIntegrable (L θ) volume 0 1)

end ForsytheCG
