module

public import RestartedCG.QuarticExampleLiftRootBoundsStatement
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

/-- The fixed-root value of the incoming linear lift. -/
noncomputable def prescribedLiftNodalValue (d : RestartFourAlgebraicData)
    (q a u h₀ h₁ c : ℝ) (i : Fin 4) : ℝ :=
  let Δ := restartFourDelta d q
  let r := restartFourPRoot i
  (Δ.eval r * (h₀ + h₁ * r) + c + ((Δ.eval r - Δ.eval a) / (r - a)) * u) /
    (restartFourQ q).eval r

/-- The a-derivative of the fixed-root value of the incoming variation, as
used in the off-diagonal block of (S.5.10b). -/
def PrescribedLiftNodalDerivative : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      ∀ (u h₀ h₁ c B : ℝ), 0 ≤ B → |u| ≤ B → ∀ i : Fin 4,
    let Δ := restartFourDelta d q
    let r := restartFourPRoot i
    let v := ((-(Δ.derivative.eval a) * (r - a) + (Δ.eval r - Δ.eval a)) / (r - a) ^ 2) *
      u / (restartFourQ q).eval r
    HasDerivAt (fun b ↦ prescribedLiftNodalValue d q b u h₀ h₁ c i) v a ∧
      |v| ≤ (2 : ℝ) ^ 30 * B

end ForsytheCG
