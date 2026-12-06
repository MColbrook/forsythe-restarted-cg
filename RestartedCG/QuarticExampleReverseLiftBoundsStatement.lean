module

public import RestartedCG.QuarticExampleReverseLiftStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

/-- A quantitative reverse lift obtained from the fixed-root cubic.
The four scalar variations are bounded in terms of the incoming
polynomial values at the four actual P roots. -/
def PrescribedReverseLiftBounds : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      ∀ (p qvar : ℝ[X]) (u h₀ h₁ c e M : ℝ),
    0 ≤ M → (∀ i : Fin 4, |p.eval (restartFourPRoot i)| ≤ M) →
    let S := X - C a
    let Δ := restartFourDelta d q
    S * (restartFourQ q * p + restartFourP * qvar) =
      S * (Δ * (C h₀ + C h₁ * X) + C c) + Δ * C u + C e →
    |u| ≤ (2 : ℝ) ^ 70 * M ∧ |c| ≤ (2 : ℝ) ^ 70 * M ∧
      |h₀| ≤ (2 : ℝ) ^ 70 * M ∧ |h₁| ≤ (2 : ℝ) ^ 70 * M

end ForsytheCG
