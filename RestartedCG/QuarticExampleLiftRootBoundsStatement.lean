module

public import ProofProject.RestartFourPhaseCoprimeArithmetic

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

/-- Uniform fixed-root estimates used to solve the scalar lift by interpolation. They use the
actual P, Q and critical-root interval. -/
def PrescribedLiftRootSeparation : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval, ∀ i : Fin 4,
    |restartFourPRoot i| ≤ 4 ∧
    (1 : ℝ) / 2 < |restartFourPRoot i - a| ∧
    1 < |(restartFourQ q).eval (restartFourPRoot i)|

/-- Bounds for the incoming polynomial variation at the four actual
P roots. The supplied polynomial identity is the differentiated phase
identity before eliminating the two affine-factor derivatives. -/
def PrescribedLiftRootBounds : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      ∀ (p qvar : ℝ[X]) (u h₀ h₁ c e B : ℝ),
    0 ≤ B → |u| ≤ B → |h₀| ≤ B → |h₁| ≤ B → |c| ≤ B →
    let S := X - C a
    let Δ := restartFourDelta d q
    S * (restartFourQ q * p + restartFourP * qvar) =
      S * (Δ * (C h₀ + C h₁ * X) + C c) + Δ * C u + C e →
    e = -Δ.eval a * u ∧
    ∀ i : Fin 4,
      let r := restartFourPRoot i
      p.eval r =
        (Δ.eval r * (h₀ + h₁ * r) + c + ((Δ.eval r - Δ.eval a) / (r - a)) * u) /
          (restartFourQ q).eval r ∧
      |p.eval r| ≤ (2 : ℝ) ^ 30 * B

end ForsytheCG
