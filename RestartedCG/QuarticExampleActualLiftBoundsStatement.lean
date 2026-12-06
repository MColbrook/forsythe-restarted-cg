module

public import RestartedCG.QuarticExampleLiftCoefficientBoundsStatement
public import RestartedCG.QuarticExampleCoreLiftBoxesStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

/-- The actual linear scalar lift in (S.5.5) has a uniform coefficient
bound on the certified boxes, obtained by interpolation on the fixed P
roots. The input bound B is in the scalar order (u,B_C,B_0,B_1). -/
def PrescribedActualIncomingLiftBound : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      ∀ (p qvar : ℝ[X]) (u h₀ h₁ c e B : ℝ),
    p.natDegree ≤ 3 → 0 ≤ B → |u| ≤ B → |h₀| ≤ B → |h₁| ≤ B → |c| ≤ B →
    let S := X - C a
    let Δ := restartFourDelta d q
    S * (restartFourQ q * p + restartFourP * qvar) =
      S * (Δ * (C h₀ + C h₁ * X) + C c) + Δ * C u + C e →
    ∀ j : Fin 4, |p.coeff (j : ℕ)| ≤ (2 : ℝ) ^ 44 * B

/-- The coefficient estimate `2^19 B` on the selected root branches gives an inverse norm strictly
below `2^20`. -/
def PrescribedActualIncomingLiftBoundTight : Prop :=
  ∀ (α : ℝ → ℝ) (c₀ : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c₀ v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      ∀ (p qvar : ℝ[X]) (u h₀ h₁ c e B : ℝ),
    p.natDegree ≤ 3 → 0 ≤ B → |u| ≤ B → |h₀| ≤ B → |h₁| ≤ B → |c| ≤ B →
    let S := X - C a
    let Δ := restartFourDelta d q
    S * (restartFourQ q * p + restartFourP * qvar) =
      S * (Δ * (C h₀ + C h₁ * X) + C c) + Δ * C u + C e →
    ∀ j : Fin 4, |p.coeff (j : ℕ)| ≤ (2 : ℝ) ^ 19 * B

/-- The exact nodal equations alone give the same strict lift bound. -/
def PrescribedNodalIncomingLiftBound : Prop :=
  ∀ (α : ℝ → ℝ) (c₀ : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c₀ v qStar omega
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      ∀ (p : ℝ[X]) (u h₀ h₁ c B : ℝ),
    p.natDegree ≤ 3 → 0 ≤ B → |u| ≤ B → |h₀| ≤ B → |h₁| ≤ B → |c| ≤ B →
    (∀ i : Fin 4, p.eval (restartFourPRoot i) = prescribedLiftNodalValue d q a u h₀ h₁ c i) →
    ∀ j : Fin 4, |p.coeff (j : ℕ)| ≤ (2 : ℝ) ^ 19 * B

end ForsytheCG
