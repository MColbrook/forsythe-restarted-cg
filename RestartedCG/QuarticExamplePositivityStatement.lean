module

public import ProofProject.Definitions
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

/-- The exact affine reconstruction in (S.4.2), in core-first order.
The sixth component incorporates the mass corrections. -/
noncomputable def prescribedRawWeights (d : RestartFourAlgebraicData) (q a : ℝ)
    (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ) : Fin 8 → ℝ :=
  ![restartFourWeightP d q a 0,
    restartFourWeightP d q a 1 + ζ 0,
    restartFourWeightP d q a 2 + ζ 1,
    restartFourWeightP d q a 3 + ζ 2,
    restartFourWeightP d q a 4 + ζ 3,
    restartFourWeightP d q a 5 - ζ 0 - ζ 1 - ζ 2 - ζ 3 - E 0 - E 1,
    E 0, E 1]

/-- Quantitative positivity throughout the recovery-root interval of
(S.4.3), using the certified weights at α and the affine formula. -/
def PrescribedCoreWeightMargin : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a : ℝ,
      |a - d.alpha q| ≤ supplementDyadic (-24) →
      ∀ i, supplementDyadic (-20) < restartFourWeightP d q a i

/-- Positive normalized reconstruction from the raw state domain (S.4.3)
when the two external masses are positive. -/
def PrescribedRawWeightPositivity : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (a : ℝ) (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ),
      |a - d.alpha q| ≤ supplementDyadic (-24) →
      (∀ i, |ζ i| ≤ supplementDyadic (-1000000)) →
      (∀ g, 0 < E g ∧ E g ≤ supplementDyadic (-1000000)) →
      (∀ i, 0 < prescribedRawWeights d q a ζ E i) ∧
      ∑ i, prescribedRawWeights d q a ζ E i = 1

/-- Positive normalized reconstruction from the scaled regular box
(S.4.6), with the coordinatewise consequences of (S.4.2e) as inputs. -/
def PrescribedScaledWeightPositivity : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval,
    ∀ (a t : ℝ) (v₀ V : Fin 4 → ℝ) (Ehat : Fin 2 → ℝ),
      |a - d.alpha q| ≤ supplementDyadic (-24) →
      0 < t → t ≤ supplementDyadic (-2000000) →
      (∀ i, |v₀ i| ≤ supplementDyadic 500001) →
      (∀ g, |d.amplitude q g| ≤ supplementDyadic 500001) →
      (∀ i, |V i - v₀ i| ≤ 1) →
      (∀ g, |Ehat g - d.amplitude q g| ≤ supplementDyadic (-20)) →
      let w := prescribedRawWeights d q a (fun i ↦ t * V i) (fun g ↦ t ^ 2 * Ehat g)
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1

end ForsytheCG