module

public import RestartedCG.QuarticExamplePositivityStatement
public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


open ProofProject Set

namespace ForsytheCG

/-- The entire Floquet error ball stays in the scaled weight chart, including the admissible time
step and the positive reconstruction. -/
def PrescribedScaledOrbitDomain : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
  ∀ (q : ℝ), q ∈ restartFourQInterval →
  ∀ (v₀ : Fin 4 → ℝ) (a : E →L[ℝ] ℝ) (V : E →L[ℝ] (Fin 4 → ℝ)) (W : E →L[ℝ] (Fin 2 → ℝ))
    (center : E) (γ : ℕ → E),
    let K := supplementDyadic 80000000
    let δ := supplementDyadic (-81000000)
    let τ := fun k ↦ ((prescribedStart+k : ℕ) : ℝ)⁻¹
    let weight := fun k z ↦ prescribedRawWeights d q (a z)
      (fun i ↦ τ k * V z i) (fun g ↦ (τ k)^2 * W z g)
    ‖a‖ ≤ 1 → ‖V‖ ≤ 1 → ‖W‖ ≤ 1 →
    a center = d.alpha q → V center = v₀ → W center = d.amplitude q →
    (∀ i, |v₀ i| ≤ supplementDyadic 500001) →
    (∀ g, |d.amplitude q g| ≤ supplementDyadic 500001) →
    (∀ k, ‖γ k-center‖ ≤ supplementDyadic (-100)) →
    (∀ k, 0 < τ k ∧ τ k ≤ supplementDyadic (-2000000)) ∧
    (∀ k z, ‖z-γ k‖ ≤ K*δ →
      |a z-d.alpha q| ≤ supplementDyadic (-24) ∧
      (∀ i, |V z i-v₀ i| ≤ 1) ∧
      (∀ g, |W z g-d.amplitude q g| ≤ supplementDyadic (-20)) ∧
      (∀ i, 0 < weight k z i) ∧ ∑ i, weight k z i = 1)

end ForsytheCG
