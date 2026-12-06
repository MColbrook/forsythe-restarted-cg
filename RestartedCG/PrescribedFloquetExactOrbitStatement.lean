module

public import RestartedCG.PrescribedFloquetShadowingStatement
public import RestartedCG.PrescribedFloquetOrbitTransferStatement

@[expose] public section


namespace ForsytheCG

open Filter
open scoped Topology

/-- The Floquet split and the exact return formula give a unique orbit in
the weighted ball with stable initial coordinate zero. The sampled centre
may be the periodic orbit at the prescribed harmonic times. -/
def PrescribedFloquetExactOrbit : Prop :=
  ∀ (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E],
  ∀ (F : ℕ → E → E) (γ : ℕ → E) (P Q : ℕ → E →L[ℝ] E)
    (B S U : E →L[ℝ] E) (NL RM : ℕ → E → E) (weight : ℕ → E → I → ℝ) (K : ℝ),
    let N := prescribedStart
    let δ := supplementDyadic (-81000000)
    let L := supplementDyadic 250000000
    let R := supplementDyadic 410000000
    let w (k : ℕ) := Real.sqrt ((N + k : ℕ) : ℝ)
    let t (k : ℕ) := ((N + k : ℕ) : ℝ)⁻¹
    let reconstruct (k : ℕ) (x : E) := γ k + P k x
    let error (k : ℕ) (z : E) := Q k (z - γ k)
    let admissible (z : ℕ → E) :=
      (∀ k, ‖error k (z k)‖ ≤ (w k)⁻¹) ∧ S (error 0 (z 0)) = 0 ∧
        ∀ k, z (k + 1) = F k (z k)
    Commute B S → Commute B U → S + U = 1 → S * S = S → S * U = 0 →
    ‖B‖ ≤ supplementDyadic 18200000 →
    (∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • B) * S‖ ≤
      supplementDyadic 20000000 * Real.exp (-(7*s/8))) →
    (∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp ((-s) • B) * U‖ ≤
      supplementDyadic 20000000 * Real.exp (s/8)) →
    (∀ k x, ‖x‖ ≤ δ → ‖NL k x‖ ≤ L * ‖x‖ ^ 2 ∧ ‖RM k x‖ ≤ R) →
    (∀ k x y, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      ‖NL k x - NL k y‖ ≤ L * (‖x‖ + ‖y‖) * ‖x - y‖ ∧
      ‖RM k x - RM k y‖ ≤ R * ‖x - y‖) →
    0 ≤ K →
    (∀ k, P k * Q k = 1 ∧ Q k * P k = 1 ∧ ‖P k‖ ≤ K) →
    (∀ k x, ‖x‖ ≤ δ →
      F k (reconstruct k x) =
        reconstruct (k+1) ((1+(t k) • B) x+(t k) • NL k x+(t k)^2 • RM k x)) →
    (∀ k z, ‖z - γ k‖ ≤ K * (w k)⁻¹ → ∀ i, 0 < weight k z i) →
    (∃! z : ℕ → E, admissible z) ∧
    (∀ z, admissible z → Tendsto (fun k ↦ z k - γ k) atTop (𝓝 0) ∧
      ∀ k i, 0 < weight k (z k) i)

end ForsytheCG
