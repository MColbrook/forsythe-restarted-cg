module

public import RestartedCG.QuarticExampleFloquetErrorStatement
public import RestartedCG.QuarticExamplePhaseStatement

@[expose] public section


namespace ForsytheCG

/-- Substituting the harmonic time in the exact return map gives the exact
Floquet equation and the two nonlinear bounds at every index (n=N+k). -/
def PrescribedFloquetForcing : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (F R : ℝ → E → E) (G : E → E) (G' : E → E →L[ℝ] E)
      (γ : ℝ → E) (P Q : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E),
    let K := supplementDyadic 80000000
    let D := supplementDyadic 3000000
    let δ := supplementDyadic (-81000000)
    let τ := prescribedHarmonicTime
    let t := fun k ↦ ((prescribedStart + k : ℕ) : ℝ)⁻¹
    let A := fun u ↦ G' (γ u)
    let reconstruct := fun k x ↦ γ (τ k) + P (τ k) x
    ‖B‖ ≤ supplementDyadic 18200000 →
    (∀ u, ‖P u‖ ≤ K ∧ ‖Q u‖ ≤ K ∧ P u * Q u = 1 ∧ Q u * P u = 1) →
    (∀ u v, 0 ≤ v →
      ‖γ u+v • G (γ u)-γ (u+v)‖ ≤ D^2*v^2 ∧
      ‖P (u+v)-P u‖ ≤ K*v ∧
      ‖P (u+v)-P u-v • (A u*P u-P u*B)‖ ≤ K*v^2) →
    (∀ k v, ‖v‖ ≤ K*δ →
      HasFDerivAt G (G' (γ (τ k)+v)) (γ (τ k)+v) ∧
      ‖G' (γ (τ k)+v) - A (τ k)‖ ≤ D*‖v‖) →
    (∀ k v, ‖v‖ ≤ K*δ →
      F (t k) (γ (τ k)+v) = γ (τ k)+v+(t k) • G (γ (τ k)+v)+(t k)^2 • R (t k) (γ (τ k)+v) ∧
      ‖R (t k) (γ (τ k)+v)‖ ≤ D) →
    (∀ k v w, ‖v‖ ≤ K*δ → ‖w‖ ≤ K*δ →
      ‖R (t k) (γ (τ k)+v) - R (t k) (γ (τ k)+w)‖ ≤ D*‖v-w‖) →
    ∃ NL RM : ℕ → E → E,
      (∀ k x, ‖x‖ ≤ δ →
        F (t k) (reconstruct k x) =
          reconstruct (k+1) ((1+(t k) • B) x+(t k) • NL k x+(t k)^2 • RM k x)) ∧
      (∀ k x, ‖x‖ ≤ δ →
        ‖NL k x‖ ≤ supplementDyadic 250000000*‖x‖^2 ∧ ‖RM k x‖ ≤ supplementDyadic 410000000) ∧
      (∀ k x y, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
        ‖NL k x-NL k y‖ ≤ supplementDyadic 250000000*(‖x‖+‖y‖)*‖x-y‖ ∧
        ‖RM k x-RM k y‖ ≤ supplementDyadic 410000000*‖x-y‖)

end ForsytheCG
