module

public import RestartedCG.PrescribedFloquetForcingStatement
public import RestartedCG.PrescribedFloquetExactOrbitStatement

@[expose] public section


open Filter NormedSpace
open scoped Topology

namespace ForsytheCG

/-- Sample the actual rescaled map and the Floquet factors at (S.7.2),
then solve the unique exact recurrence selected in (S.7.12–13). -/
def PrescribedSampledFloquetOrbit : Prop :=
  ∀ (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E],
  ∀ (F R : ℝ → E → E) (G : E → E) (G' : E → E →L[ℝ] E) (γ : ℝ → E)
    (P Q : ℝ → E →L[ℝ] E) (B S : E →L[ℝ] E) (weight : ℝ → E → I → ℝ),
    let K := supplementDyadic 80000000
    let D := supplementDyadic 3000000
    let δ := supplementDyadic (-81000000)
    let τ := prescribedHarmonicTime
    let t := fun k ↦ ((prescribedStart+k : ℕ) : ℝ)⁻¹
    let w := fun k ↦ Real.sqrt ((prescribedStart+k : ℕ) : ℝ)
    let A := fun u ↦ G' (γ u)
    let error := fun k z ↦ Q (τ k) (z-γ (τ k))
    let admissible := fun z : ℕ → E ↦
      (∀ k, ‖error k (z k)‖ ≤ (w k)⁻¹) ∧ S (error 0 (z 0)) = 0 ∧
      ∀ k, z (k+1) = F (t k) (z k)
    S*S = S → Commute B S → ‖B‖ ≤ supplementDyadic 18200000 →
    (∀ u : ℝ, 0 ≤ u → ‖exp (u • B)*S‖ ≤ supplementDyadic 20000000*Real.exp (-(7*u/8))) →
    (∀ u : ℝ, 0 ≤ u → ‖exp ((-u) • B)*(1-S)‖ ≤ supplementDyadic 20000000*Real.exp (u/8)) →
    (∀ u, ‖P u‖ ≤ K ∧ ‖Q u‖ ≤ K ∧ P u*Q u = 1 ∧ Q u*P u = 1) →
    (∀ u v, 0 ≤ v →
      ‖γ u+v • G (γ u)-γ (u+v)‖ ≤ D^2*v^2 ∧
      ‖P (u+v)-P u‖ ≤ K*v ∧
      ‖P (u+v)-P u-v • (A u*P u-P u*B)‖ ≤ K*v^2) →
    (∀ k v, ‖v‖ ≤ K*δ →
      HasFDerivAt G (G' (γ (τ k)+v)) (γ (τ k)+v) ∧
      ‖G' (γ (τ k)+v)-A (τ k)‖ ≤ D*‖v‖) →
    (∀ k v, ‖v‖ ≤ K*δ →
      F (t k) (γ (τ k)+v) = γ (τ k)+v+(t k) • G (γ (τ k)+v)+(t k)^2 • R (t k) (γ (τ k)+v) ∧
      ‖R (t k) (γ (τ k)+v)‖ ≤ D) →
    (∀ k v u, ‖v‖ ≤ K*δ → ‖u‖ ≤ K*δ →
      ‖R (t k) (γ (τ k)+v)-R (t k) (γ (τ k)+u)‖ ≤ D*‖v-u‖) →
    (∀ k z, ‖z-γ (τ k)‖ ≤ K*(w k)⁻¹ → ∀ i, 0 < weight (t k) z i) →
    (∃! z : ℕ → E, admissible z) ∧
    (∀ z, admissible z → Tendsto (fun k ↦ z k-γ (τ k)) atTop (𝓝 0) ∧
      ∀ k i, 0 < weight (t k) (z k) i)

end ForsytheCG
