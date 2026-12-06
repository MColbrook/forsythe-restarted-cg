module

public import RestartedCG.PrescribedGreenFixedPointStatement

@[expose] public section


namespace ForsytheCG

open Filter
open scoped Topology

/-- Transfer an exact Floquet update back to the sampled state coordinates.
The full weighted ball is represented by bounded normalized sequences.
The reconstruction tube is the radius supplied by the bound on P. -/
def PrescribedFloquetOrbitTransfer : Prop :=
  ∀ (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : ℕ → E → E) (γ : ℕ → E) (P Q : ℕ → E →L[ℝ] E) (S : E →L[ℝ] E)
    (A : ℕ → E →L[ℝ] E) (f : ℕ → E → E) (weight : ℕ → E → I → ℝ) (K : ℝ),
    let N := prescribedStart
    let δ := supplementDyadic (-81000000)
    let w (k : ℕ) := Real.sqrt ((N + k : ℕ) : ℝ)
    let reconstruct (k : ℕ) (x : E) := γ k + P k x
    let error (k : ℕ) (z : E) := Q k (z - γ k)
    let admissible (z : ℕ → E) :=
      (∀ k, ‖error k (z k)‖ ≤ (w k)⁻¹) ∧ S (error 0 (z 0)) = 0 ∧
        ∀ k, z (k + 1) = F k (z k)
    0 ≤ K →
    (∀ k, P k * Q k = 1 ∧ Q k * P k = 1 ∧ ‖P k‖ ≤ K) →
    (∀ k x, ‖x‖ ≤ δ → F k (reconstruct k x) = reconstruct (k + 1) (A k x + f k x)) →
    (∀ k z, ‖z - γ k‖ ≤ K * (w k)⁻¹ → ∀ i, 0 < weight k z i) →
    (∃! u : RestartedCG.ShadowingSequence E,
      ‖u‖ ≤ 1 ∧ S (prescribedGreenCoordinate u 0) = 0 ∧
        ∀ k, prescribedGreenCoordinate u (k + 1) =
          A k (prescribedGreenCoordinate u k) + f k (prescribedGreenCoordinate u k)) →
    (∃! z : ℕ → E, admissible z) ∧
    (∀ z, admissible z → Tendsto (fun k ↦ z k - γ k) atTop (𝓝 0) ∧
      ∀ k i, 0 < weight k (z k) i)

end ForsytheCG
