module

public import RestartedCG.PrescribedGreenFixedPointStatement
public import RestartedCG.QuarticExampleFloquetProductsStatement

@[expose] public section


namespace ForsytheCG

/-- Existence and local uniqueness for the prescribed Floquet recurrence in
the full weighted ball. The nonlinear terms satisfy the two bounds of
(S.7.10) on the fixed neighborhood. -/
def PrescribedFloquetShadowing : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E],
  ∀ (B S U : E →L[ℝ] E) (nonlinear remainder : ℕ → E → E),
    let N := prescribedStart
    let L := supplementDyadic 250000000
    let R := supplementDyadic 410000000
    let δ := supplementDyadic (-81000000)
    Commute B S → Commute B U → S + U = 1 → S * S = S → S * U = 0 →
    ‖B‖ ≤ supplementDyadic 18200000 →
    (∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • B) * S‖ ≤
      supplementDyadic 20000000 * Real.exp (-(7*s/8))) →
    (∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp ((-s) • B) * U‖ ≤
      supplementDyadic 20000000 * Real.exp (s/8)) →
    (∀ n x, N ≤ n → ‖x‖ ≤ δ → ‖nonlinear n x‖ ≤ L * ‖x‖ ^ 2 ∧ ‖remainder n x‖ ≤ R) →
    (∀ n x y, N ≤ n → ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      ‖nonlinear n x - nonlinear n y‖ ≤ L * (‖x‖ + ‖y‖) * ‖x - y‖ ∧
      ‖remainder n x - remainder n y‖ ≤ R * ‖x - y‖) →
    ∃! u : RestartedCG.ShadowingSequence E,
      ‖u‖ ≤ 1 ∧ S (prescribedGreenCoordinate u 0) = 0 ∧
      ∀ k, prescribedGreenCoordinate u (k + 1) =
        (1 + ((N + k : ℕ) : ℝ)⁻¹ • B) (prescribedGreenCoordinate u k) +
          prescribedGreenForce nonlinear remainder (N + k) (prescribedGreenCoordinate u k)

end ForsytheCG
