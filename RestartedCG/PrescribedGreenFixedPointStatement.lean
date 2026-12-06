module

public import RestartedCG.PrescribedGreenEvolutionStatement

@[expose] public section


namespace ForsytheCG

/-- The prescribed Green contraction has a unique solution of the exact Euler
recurrence (S.7.8) satisfying the stable initial condition in the weighted ball
(S.7.12). The hypotheses on the kernels are their product evolution identities
and the quarter-power part of (S.7.7). -/
def PrescribedGreenFixedPoint : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (A : ℕ → E →L[ℝ] E) (st cu : ℕ → ℕ → E →L[ℝ] E)
    (S U : E →L[ℝ] E) (nonlinear remainder : ℕ → E → E),
    let N := prescribedStart
    let M := (prescribedScale : ℝ)
    let K := supplementDyadic 100000000
    let C_conv := 44 * K / 3
    let L_nl := supplementDyadic 250000000
    let R_rem := supplementDyadic 410000000
    (∀ y, S y + U y = y) →
    (∀ k y, S (A (N + k) y) = A (N + k) (S y)) →
    (∀ n k y, S (st (N + n) (N + k) y) = st (N + n) (N + k) y) →
    (∀ n k y, S (cu (N + n) (N + k) y) = 0) →
    (∀ k y, st (N + k) (N + k) y = S y) →
    (∀ k y, cu (N + k) (N + k) y = U y) →
    (∀ n k, k ≤ n → ∀ y, st (N + (n + 1)) (N + k) y =
      A (N + n) (st (N + n) (N + k) y)) →
    (∀ n k, n < k → ∀ y, A (N + n) (cu (N + n) (N + k) y) =
      cu (N + (n + 1)) (N + k) y) →
    (∀ n k, n ≤ k → ∀ y, cu (N + n) (N + (k + 1)) (A (N + k) y) =
      cu (N + n) (N + k) y) →
    (∀ n j, ‖cu (N + n) (N + (n + j))‖ ≤
      K * (((N + (n + j) : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) →
    (∀ (u : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 →
      ∀ k, Summable (prescribedGreenBackwardTerm cu nonlinear remainder u k)) →
    (∀ (u : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 →
      ∀ k, ‖prescribedGreenOutput st cu nonlinear remainder u k‖ ≤ C_conv * (L_nl + R_rem) / M) →
    (∀ (u v : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∀ k, ‖prescribedGreenOutput st cu nonlinear remainder u k -
        prescribedGreenOutput st cu nonlinear remainder v k‖ ≤
        (2 * C_conv * L_nl / M + C_conv * R_rem / M ^ 2) * ‖u - v‖) →
    ∃! u : RestartedCG.ShadowingSequence E,
      ‖u‖ ≤ 1 ∧ S (prescribedGreenCoordinate u 0) = 0 ∧
      ∀ k, prescribedGreenCoordinate u (k + 1) =
        A (N + k) (prescribedGreenCoordinate u k) +
          prescribedGreenForce nonlinear remainder (N + k) (prescribedGreenCoordinate u k)

end ForsytheCG
