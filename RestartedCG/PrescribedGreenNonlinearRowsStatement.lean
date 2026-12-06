module

public import RestartedCG.PrescribedGreenLinearRowsStatement
public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


namespace ForsytheCG

/-- The quadratic nonlinear term and bounded remainder in (S.7.10) give
the two Green estimates in (S.7.15b) on the prescribed weighted ball. -/
def PrescribedGreenNonlinearRows : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (st cu : ℕ → ℕ → E →L[ℝ] E) (nonlinear remainder : ℕ → E → E),
    let N := prescribedStart
    let M := (prescribedScale : ℝ)
    let K := supplementDyadic 100000000
    let C_conv := 44 * K / 3
    let L := supplementDyadic 250000000
    let R := supplementDyadic 410000000
    let δ := supplementDyadic (-81000000)
    (∀ n i, i < n → ‖st (N + n) (N + i + 1)‖ ≤
      K * (((N + i + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (3/4 : ℝ)) →
    (∀ n i, ‖cu (N + n) (N + (n + i) + 1)‖ ≤
      K * (((N + (n + i) + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) →
    (∀ n x, N ≤ n → ‖x‖ ≤ δ → ‖nonlinear n x‖ ≤ L * ‖x‖ ^ 2 ∧ ‖remainder n x‖ ≤ R) →
    (∀ n x y, N ≤ n → ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      ‖nonlinear n x - nonlinear n y‖ ≤ L * (‖x‖ + ‖y‖) * ‖x - y‖ ∧
      ‖remainder n x - remainder n y‖ ≤ R * ‖x - y‖) →
    (∀ (u : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 →
      ∀ k, Summable (prescribedGreenBackwardTerm cu nonlinear remainder u k)) ∧
    (∀ (u : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 →
      ∀ k, ‖prescribedGreenOutput st cu nonlinear remainder u k‖ ≤ C_conv * (L + R) / M) ∧
    (∀ (u v : RestartedCG.ShadowingSequence E), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∀ k, ‖prescribedGreenOutput st cu nonlinear remainder u k -
        prescribedGreenOutput st cu nonlinear remainder v k‖ ≤
        (2 * C_conv * L / M + C_conv * R / M ^ 2) * ‖u - v‖)

end ForsytheCG
