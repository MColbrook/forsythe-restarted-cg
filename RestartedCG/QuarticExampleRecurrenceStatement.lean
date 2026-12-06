module

public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


namespace ForsytheCG

/-- The Euler operator in (S.7.8). -/
noncomputable def prescribedEulerOperator {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B_Fl : E →L[ℝ] E) (n : ℕ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (n : ℝ)⁻¹ • B_Fl

/-- The Green equation implies the exact prescribed Euler recurrence and the stable initial
condition. The linear hypotheses are the one-step identities for the two evolution products in
(S.7.7). -/
def PrescribedGreenOrbitRecurrence : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (B_Fl P Q : E →L[ℝ] E) (st cu : ℕ → ℕ → E →L[ℝ] E)
    (nonlinear remainder : ℕ → E → E) (u : RestartedCG.ShadowingSequence E),
    let N := prescribedStart
    let A := prescribedEulerOperator B_Fl
    ‖u‖ ≤ 1 →
    (∀ x, P x + Q x = x) →
    (∀ k i, i < k → st (N + (k + 1)) (N + i + 1) =
      (A (N + k)).comp (st (N + k) (N + i + 1))) →
    (∀ k, st (N + (k + 1)) (N + k + 1) = P) →
    (∀ k, (A (N + k)).comp (cu (N + k) (N + (k + 0) + 1)) = Q) →
    (∀ k i, (A (N + k)).comp (cu (N + k) (N + (k + (i + 1)) + 1)) =
      cu (N + (k + 1)) (N + ((k + 1) + i) + 1)) →
    (∀ i, P.comp (cu N (N + i + 1)) = 0) →
    (∀ k, Summable (prescribedGreenBackwardTerm cu nonlinear remainder u k)) →
    (∀ k, u k = prescribedGreenOutput st cu nonlinear remainder u k) →
    let x := prescribedGreenCoordinate u
    P (x 0) = 0 ∧
    (∀ k, ‖x k‖ ≤ (Real.sqrt ((N + k : ℕ) : ℝ))⁻¹) ∧
    (∀ k, x (k + 1) = A (N + k) (x k) +
      prescribedGreenForce nonlinear remainder (N + k) (x k))

end ForsytheCG