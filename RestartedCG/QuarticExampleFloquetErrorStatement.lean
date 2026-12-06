module

public import RestartedCG.QuadraticTaylorBoundsStatement
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

/-- The exact Floquet-coordinate step and both bounds in (S.7.10).
The time estimates are the second-order estimates for the periodic
trajectory and the two neighboring Floquet factors. -/
def PrescribedFloquetError : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (F G R : E → E) (G' : E → E →L[ℝ] E) (p p₁ : E)
      (B H H₁ H₁inv : E →L[ℝ] E) (t : ℝ),
      let K := supplementDyadic 80000000
      let D := supplementDyadic 3000000
      let δ := supplementDyadic (-81000000)
      let A := G' p
      0 < t → ‖B‖ ≤ supplementDyadic 18200000 → ‖H‖ ≤ K → ‖H₁inv‖ ≤ K →
      (∀ x, H₁inv (H₁ x) = x) →
      ‖p + t • G p - p₁‖ ≤ D^2 * t^2 → ‖H₁-H‖ ≤ K*t →
      ‖H₁-H-t • (A*H-H*B)‖ ≤ K*t^2 →
      (∀ v, ‖v‖ ≤ K*δ → HasFDerivAt G (G' (p+v)) (p+v)) →
      (∀ v, ‖v‖ ≤ K*δ → ‖G' (p+v)-A‖ ≤ D*‖v‖) →
      (∀ v, ‖v‖ ≤ K*δ → F (p+v) = p+v+t • G (p+v)+t^2 • R (p+v) ∧ ‖R (p+v)‖ ≤ D) →
      (∀ v w, ‖v‖ ≤ K*δ → ‖w‖ ≤ K*δ → ‖R (p+v)-R (p+w)‖ ≤ D*‖v-w‖) →
      ∃ (Nrem Rrem : E → E),
        (∀ x, ‖x‖ ≤ δ → H₁inv (F (p+H x)-p₁) = (1+t • B) x + t • Nrem x + t^2 • Rrem x) ∧
        (∀ x, ‖x‖ ≤ δ → ‖Nrem x‖ ≤ supplementDyadic 250000000 * ‖x‖^2 ∧ ‖Rrem x‖ ≤ supplementDyadic 410000000) ∧
        (∀ x y, ‖x‖ ≤ δ → ‖y‖ ≤ δ → ‖Nrem x-Nrem y‖ ≤
          supplementDyadic 250000000 * (‖x‖+‖y‖) * ‖x-y‖ ∧
          ‖Rrem x-Rrem y‖ ≤ supplementDyadic 410000000 * ‖x-y‖)

end ForsytheCG
