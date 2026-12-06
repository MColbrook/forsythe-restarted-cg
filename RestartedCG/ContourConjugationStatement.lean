module

public import RestartedCG.ContourProjectorStatement

@[expose] public section


open Metric

namespace ForsytheCG

/-- Conjugating the integrand and the real-centred circle preserves
the normalized orientation of the holomorphic calculus. -/
def ContourConjugation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    letI := RestrictScalars.normedSpace ℝ ℂ E
    ∀ (J : E →L[ℝ] E) (u : ℂ → E) (c r : ℝ),
      (∀ z v, J (z • v) = (starRingEnd ℂ z) • J v) →
      0 ≤ r → ContinuousOn u (sphere (c : ℂ) r) →
      J (normalizedContourIntegral u (c : ℂ) r) =
        normalizedContourIntegral (fun z ↦ J (u (starRingEnd ℂ z))) (c : ℂ) r

end ForsytheCG
