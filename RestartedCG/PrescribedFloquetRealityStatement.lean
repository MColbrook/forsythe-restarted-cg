module

public import RestartedCG.PrescribedFloquetHolomorphicStatement

@[expose] public section


open Set Metric

namespace ForsytheCG

/-- Real monodromy yields a real principal logarithm and real Riesz
projections on the four conjugation-invariant disks. -/
def PrescribedFloquetReality : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    letI := RestrictScalars.normedSpace ℝ ℂ E
    ∀ (J : E →L[ℝ] E) (M : E →L[ℂ] E) (R : ℂ → E →L[ℂ] E) (T : ℝ),
    let c := fun i ↦ (floquetDiskCentre T i : ℂ)
    let r := floquetDiskRadius
    let X := {z : ℂ | ∀ i, z ∉ ball (c i) (r i)}
    let P := fun i ↦ normalizedContourIntegral R (c i) (r i)
    let B := prescribedFloquetGenerator T R
    3/2 < T → T < 2 →
    (∀ z v, J (z • v) = (starRingEnd ℂ z) • J v) →
    (∀ x, J (M x) = M (J x)) →
    ContinuousOn R X →
    (∀ z ∈ X, (z • (1 : E →L[ℂ] E)-M)*R z = 1 ∧ R z*(z • (1 : E →L[ℂ] E)-M) = 1) →
    (∀ x, J (B x) = B (J x)) ∧ (∀ i x, J (P i x) = P i (J x))

end ForsytheCG
