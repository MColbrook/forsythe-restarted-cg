module

public import RestartedCG.FloquetScalarBoundsStatement
public import RestartedCG.ContourCalculusExponentialStatement
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

/-- The actual principal logarithm divided by the period, expressed by
Dunford's formula with the four prescribed circles. -/
noncomputable def prescribedFloquetGenerator {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ℝ) (R : ℂ → E →L[ℂ] E) : E →L[ℂ] E :=
  (↑T⁻¹ : ℂ) • ∑ i : Fin 4, contourFunction R (floquetDiskCentre T i : ℂ)
    (floquetDiskRadius i) Complex.log

/-- The exact principal-logarithm identity and all finite-period and
projected exponential estimates used in the Floquet argument. -/
def PrescribedFloquetHolomorphic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E],
  ∀ (M : E →L[ℂ] E) (R : ℂ → E →L[ℂ] E) (T : ℝ),
    let c := fun i ↦ (floquetDiskCentre T i : ℂ)
    let r := floquetDiskRadius
    let X := {z : ℂ | ∀ i, z ∉ ball (c i) (r i)}
    let P := fun i ↦ normalizedContourIntegral R (c i) (r i)
    let B := prescribedFloquetGenerator T R
    3/2 < T → T < 2 →
    ContinuousOn R X →
    (∀ z ∈ X, ∀ x, R z ((z • (1 : E →L[ℂ] E)-M) x) = x) →
    (∀ z ∈ X, ‖R z‖ ≤ supplementDyadic 18100010) →
    exp ((T : ℂ) • B) = M ∧
    (∀ i, P i * P i = P i ∧ Commute B (P i)) ∧
    ‖B‖ < supplementDyadic 18200000 ∧
    (∀ t ∈ Icc (0 : ℝ) T, ‖exp ((t : ℂ) • B)‖ < supplementDyadic 18200010 ∧
      ‖exp ((↑(-t) : ℂ) • B)‖ < supplementDyadic 18200010) ∧
    (∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • B) * P 0‖ ≤ supplementDyadic 18100004 * Real.exp (-(7*t/8))) ∧
    (∀ t : ℝ, 0 ≤ t → ‖exp ((↑(-t) : ℂ) • B) * (1-P 0)‖ ≤
      3*supplementDyadic 18100006 * Real.exp (t/8))

end ForsytheCG
