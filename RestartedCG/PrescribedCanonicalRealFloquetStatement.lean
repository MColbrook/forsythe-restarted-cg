module

public import RestartedCG.PrescribedFloquetSpectralSplitStatement
public import RestartedCG.PrescribedFloquetRealityStatement
public import RestartedCG.RealFloquetRestrictionStatement

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

/-- The two real Floquet operators are the real restrictions of the
principal contour logarithm and the Riesz projector of the stable disk
of this same monodromy. -/
def PrescribedCanonicalRealFloquetWitness (E Z : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] :=
  letI := RestrictScalars.normedSpace ℝ ℂ Z
  fun (I : E →L[ℝ] Z) (Re : Z →L[ℝ] E) (M : Z →L[ℂ] Z)
    (T : ℝ) (B S : E →L[ℝ] E) ↦
    let center := fun i ↦ (floquetDiskCentre T i : ℂ)
    let radius := floquetDiskRadius
    let outside := {z : ℂ | ∀ i, z ∉ Metric.ball (center i) (radius i)}
    ∃ R : ℂ → Z →L[ℂ] Z,
      ContinuousOn R outside ∧
      (∀ z ∈ outside, (z • (1 : Z →L[ℂ] Z)-M)*R z = 1 ∧
        R z*(z • (1 : Z →L[ℂ] Z)-M) = 1) ∧
      spectrum ℂ M ⊆ ⋃ i, Metric.ball (center i) (radius i) ∧
      B = restrictToRealForm I Re (prescribedFloquetGenerator T R) ∧
      S = restrictToRealForm I Re (normalizedContourIntegral R (center 0) (radius 0))

/-- The contour logarithm and its stable and complementary projections
on the real form, with the exact bounds for the discrete argument. -/
def PrescribedCanonicalRealFloquet : Prop :=
  ∀ (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] [FiniteDimensional ℂ Z] [Nontrivial Z],
    letI := RestrictScalars.normedSpace ℝ ℂ Z
    ∀ (I : E →L[ℝ] Z) (Re : Z →L[ℝ] E) (C : Z →L[ℝ] Z),
    ∀ (J M : Z →L[ℂ] Z) (Q : Fin 7 → Z →L[ℂ] Z) (T ω : ℝ),
      let Mᵣ := restrictToRealForm I Re M
      3/2 < T → T < 2 → |T*ω - 2*Real.pi| ≤ 1/2048 →
      (∀ x, Re (I x) = x) → (∀ x, C (I x) = I x) →
      (∀ z, C z = z → I (Re z) = z) → ‖I‖ ≤ 1 → ‖Re‖ ≤ 1 →
      (∀ z v, C (z • v) = (starRingEnd ℂ z) • C v) →
      (∀ z, C (M z) = M (C z)) →
      (∑ j, Q j) = 1 →
      (∀ j, J * Q j = fourierSpectrumValue ω j • Q j ∧
            Q j * J = fourierSpectrumValue ω j • Q j) →
      (∀ i j, Q i * Q j = if i = j then Q i else 0) →
      (∀ j, Module.finrank ℂ (Q j).toLinearMap.range = 1) →
      (∀ j, ‖Q j‖ ≤ supplementDyadic 18100000) →
      ‖M-exp ((T : ℂ) • J)‖ < supplementDyadic (-263799978) →
      ∃ B P : E →L[ℝ] E,
        let U := 1-P
        PrescribedCanonicalRealFloquetWitness E Z I Re M T B P ∧
        exp (T • B) = Mᵣ ∧ P * P = P ∧ Commute B P ∧
        ‖B‖ < supplementDyadic 18200000 ∧
        (∀ t ∈ Icc (0 : ℝ) T, ‖exp (t • B)‖ < supplementDyadic 18200010 ∧
          ‖exp ((-t) • B)‖ < supplementDyadic 18200010) ∧
        (∀ t : ℝ, 0 ≤ t → ‖exp (t • B) * P‖ ≤ supplementDyadic 20000000 * Real.exp (-(7*t/8))) ∧
        (∀ t : ℝ, 0 ≤ t → ‖exp ((-t) • B) * U‖ ≤ supplementDyadic 20000000 * Real.exp (t/8))

end ForsytheCG
