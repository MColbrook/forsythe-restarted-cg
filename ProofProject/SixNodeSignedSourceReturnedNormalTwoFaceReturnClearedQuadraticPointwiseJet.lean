module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnClearedPointwiseJet
public import ProofProject.SixNodeSignedSourceCollisionIdentity

@[expose] public section


/-!
# Pointwise quadratic first jet behind ideal-membership criterion

The recovered-quadratic coefficient drift has an exact sum-of-two-
squares factorization in the signed endpoint amplitudes. Pulling that
factorization into the lower raw colon ordering gives its complete zero first
jet at the two-face corner, including at common-factor collisions.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

private theorem hasFDerivAt_sq_smul_zero
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E → ℝ} {A : E → F} {z' : E →L[ℝ] ℝ}
    {A' : E →L[ℝ] F} {x : E}
    (hz : HasFDerivAt z z' x) (hA : HasFDerivAt A A' x)
    (hz0 : z x = 0) :
    HasFDerivAt (fun p ↦ (z p ^ 2 : ℝ) • A p)
      (0 : E →L[ℝ] F) x := by
  have hsq := hz.mul hz
  have hprod := hsq.smul (𝕜' := ℝ) hA
  convert hprod using 1
  · funext p
    simp [pow_two]
  · simp [hz0]

/-- The two lower recovered-quadratic coefficient increments have
zero value and zero complete first derivative at the raw signed two-face
corner. This is the uncorrected part of the ideal-membership criterion; unlike ordinary-square
ideal membership, it is unconditional at a rank-one factor collision. -/
theorem sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrement_zero_fderiv
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    let increment :
        SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →
          (Fin 2 → ℝ) := fun p j ↦
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
          lam base gamma beta pivot j p -
        sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
          lam base gamma beta pivot j p
    increment 0 = 0 ∧ fderiv ℝ increment 0 = 0 := by
  dsimp only
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let pack : Raw → Chart :=
    sixNodeSignedEndpointLowerRawColonPack
  let increment : Raw → (Fin 2 → ℝ) := fun p j ↦
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j p
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    exists_sixNodeSignedEndpointQuadraticCoefficientDrift_two_sq_factors
      (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta
        hdet henergy hdetNext henergyNext hfixed
  let Araw : Raw → (Fin 2 → ℝ) := fun p ↦ A (pack p)
  let Braw : Raw → (Fin 2 → ℝ) := fun p ↦ B (pack p)
  let z : Raw → ℝ := fun p ↦ p.1.2
  let s : Raw → ℝ := fun p ↦ p.2
  let rhs : Raw → (Fin 2 → ℝ) :=
    (fun p ↦ z p ^ 2 • Araw p) +
      fun p ↦ s p ^ 2 • Braw p
  have hpack : ContDiffAt ℝ ⊤ pack 0 := by
    change ContDiffAt ℝ ⊤
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    fun_prop
  have hpack0 : pack 0 = (0 : Chart) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> rfl
  have hAat : ContDiffAt ℝ 2 A (pack 0) := by
    rw [hpack0]
    exact hA
  have hBat : ContDiffAt ℝ 2 B (pack 0) := by
    rw [hpack0]
    exact hB
  have hAraw : DifferentiableAt ℝ Araw 0 := by
    exact (hAat.comp 0 (hpack.of_le (by simp))).differentiableAt
      (by norm_num)
  have hBraw : DifferentiableAt ℝ Braw 0 := by
    exact (hBat.comp 0 (hpack.of_le (by simp))).differentiableAt
      (by norm_num)
  have hz : DifferentiableAt ℝ z 0 := by
    dsimp only [z]
    fun_prop
  have hs : DifferentiableAt ℝ s 0 := by
    change DifferentiableAt ℝ
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2) 0
    fun_prop
  have hz0 : z 0 = 0 := by
    rfl
  have hs0 : s 0 = 0 := by
    rfl
  have hrhs : HasFDerivAt rhs
      (0 : Raw →L[ℝ] (Fin 2 → ℝ)) 0 := by
    dsimp only [rhs]
    have hadd :=
      (hasFDerivAt_sq_smul_zero hz.hasFDerivAt hAraw.hasFDerivAt hz0).add
        (hasFDerivAt_sq_smul_zero hs.hasFDerivAt hBraw.hasFDerivAt hs0)
    simpa only [zero_add] using hadd
  have hpackT : Tendsto pack (nhds 0) (nhds (0 : Chart)) := by
    rw [← hpack0]
    exact hpack.continuousAt.tendsto
  have hlocal : increment =ᶠ[nhds 0] rhs := by
    filter_upwards [hpackT.eventually hfactor] with p hp
    change sixNodeSignedEndpointQuadraticCoefficientDrift
        lam base gamma beta pivot (pack p) = _
    rw [hp]
    simp [rhs, z, s, Araw, Braw, pack,
      sixNodeSignedEndpointLowerRawColonPack]
  have hvalue : increment 0 = 0 := by
    rw [hlocal.self_of_nhds]
    simp [rhs, z, s]
  have hderiv : fderiv ℝ increment 0 = 0 :=
    hlocal.fderiv_eq.trans hrhs.fderiv
  simpa only [increment] using And.intro hvalue hderiv

end

end ProofProject
