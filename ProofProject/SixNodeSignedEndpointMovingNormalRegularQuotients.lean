module

public import ProofProject.SixNodeSignedEndpointMovingNormalReturn
public import ProofProject.SmoothHadamardRegularDivision

@[expose] public section


/-!
# Regular outer quotients in the signed moving-normal chart

The original endpoint division retained only continuity because that was all
its first consumer needed. The collision division needs two more normal
derivatives. Since the root increments are smooth and the signed
endpoint face is even, the same explicit Hadamard quotient is in fact `C⁴`.
This module performs that division before either local inverse and then
transports the resulting regular quotient through both smooth charts.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 3000000

/-- The two outer quotients can be chosen simultaneously with four retained
derivatives in the moving-root normal chart. -/
theorem exists_sixNodeSignedEndpointMovingNormalRootIncrement_sq_factors_contDiffAt_four
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ∃ qRho qSigma : SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContDiffAt ℝ 4 qRho target0 ∧
      ContDiffAt ℝ 4 qSigma target0 ∧
      (∀ᶠ t in nhds target0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              ((inv (movingInv t)).2, (inv (movingInv t)).1) =
          t.1.1 ^ 2 * qRho t) ∧
      ∀ᶠ t in nhds target0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              ((inv (movingInv t)).2, (inv (movingInv t)).1) =
          t.1.2 ^ 2 * qSigma t := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let lowerReorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    fun s ↦ ((s.2, s.1.2), s.1.1)
  let upperReorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    fun s ↦ ((s.2, s.1.1), s.1.2)
  let fRho := sixNodeSignedEndpointLowerRootIncrementParameterized
    lam base gamma beta pivot
  let fSigma := sixNodeSignedEndpointUpperRootIncrementParameterized
    lam base gamma beta pivot
  have hfRho : ContDiffAt ℝ 6 fRho 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRootIncrementParameterized
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hfixed).of_le (by norm_num)
  have hfSigma : ContDiffAt ℝ 6 fSigma 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRootIncrementParameterized
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hfixed).of_le (by norm_num)
  have hfaceRhoRaw :=
    eventually_sixNodeSignedEndpointLowerRootIncrement_lowerFace_eq_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hgp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  have hfaceRho : ∀ᶠ p : SixNodeSignedEndpointLowerPassive gamma beta
      in nhds 0, fRho (p, 0) = 0 := by
    simpa only [fRho,
      sixNodeSignedEndpointLowerRootIncrementParameterized] using hfaceRhoRaw
  have hevenRho :
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦
        fRho (p.1, -p.2)) =ᶠ[nhds 0] fRho := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRootIncrement_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2
  obtain ⟨qRhoRaw, hqRhoRawSmooth, hqRhoRawFactor⟩ :=
    exists_contDiffAt_sq_factor_last_of_even_face
      (n := 4) hfRho hfaceRho hevenRho
  have hfaceSigmaRaw :=
    eventually_sixNodeSignedEndpointUpperRootIncrement_upperFace_eq_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  have hfaceSigma : ∀ᶠ p : SixNodeSignedEndpointUpperPassive gamma beta
      in nhds 0, fSigma (p, 0) = 0 := by
    simpa only [fSigma,
      sixNodeSignedEndpointUpperRootIncrementParameterized] using hfaceSigmaRaw
  have hevenSigma :
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦
        fSigma (p.1, -p.2)) =ᶠ[nhds 0] fSigma := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRootIncrement_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2
  obtain ⟨qSigmaRaw, hqSigmaRawSmooth, hqSigmaRawFactor⟩ :=
    exists_contDiffAt_sq_factor_last_of_even_face
      (n := 4) hfSigma hfaceSigma hevenSigma
  let source : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun t ↦ inv (movingInv t)
  let lowerCoord := fun t ↦ lowerReorder (source t)
  let upperCoord := fun t ↦ upperReorder (source t)
  let qRho : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ qRhoRaw (lowerCoord t)
  let qSigma : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ qSigmaRaw (upperCoord t)
  have hmoving0 : movingInv target0 = target0 :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinv0 : inv target0 = 0 :=
    sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hsource0 : source target0 = 0 := by
    simp only [source, hmoving0, hinv0]
  have hmovingSmooth : ContDiffAt ℝ ⊤ movingInv target0 :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvSmooth : ContDiffAt ℝ ⊤ inv target0 :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvAtMoving : ContDiffAt ℝ ⊤ inv (movingInv target0) := by
    simpa only [hmoving0] using hinvSmooth
  have hsourceSmooth : ContDiffAt ℝ ⊤ source target0 := by
    simpa only [source, Function.comp_def] using
      hinvAtMoving.comp target0 hmovingSmooth
  have hlowerReorder : ContDiff ℝ ⊤ lowerReorder := by
    dsimp [lowerReorder]
    fun_prop
  have hupperReorder : ContDiff ℝ ⊤ upperReorder := by
    dsimp [upperReorder]
    fun_prop
  have hlowerCoord : ContDiffAt ℝ ⊤ lowerCoord target0 := by
    exact hlowerReorder.contDiffAt.comp target0 hsourceSmooth
  have hupperCoord : ContDiffAt ℝ ⊤ upperCoord target0 := by
    exact hupperReorder.contDiffAt.comp target0 hsourceSmooth
  have hlowerCoord0 : lowerCoord target0 = 0 := by
    rw [show lowerCoord target0 = lowerReorder (source target0) by rfl,
      hsource0]
    rfl
  have hupperCoord0 : upperCoord target0 = 0 := by
    rw [show upperCoord target0 = upperReorder (source target0) by rfl,
      hsource0]
    rfl
  have hqRho : ContDiffAt ℝ 4 qRho target0 := by
    change ContDiffAt ℝ 4 (fun t ↦ qRhoRaw (lowerCoord t)) target0
    have houter : ContDiffAt ℝ 4 qRhoRaw (lowerCoord target0) := by
      rw [hlowerCoord0]
      exact hqRhoRawSmooth
    exact houter.comp target0 (hlowerCoord.of_le (by simp))
  have hqSigma : ContDiffAt ℝ 4 qSigma target0 := by
    change ContDiffAt ℝ 4 (fun t ↦ qSigmaRaw (upperCoord t)) target0
    have houter : ContDiffAt ℝ 4 qSigmaRaw (upperCoord target0) := by
      rw [hupperCoord0]
      exact hqSigmaRawSmooth
    exact houter.comp target0 (hupperCoord.of_le (by simp))
  have hsourceT : Tendsto source (nhds target0) (nhds 0) := by
    simpa only [hsource0] using hsourceSmooth.continuousAt.tendsto
  have hlowerT : Tendsto lowerCoord (nhds target0) (nhds 0) := by
    simpa only [hlowerCoord0] using hlowerCoord.continuousAt.tendsto
  have hupperT : Tendsto upperCoord (nhds target0) (nhds 0) := by
    simpa only [hupperCoord0] using hupperCoord.continuousAt.tendsto
  have hrawRho := hlowerT.eventually hqRhoRawFactor
  have hrawSigma := hupperT.eventually hqSigmaRawFactor
  have hmovingAmp :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvAmpRaw :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hmovingT : Tendsto movingInv (nhds target0) (nhds target0) := by
    simpa only [hmoving0] using hmovingSmooth.continuousAt.tendsto
  have hinvAmp := hmovingT.eventually hinvAmpRaw
  refine ⟨qRho, qSigma, hqRho, hqSigma, ?_, ?_⟩
  · filter_upwards [hrawRho, hmovingAmp, hinvAmp] with t ht hm ha
    have hsourceAmp : (source t).1 = t.1 := by
      rw [show (source t).1 = (movingInv t).1 by exact ha, hm]
    change sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot ((source t).2, (source t).1) =
      t.1.1 ^ 2 * qRho t
    have ht' : fRho (lowerCoord t) =
        (lowerCoord t).2 ^ 2 * qRhoRaw (lowerCoord t) := by
      simpa only [smul_eq_mul] using ht
    rw [← hsourceAmp]
    simpa [fRho, lowerCoord, lowerReorder, qRho,
      sixNodeSignedEndpointLowerRootIncrementParameterized] using ht'
  · filter_upwards [hrawSigma, hmovingAmp, hinvAmp] with t ht hm ha
    have hsourceAmp : (source t).1 = t.1 := by
      rw [show (source t).1 = (movingInv t).1 by exact ha, hm]
    change sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot ((source t).2, (source t).1) =
      t.1.2 ^ 2 * qSigma t
    have ht' : fSigma (upperCoord t) =
        (upperCoord t).2 ^ 2 * qSigmaRaw (upperCoord t) := by
      simpa only [smul_eq_mul] using ht
    rw [← hsourceAmp]
    simpa [fSigma, upperCoord, upperReorder, qSigma,
      sixNodeSignedEndpointUpperRootIncrementParameterized] using ht'

end

end ProofProject
