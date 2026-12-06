module

public import ProofProject.SixNodeTwoFaceCubicGcdProbeChartBridge
public import ProofProject.SixNodeOneFaceCubicGcdProbeDeterminant

@[expose] public section


/-!
# Concrete two-face cubic-gcd coefficient determinant

The zero-amplitude two-face probes reconstruct exactly the same regular
weights as the signed one-face fixed-`K` probes.  Their four half-jets are
therefore the already-computed normalized interpolation obstructions, whose
determinant is nonzero.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 10000000

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- The four two-face determinant probe half-jets are the standard two
normalized quadratic interpolation obstructions. -/
theorem twoFaceFourLine_probe_halfJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hKfac : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0)
    (hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0) :
    let K := sixNodeExplicitRecoveredQuadratic lam base
    let s₀ := deriv (fun u ↦ d.root u 0) 0
    let s₂ := deriv (fun u ↦ d.root u 4) 0
    (((2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂) rho ∧
     (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂) sigma) ∧
    ((2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdOppositeObstruction
          K r₀ r₁ r₂ s₀ s₂) rho ∧
     (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdOppositeObstruction
          K r₀ r₁ r₂ s₀ s₂) sigma)) := by
  dsimp only
  obtain ⟨oneCoeff⟩ := d.exists_oneFaceFourLineCurrentNormalCoefficientData
    hlam hgp hbaseGamma hsum hdet henergy hdetNext henergyNext hfixed
      hPzero hself hKfac hrs
  have hone := d.oneFaceFourLine_probe_halfJets
    hlam hgp hbaseGamma hsum hdet henergy hdetNext henergyNext hfixed
      hself hPzero hKfac hrs hr₀r₁ hr₀r₂ hr₁r₂ hGrho hGsigma oneCoeff
  have hbridgeP :=
    d.eventually_twoFaceRootAmplitudeScalarLine_currentNormals_eq_oneFace
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed hPzero
        positiveCubicGcdPrimaryRootDirection
  have hbridgeO :=
    d.eventually_twoFaceRootAmplitudeScalarLine_currentNormals_eq_oneFace
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed hPzero
        positiveCubicGcdOppositeRootDirection
  have hPLower :
      (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
        gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
          henergy hfixed
          (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) =ᶠ[nhds 0]
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal lam base
        gamma pivot hlam hgp hbaseGamma hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) := by
    change
      (fun t : ℝ ↦ sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot
          (d.twoFaceRootAmplitudeChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
                (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)))) =ᶠ[nhds 0]
      (fun t : ℝ ↦ sixNodeOneFaceCurrentLowerMovingNormal
        lam base gamma pivot
          (d.oneFaceRootKChart
            hlam hgp hbaseGamma hsum hdet henergy hfixed
              (sixNodeOneFaceCubicGcdFourLineToRootK
                (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection))))
    filter_upwards [hbridgeP] with t ht
    simpa only [twoFaceFourLineToRootAmplitude_smul_primaryProbe,
      oneFaceFourLineToRootK_smul_primaryProbe] using ht.1
  have hPUpper :
      (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
        gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
          henergy hfixed
          (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) =ᶠ[nhds 0]
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal lam base
        gamma pivot hlam hgp hbaseGamma hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) := by
    change
      (fun t : ℝ ↦ sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot
          (d.twoFaceRootAmplitudeChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
                (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)))) =ᶠ[nhds 0]
      (fun t : ℝ ↦ sixNodeOneFaceCurrentUpperMovingNormal
        lam base gamma pivot
          (d.oneFaceRootKChart
            hlam hgp hbaseGamma hsum hdet henergy hfixed
              (sixNodeOneFaceCubicGcdFourLineToRootK
                (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection))))
    filter_upwards [hbridgeP] with t ht
    simpa only [twoFaceFourLineToRootAmplitude_smul_primaryProbe,
      oneFaceFourLineToRootK_smul_primaryProbe] using ht.2
  have hOLower :
      (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
        gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
          henergy hfixed
          (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) =ᶠ[nhds 0]
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal lam base
        gamma pivot hlam hgp hbaseGamma hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) := by
    change
      (fun t : ℝ ↦ sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot
          (d.twoFaceRootAmplitudeChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
                (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)))) =ᶠ[nhds 0]
      (fun t : ℝ ↦ sixNodeOneFaceCurrentLowerMovingNormal
        lam base gamma pivot
          (d.oneFaceRootKChart
            hlam hgp hbaseGamma hsum hdet henergy hfixed
              (sixNodeOneFaceCubicGcdFourLineToRootK
                (t • sixNodeOneFaceCubicGcdOppositeProbeDirection))))
    filter_upwards [hbridgeO] with t ht
    simpa only [twoFaceFourLineToRootAmplitude_smul_oppositeProbe,
      oneFaceFourLineToRootK_smul_oppositeProbe] using ht.1
  have hOUpper :
      (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
        gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
          henergy hfixed
          (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) =ᶠ[nhds 0]
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal lam base
        gamma pivot hlam hgp hbaseGamma hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) := by
    change
      (fun t : ℝ ↦ sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot
          (d.twoFaceRootAmplitudeChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
                (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)))) =ᶠ[nhds 0]
      (fun t : ℝ ↦ sixNodeOneFaceCurrentUpperMovingNormal
        lam base gamma pivot
          (d.oneFaceRootKChart
            hlam hgp hbaseGamma hsum hdet henergy hfixed
              (sixNodeOneFaceCubicGcdFourLineToRootK
                (t • sixNodeOneFaceCubicGcdOppositeProbeDirection))))
    filter_upwards [hbridgeO] with t ht
    simpa only [twoFaceFourLineToRootAmplitude_smul_oppositeProbe,
      oneFaceFourLineToRootK_smul_oppositeProbe] using ht.2
  constructor
  · constructor
    · rw [hPLower.iteratedDeriv_eq 2]
      exact hone.1.1
    · rw [hPUpper.iteratedDeriv_eq 2]
      exact hone.1.2
  · constructor
    · rw [hOLower.iteratedDeriv_eq 2]
      exact hone.2.1
    · rw [hOUpper.iteratedDeriv_eq 2]
      exact hone.2.2

namespace TwoFaceFourLineCurrentNormalCoefficientData

/-- Every concrete two-face coefficient matrix is invertible at the base. -/
theorem determinant_ne_zero_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂}
    {hlam : Function.Injective lam} {hgb : gamma ≠ beta}
    {hgp : gamma ≠ pivot} {hbp : beta ≠ pivot}
    {hbaseGamma : base gamma = 0} {hbaseBeta : base beta = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hKfac : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hK₀ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₀ ≠ 0)
    (hK₁ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₁ ≠ 0)
    (hK₂ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₂ ≠ 0)
    (hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0)
    (hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    coeff.determinant 0 ≠ 0 := by
  have hG : sixNodeCanonicalCubic lam base =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
    rw [← hPzero]
    exact d.positiveCubic_zero
  have hjets := d.twoFaceFourLine_probe_halfJets
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      henergyNext hfixed hself hPzero hKfac hrs hr₀r₁ hr₀r₂ hr₁r₂
        hGrho hGsigma
  apply coeff.determinant_ne_zero_of_probe_halfJets hdetNext henergyNext
  rw [hjets.1.1, hjets.1.2, hjets.2.1, hjets.2.2]
  exact sixNodePositiveCubicGcd_normalizedObstruction_determinant_ne_zero
    (sixNodeCanonicalCubic lam base)
    (sixNodeExplicitRecoveredQuadratic lam base)
    r₀ r₁ r₂ rho sigma
      (deriv (fun u ↦ d.root u 0) 0)
      (deriv (fun u ↦ d.root u 4) 0)
    hG hK₀ hK₁ hK₂ hGrho hGsigma hr₀r₁ hr₀r₂ hr₁r₂
      hrs.ne d.tied_firstJets.1 d.tied_firstJets.2.2.2.2.1

end TwoFaceFourLineCurrentNormalCoefficientData

end SixNodeCubicGcdSplitRootData

end

end ProofProject
