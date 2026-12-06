module

public import ProofProject.SixNodeTwoFaceLocalUniformActualPrimary
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoConcreteLocalContinuity

@[expose] public section


/-!
# Rank-two two-face local uniformity

The locally continuous paired raw colon on the rank-two factorization
stratum feeds the generic two-face uniform sampler.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

namespace SixNodePseudoOrbitFactorSequenceData

set_option maxHeartbeats 16000000

theorem exists_twoFaceRankTwo_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hcenterGamma : center gamma = 0)
    (hcenterBeta : center beta = 0)
    (hcenterRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < center i)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergy : threeStepWeightEnergy lam center ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam center)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam center) ≠ 0)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hfixed : sixNodeCanonicalCubic lam center *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam center))
    (hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam center)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam center)))) = 2) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (∀ i, 0 ≤ target i) →
          ((finiteMomentGram 3 lam target).det ≠ 0) →
          (threeStepWeightEnergy lam target ≠ 0) →
          ((finiteMomentGram 3 lam
              (threeStepWeightMap lam target)).det ≠ 0) →
          (threeStepWeightEnergy lam (threeStepWeightMap lam target) ≠ 0) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  obtain ⟨lowerA, lowerB, upperA, upperB,
      hlowerAContinuous, hlowerBContinuous,
      hupperAContinuous, hupperBContinuous,
      _hlowerZero, _hupperZero, hlowerFixed, hupperFixed, hcolons⟩ :=
    exists_sixNodeSignedEndpointRootIncrement_raw_colons_locallyContinuous_of_factorizationNormalRankTwo
      hord hgamma hbeta hgb hgp hbp horder hcenterGamma hcenterBeta
        hcenterRetained hdet henergy hdetNext henergyNext hcenterSum hfixed
          hNrank
  exact data.exists_twoFace_localUniform_actualPrimary_neighborhood_of_localColons
    hord hgamma hbeta hgb hgp hbp horder hcenterGamma hcenterBeta
      hcenterRetained hcenterSum hdet henergy hfixed
      lowerA lowerB upperA upperB hlowerAContinuous hlowerBContinuous
      hupperAContinuous hupperBContinuous hlowerFixed hupperFixed
      (hcolons.mono fun _ hp ↦ hp.1)
      (hcolons.mono fun _ hp ↦ hp.2)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
