module

public import ProofProject.SixNodeOneFaceLocalUniformActualPrimary
public import ProofProject.SixNodeOneFaceSelfDualActualPrimaryColon

@[expose] public section


/-!
# Locally uniform self-dual one-face actual-primary providers

The self-dual cubic-gcd construction supplies locally continuous colons in
the signed one-face chart.  The common one-face adapter promotes them to a
single ambient weight neighbourhood and a subsequence-independent bound.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem
    exists_oneFaceLowerDeleted_selfDual_localUniform_actualPrimary_neighborhood
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ r₀ r₁ r₂ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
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
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  obtain ⟨lowerA, lowerB, upperA, upperB,
      hlowerAContinuous, hlowerBContinuous,
      hupperAContinuous, hupperBContinuous,
      _hlowerA₀, _hupperA₀, hlowerFixed, hupperFixed,
      hlowerColon, hupperColon⟩ :=
    d.exists_oneFaceLowerDeletedActualPrimaryLocalColons_of_selfDualCubicGcd
      hdivision hord halpha hap hbaseAlpha hbaseRetained hsum hdet
        henergyPos hdetNext henergyNext hfixed hP hK horder hsigma hPzero
          hself hr₀r₁ hr₀r₂ hr₁r₂
  exact data.exists_oneFaceLowerDeleted_localUniform_actualPrimary_neighborhood_of_localColons
    hord halpha hap hbaseAlpha hsum hdet henergyPos hdetNext henergyNext
      hP hK horder hsigma lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hlowerFixed hupperFixed hlowerColon hupperColon

theorem
    exists_oneFaceUpperDeleted_selfDual_localUniform_actualPrimary_neighborhood
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ r₀ r₁ r₂ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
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
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  obtain ⟨lowerA, lowerB, upperA, upperB,
      hlowerAContinuous, hlowerBContinuous,
      hupperAContinuous, hupperBContinuous,
      _hlowerA₀, _hupperA₀, hlowerFixed, hupperFixed,
      hlowerColon, hupperColon⟩ :=
    d.exists_oneFaceUpperDeletedActualPrimaryLocalColons_of_selfDualCubicGcd
      hdivision hord halpha hap hbaseAlpha hbaseRetained hsum hdet
        henergyPos hdetNext henergyNext hfixed hP hK horder hrho hPzero
          hself hr₀r₁ hr₀r₂ hr₁r₂
  exact data.exists_oneFaceUpperDeleted_localUniform_actualPrimary_neighborhood_of_localColons
    hord halpha hap hbaseAlpha hsum hdet henergyPos hdetNext henergyNext
      hP hK horder hrho lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hlowerFixed hupperFixed hlowerColon hupperColon

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
