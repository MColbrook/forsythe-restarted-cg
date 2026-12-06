module

public import ProofProject.SixNodeOneFaceLocalUniformActualPrimary
public import ProofProject.SixNodeOneFaceQuadraticGcdSplitDistinct

@[expose] public section


/-!
# Locally uniform quadratic-GCD one-face providers

The root-choice-free quadratic-GCD split supplies the two normal-crossing
charts.  Their local colons are promoted to a neighborhood-wide
actual-primary sampler by the common one-face adapter.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem
    exists_oneFaceLowerDeleted_quadraticGcd_localUniform_actualPrimary_neighborhood
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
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
    {G A B : Polynomial ℝ}
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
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
  have hbaseNonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hi : i = alpha
    · rw [hi, hbaseAlpha]
    · exact (hbaseRetained i hi).le
  obtain ⟨r₀, r₁, a, b, split, hr₀r₁, hr₀a, hr₁a,
      hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_oneFaceQuadraticGcd_distinct
      hord hbaseAlpha hbaseRetained hdet henergyPos.ne' hfixed
        hG hA hB hPA hQB hcoprime
  obtain ⟨⟨lowerChart⟩, ⟨upperChart⟩⟩ :=
    split.nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_of_lowerDeleted
      hr₀r₁ hr₀a hr₁a hord halpha hbaseNonneg hbaseAlpha hap
        hsum hdet henergyPos.ne' hdetNext henergyNext hfixed hPzero hQzero
          hK rfl hsigma hG hA hB hPA hQB hcoprime
  obtain ⟨lowerA, lowerB, hlowerAContinuous, hlowerBContinuous,
      _hlowerA₀, hlowerFixed, hlowerColon⟩ :=
    exists_sixNodeOneFaceLowerRootIncrement_amplitudeColon_locallyContinuous_of_normalCrossingChart
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
          hK horder hsigma lowerChart
  obtain ⟨upperA, upperB, hupperAContinuous, hupperBContinuous,
      _hupperA₀, hupperFixed, hupperColon⟩ :=
    exists_sixNodeOneFaceUpperRootGapNormalizedIncrement_colon_continuousAt_of_normalCrossingChart
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha hsum
        hdet henergyPos.ne' hdetNext henergyNext hfixed hP hK horder
          hsigma upperChart
  exact data.exists_oneFaceLowerDeleted_localUniform_actualPrimary_neighborhood_of_localColons
    hord halpha hap hbaseAlpha hsum hdet henergyPos hdetNext henergyNext
      hP hK horder hsigma lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hlowerFixed hupperFixed hlowerColon hupperColon

theorem
    exists_oneFaceUpperDeleted_quadraticGcd_localUniform_actualPrimary_neighborhood
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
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
    {G A B : Polynomial ℝ}
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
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
  have hbaseNonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hi : i = alpha
    · rw [hi, hbaseAlpha]
    · exact (hbaseRetained i hi).le
  obtain ⟨r₀, r₁, a, b, split, hr₀r₁, hr₀a, hr₁a,
      hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_oneFaceQuadraticGcd_distinct
      hord hbaseAlpha hbaseRetained hdet henergyPos.ne' hfixed
        hG hA hB hPA hQB hcoprime
  obtain ⟨⟨lowerChart⟩, ⟨upperChart⟩⟩ :=
    split.nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_of_upperDeleted
      hr₀r₁ hr₀a hr₁a hord halpha hbaseNonneg hbaseAlpha hap
        hsum hdet henergyPos.ne' hdetNext henergyNext hfixed hPzero hQzero
          hK hrho rfl hG hA hB hPA hQB hcoprime
  obtain ⟨lowerA, lowerB, hlowerAContinuous, hlowerBContinuous,
      _hlowerA₀, hlowerFixed, hlowerColon⟩ :=
    exists_sixNodeOneFaceLowerRootGapNormalizedIncrement_colon_continuousAt_of_normalCrossingChart
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha hsum
        hdet henergyPos.ne' hdetNext henergyNext hfixed hP hK horder
          hrho lowerChart
  obtain ⟨upperA, upperB, hupperAContinuous, hupperBContinuous,
      _hupperA₀, hupperFixed, hupperColon⟩ :=
    exists_sixNodeOneFaceUpperRootIncrement_amplitudeColon_locallyContinuous_of_normalCrossingChart
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
          hK horder hrho upperChart
  exact data.exists_oneFaceUpperDeleted_localUniform_actualPrimary_neighborhood_of_localColons
    hord halpha hap hbaseAlpha hsum hdet henergyPos hdetNext henergyNext
      hP hK horder hrho lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hlowerFixed hupperFixed hlowerColon hupperColon

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
