module

public import ProofProject.SixNodeOneFaceQuadraticGcdNormalCrossingCharts
public import ProofProject.SixNodeOneFaceQuadraticGcdSplitDistinct
public import ProofProject.SixNodeOneFaceQuadraticGcdAllocation
public import ProofProject.SixNodeOneFaceNormalCrossingRegularSquare
public import ProofProject.SixNodeOneFaceEndpointTransverseProductCoprime
public import ProofProject.SixNodeOneFaceEndpointFixedForward

@[expose] public section


/-!
# One-face endpoint fixed-forward germs at a quadratic-gcd collision

The signed one-face normal-crossing charts replace the rank-two square used
on the coprime and linear-gcd strata. The existing reduced-colon promotion,
punctured quadratic-gcd allocation path, coefficient signs, and
fixed-multiplier barrier then apply unchanged.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 10000000

/-- Upper-deleted quadratic-gcd endpoint germ from explicit split-root
data. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_quadraticGcd_of_split
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hm : m < 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha)
    (split : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hPzero : sixNodeQuadraticGcdSameLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  have hbaseNonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hi : i = alpha
    · subst i
      rw [hbaseAlpha]
    · exact (hbaseRetained i hi).le
  obtain ⟨⟨lowerChart⟩, ⟨upperChart⟩⟩ :=
    split.nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_of_upperDeleted
      hr₀r₁ hr₀a hr₁a hord halpha hbaseNonneg hbaseAlpha hap hsum
        hdet henergy.ne' hdetNext henergyNext.ne' hfixed hPzero hQzero
        hK hrho hsigma hG hA hB hPA hQB hcoprime
  obtain ⟨square⟩ :=
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_normalCrossingCharts
      hord.injective hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hK hrs lowerChart upperChart
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_sixNodeOneFaceLowerResidual_reducedColon_of_upperDeleted_of_normalCrossing
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hsigma square lowerChart
  obtain ⟨p, hpzero, hpderiv, hpsnd, hpdata⟩ :=
    split.exists_sixNodeOneFaceQuadraticGcdEndpointCoprimePath
      hord.injective hbaseAlpha hap hbaseRetained hsum hdet henergy.ne'
        hdetNext hfixed hPzero hQzero hK hrs
  obtain ⟨hlowerCoefficient, hupperCoefficient⟩ :=
    sixNodeOneFace_upperDeleted_endpointCoefficientSigns_of_path
      hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hPsign hQsign hrho hK hrs hsigma p hpzero
          hpderiv hpsnd hpdata square hcolonAmp
            hcolonPrimary.continuousAt hcolon
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
        hdetNext henergyNext.ne' hK hrs
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
      hdetNext henergyNext.ne' hfixed hK hrs
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_reducedColon
      hbaseAlpha hap hsum hm square hlowerCurrent.continuousAt
        hupperCurrent.continuousAt hzero.1 hzero.2.1 hcolonAmp
          hcolonPrimary.continuousAt hcolon hlowerCoefficient
            hupperCoefficient

/-- Boundary nonnegativity determines the fixed-sheet signs of both
canonical cubics at a one-face point. -/
theorem sixNodeOneFace_canonicalFixedSheetCubicSigns
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeFixedSheetCubicSigns lam (sixNodeCanonicalCubic lam base) ∧
      SixNodeFixedSheetCubicSigns lam
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) := by
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hia : i = alpha
    · subst i
      rw [hbaseAlpha]
    · exact (hbaseRetained i hia).le
  obtain ⟨phaseP, hphaseP⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hord.injective hdet henergy.ne'
  obtain ⟨phaseQ, hphaseQ⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hord.injective hdetNext henergyNext.ne'
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) := by
    have hsign := phaseP.cubicSigns_of_nonnegative_fixedSheet
      hord (by simpa only [hphaseP.weight_eq] using hbaseNonnegative)
        (by simpa only [hphaseP.energy_eq] using henergy) henergy
          (by simpa only [hphaseP.cubic_eq] using hfixed)
    simpa only [hphaseP.cubic_eq] using hsign
  have hnextNonnegative : ∀ i,
      0 ≤ threeStepWeightMap lam base i :=
    fun i ↦ threeStepWeightMap_nonneg hbaseNonnegative i
  have hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) := by
    have hfixedSwap :
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) *
            sixNodeCanonicalCubic lam base =
          sixNodeNodalPolynomial lam +
            C (threeStepWeightEnergy lam base) := by
      rw [mul_comm]
      exact hfixed
    have hsign := phaseQ.cubicSigns_of_nonnegative_fixedSheet
      hord (by simpa only [hphaseQ.weight_eq] using hnextNonnegative)
        (by simpa only [hphaseQ.energy_eq] using henergyNext) henergy
          (by simpa only [hphaseQ.cubic_eq] using hfixedSwap)
    simpa only [hphaseQ.cubic_eq] using hsign
  exact ⟨hPsign, hQsign⟩

/-- Root-choice-free upper-deleted quadratic-gcd endpoint germ. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_quadraticGcd
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hm : m < 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeOneFace_canonicalFixedSheetCubicSigns hord hbaseAlpha
      hbaseRetained hdet henergy hdetNext henergyNext hfixed
  obtain ⟨r₀, r₁, a, b, split, hr₀r₁, hr₀a, hr₁a,
      hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_oneFaceQuadraticGcd_distinct
      hord hbaseAlpha hbaseRetained hdet henergy.ne' hfixed hG hA hB
        hPA hQB hcoprime
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_quadraticGcd_of_split
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hG hA hB hPA hQB
          hcoprime hrho hK hrs hsigma split hr₀r₁ hr₀a hr₁a
            hPzero hQzero

/-- Lower-deleted quadratic-gcd endpoint germ from explicit split-root
data. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_quadraticGcd_of_split
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hm : m < 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha)
    (split : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hPzero : sixNodeQuadraticGcdSameLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  have hbaseNonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hi : i = alpha
    · subst i
      rw [hbaseAlpha]
    · exact (hbaseRetained i hi).le
  obtain ⟨⟨lowerChart⟩, ⟨upperChart⟩⟩ :=
    split.nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_of_lowerDeleted
      hr₀r₁ hr₀a hr₁a hord halpha hbaseNonneg hbaseAlpha hap hsum
        hdet henergy.ne' hdetNext henergyNext.ne' hfixed hPzero hQzero
        hK hrho hsigma hG hA hB hPA hQB hcoprime
  obtain ⟨square⟩ :=
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_normalCrossingCharts
      hord.injective hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hK hrs lowerChart upperChart
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_sixNodeOneFaceUpperResidual_reducedColon_of_lowerDeleted_of_normalCrossing
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hrho square upperChart
  obtain ⟨p, hpzero, hpderiv, hpsnd, hpdata⟩ :=
    split.exists_sixNodeOneFaceQuadraticGcdEndpointCoprimePath
      hord.injective hbaseAlpha hap hbaseRetained hsum hdet henergy.ne'
        hdetNext hfixed hPzero hQzero hK hrs
  obtain ⟨hupperCoefficient, hlowerCoefficient⟩ :=
    sixNodeOneFace_lowerDeleted_endpointCoefficientSigns_of_path
      hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hPsign hQsign hsigma hK hrs hrho p hpzero
          hpderiv hpsnd hpdata square hcolonAmp
            hcolonPrimary.continuousAt hcolon
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
        hdetNext henergyNext.ne' hK hrs
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
      hdetNext henergyNext.ne' hfixed hK hrs
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_reflectedReducedColon
      hbaseAlpha hap hsum hm square hlowerCurrent.continuousAt
        hupperCurrent.continuousAt hzero.1 hzero.2.1 hcolonAmp
          hcolonPrimary.continuousAt hcolon hupperCoefficient
            hlowerCoefficient

/-- Root-choice-free lower-deleted quadratic-gcd endpoint germ. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_quadraticGcd
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hm : m < 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeOneFace_canonicalFixedSheetCubicSigns hord hbaseAlpha
      hbaseRetained hdet henergy hdetNext henergyNext hfixed
  obtain ⟨r₀, r₁, a, b, split, hr₀r₁, hr₀a, hr₁a,
      hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_oneFaceQuadraticGcd_distinct
      hord hbaseAlpha hbaseRetained hdet henergy.ne' hfixed hG hA hB
        hPA hQB hcoprime
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_quadraticGcd_of_split
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hG hA hB hPA hQB
          hcoprime hsigma hK hrs hrho split hr₀r₁ hr₀a hr₁a
            hPzero hQzero

end

end ProofProject
