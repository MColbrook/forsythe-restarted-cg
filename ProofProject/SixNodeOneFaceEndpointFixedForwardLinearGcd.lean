module

public import ProofProject.SixNodeOneFaceLinearGcdAllocation
public import ProofProject.SixNodeOneFaceEndpointFixedForward
public import ProofProject.SixNodeOneFaceEndpointReducedColon
public import ProofProject.SixNodeOneFaceRankTwoProvider
public import ProofProject.SixNodeOneFaceRankTwoRegularSquare
public import ProofProject.SixNodePositiveLinearGcdFixedForward

@[expose] public section


/-!
# One-face endpoint fixed-forward germs at a linear-gcd collision

The reduced-colon and pair-square constructions remain valid at a simple
common cubic factor. The punctured coprime path in `SixNodeOneFaceLinearGcdAllocation`
allows the same coefficient argument as in the coprime boundary case.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 9000000

/-- Upper-deleted linear-gcd endpoint germ from an explicit split witness. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_linearGcd_of_split
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {G A B : Polynomial ℝ} {r a₀ a₁ b₀ b₁ : ℝ}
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
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha)
    (split : SixNodeLinearGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r a₀ a₁ b₀ b₁)
    (hPzero : sixNodeLinearGcdLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_linearGcd
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hG hA hB hPA hQB hcoprime
  obtain ⟨square⟩ :=
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_linearGcd
      hord.injective hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hK hrs hG hA hB hPA hQB hcoprime
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_sixNodeOneFaceLowerResidual_reducedColon_of_upperDeleted
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hsigma rankTwo square
  obtain ⟨p, hpzero, hpderiv, hpsnd, hpdata⟩ :=
    split.exists_sixNodeOneFaceLinearGcdEndpointCoprimePath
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

/-- Sign upper-deleted linear-gcd endpoint germ. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_linearGcd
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
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨r, a₀, a₁, b₀, b₁, split, hPzero, hQzero⟩ :=
    exists_sixNodeLinearGcdSplitRootData_of_fixedSheetLinearGcd
      hord henergy hPsign hQsign hfixed hG hA hB hPA hQB hcoprime
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_linearGcd_of_split
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hG hA hB hPA hQB
          hcoprime hrho hK hrs hsigma split hPzero hQzero

/-- Boundary nonnegativity supplies the fixed-sheet sign data used by the
upper-deleted linear-gcd construction. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_linearGcd_canonical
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
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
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
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_linearGcd
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hG hA hB hPA hQB
          hcoprime hrho hK hrs hsigma

/-- Lower-deleted linear-gcd endpoint germ from an explicit split witness. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_linearGcd_of_split
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {G A B : Polynomial ℝ} {r a₀ a₁ b₀ b₁ : ℝ}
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
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha)
    (split : SixNodeLinearGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r a₀ a₁ b₀ b₁)
    (hPzero : sixNodeLinearGcdLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_linearGcd
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hG hA hB hPA hQB hcoprime
  obtain ⟨square⟩ :=
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_linearGcd
      hord.injective hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hK hrs hG hA hB hPA hQB hcoprime
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_sixNodeOneFaceUpperResidual_reducedColon_of_lowerDeleted
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hrho rankTwo square
  obtain ⟨p, hpzero, hpderiv, hpsnd, hpdata⟩ :=
    split.exists_sixNodeOneFaceLinearGcdEndpointCoprimePath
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

/-- Sign lower-deleted linear-gcd endpoint germ. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_linearGcd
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
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨r, a₀, a₁, b₀, b₁, split, hPzero, hQzero⟩ :=
    exists_sixNodeLinearGcdSplitRootData_of_fixedSheetLinearGcd
      hord henergy hPsign hQsign hfixed hG hA hB hPA hQB hcoprime
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_linearGcd_of_split
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hG hA hB hPA hQB
          hcoprime hsigma hK hrs hrho split hPzero hQzero

/-- Boundary nonnegativity supplies the fixed-sheet sign data used by the
lower-deleted linear-gcd construction. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_linearGcd_canonical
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
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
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
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_linearGcd
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hG hA hB hPA hQB
          hcoprime hsigma hK hrs hrho

end

end ProofProject
