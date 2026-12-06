module

public import ProofProject.SixNodeOneFaceEndpointTransverseProductCoprime
public import ProofProject.SixNodeOneFaceEndpointFixedForward
public import ProofProject.SixNodeOneFaceEndpointReducedColon
public import ProofProject.SixNodeOneFaceRankTwoProvider

@[expose] public section


/-!
# Coprime one-face endpoint fixed-forward germ

This is the composition layer for an upper deleted recovered root. It
constructs the rank-two moving-normal square and its reduced lower colon,
uses the endpoint continuation of transverse product identities to prove the two missing base
coefficient signs, and feeds those signs to the fixed-multiplier barrier.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 8000000

/-- A coprime fixed pair with its upper recovered root at the unique deleted
node has a fixed-multiplier one-face germ. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_coprime
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_coprime
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hcoprime
  obtain ⟨square⟩ :=
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_coprime
      hord.injective hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hK hrs hcoprime
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_sixNodeOneFaceLowerResidual_reducedColon_of_upperDeleted
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hsigma rankTwo square
  obtain ⟨hlowerCoefficient, hupperCoefficient⟩ :=
    sixNodeOneFace_upperDeleted_coprime_endpointCoefficientSigns
      hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hPsign hQsign hcoprime hrho hK hrs hsigma
          square hcolonAmp hcolonPrimary.continuousAt hcolon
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

/-- Boundary nonnegativity derives the fixed-sheet cubic signs required by
the explicit coprime endpoint construction. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_coprime_canonical
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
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
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_coprime
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hcoprime hrho hK hrs
          hsigma

/-- Reflected coprime construction when the lower recovered root is the
deleted endpoint. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_coprime
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_coprime
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hcoprime
  obtain ⟨square⟩ :=
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_coprime
      hord.injective hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hK hrs hcoprime
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_sixNodeOneFaceUpperResidual_reducedColon_of_lowerDeleted
      hord.injective hap hbaseAlpha hsum hdet henergy.ne' hdetNext
        henergyNext.ne' hfixed hK hrs hrho rankTwo square
  obtain ⟨hupperCoefficient, hlowerCoefficient⟩ :=
    sixNodeOneFace_lowerDeleted_coprime_endpointCoefficientSigns
      hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hPsign hQsign hcoprime hsigma hK hrs hrho
          square hcolonAmp hcolonPrimary.continuousAt hcolon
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

/-- Canonical boundary form of the reflected coprime construction. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_coprime_canonical
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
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
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_coprime
      hord halpha hbaseAlpha hap hbaseRetained hsum hm hdet henergy
        hdetNext henergyNext hfixed hPsign hQsign hcoprime hsigma hK hrs
          hrho

end

end ProofProject
