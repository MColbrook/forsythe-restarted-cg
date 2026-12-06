module

public import ProofProject.SixNodePositiveSelfDualActualPrimarySquare
public import ProofProject.SixNodePositiveSelfDualCubicGcdDeterminantProvider

@[expose] public section


/-!
# Locally continuous actual-primary colons at a positive self-dual point

The four-line square for the normalized root remainder is changed from the
complete-intersection generators to the two current moving normals.
The positive four-line probability chart is a local diffeomorphism, so the
result transports back to the probability tangent chart. Finally the
nonvanishing opposite root-gap factor is absorbed into the transverse
coefficient.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- A nonsingular four-line current-normal generator change turns the
self-dual ordinary square into the two actual-primary colons. -/
theorem exists_positiveActualPrimaryLocalColons_of_selfDualCubicGcd
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma ≠ 0)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (coeff : d.PositiveFourLineCurrentNormalCoefficientData
      lam base hord.injective hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    ∃ lowerA lowerB upperA upperB : SixNodeProbabilityTangent → ℝ,
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        ContinuousAt lowerA p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        ContinuousAt lowerB p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        ContinuousAt upperA p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        ContinuousAt upperB p) ∧
      lowerA 0 =
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base 0 ∧
      upperA 0 =
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base 0 ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentCurrentLowerNormal lam base p = 0 →
        sixNodePositiveTangentCurrentUpperNormal lam base p = 0 →
        lowerA p =
          sixNodePositiveTangentLowerRootRegularizedPrincipal lam base p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentCurrentUpperNormal lam base p = 0 →
        sixNodePositiveTangentCurrentLowerNormal lam base p = 0 →
        upperA p =
          sixNodePositiveTangentUpperRootRegularizedPrincipal lam base p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p =
          sixNodePositiveTangentCurrentLowerNormal lam base p * lowerA p +
            sixNodeUpperRootGapWeight lam
                (sixNodePositiveTangentCurrentUpperRoot lam base p) *
              sixNodePositiveTangentCurrentUpperNormal lam base p ^ 2 *
                lowerB p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p =
          sixNodePositiveTangentCurrentUpperNormal lam base p * upperA p +
            sixNodeLowerRootGapWeight lam
                (sixNodePositiveTangentCurrentLowerRoot lam base p) *
              sixNodePositiveTangentCurrentLowerNormal lam base p ^ 2 *
                upperB p) := by
  obtain ⟨hlowerSquare, hupperSquare⟩ :=
    d.exists_positiveFourLineActualPrimary_pair_sq_decompositions
      hord.injective hbasePos hbaseSum hbaseFixed hPzero hself hdet henergy
        hdetNext henergyNext hK hrs hlowerGap hupperGap
  obtain ⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerDecomp⟩ := hlowerSquare
  obtain ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperDecomp⟩ := hupperSquare
  let change := coeff.generatorChange hcoeff
  let z : SixNodeCubicGcdFourLineSource → ℝ :=
    d.positiveFourLineCurrentLowerNormal
      lam base hord.injective hbasePos hbaseSum hbaseFixed
  let s : SixNodeCubicGcdFourLineSource → ℝ :=
    d.positiveFourLineCurrentUpperNormal
      lam base hord.injective hbasePos hbaseSum hbaseFixed
  let lowerZ2 : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryLower x ^ 2 * lowerQuad x +
      change.primaryLower x * change.oppositeLower x * lowerCross x +
      change.oppositeLower x ^ 2 * lowerOpposite x
  let lowerZS : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryLower x * change.primaryUpper x * lowerQuad x +
      (change.primaryLower x * change.oppositeUpper x +
        change.primaryUpper x * change.oppositeLower x) * lowerCross x +
      2 * change.oppositeLower x * change.oppositeUpper x * lowerOpposite x
  let lowerS2 : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryUpper x ^ 2 * lowerQuad x +
      change.primaryUpper x * change.oppositeUpper x * lowerCross x +
      change.oppositeUpper x ^ 2 * lowerOpposite x
  let upperZ2 : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryLower x ^ 2 * upperQuad x +
      change.primaryLower x * change.oppositeLower x * upperCross x +
      change.oppositeLower x ^ 2 * upperOpposite x
  let upperZS : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryLower x * change.primaryUpper x * upperQuad x +
      (change.primaryLower x * change.oppositeUpper x +
        change.primaryUpper x * change.oppositeLower x) * upperCross x +
      2 * change.oppositeLower x * change.oppositeUpper x * upperOpposite x
  let upperS2 : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryUpper x ^ 2 * upperQuad x +
      change.primaryUpper x * change.oppositeUpper x * upperCross x +
      change.oppositeUpper x ^ 2 * upperOpposite x
  have hpL : ContDiffAt ℝ 0 change.primaryLower 0 := by
    simpa only [change] using
      coeff.generatorChange_primaryLower_contDiffAt_zero hcoeff
  have hpU : ContDiffAt ℝ 0 change.primaryUpper 0 := by
    simpa only [change] using
      coeff.generatorChange_primaryUpper_contDiffAt_zero hcoeff
  have hoL : ContDiffAt ℝ 0 change.oppositeLower 0 := by
    simpa only [change] using
      coeff.generatorChange_oppositeLower_contDiffAt_zero hcoeff
  have hoU : ContDiffAt ℝ 0 change.oppositeUpper 0 := by
    simpa only [change] using
      coeff.generatorChange_oppositeUpper_contDiffAt_zero hcoeff
  have hlowerZ2 : ContDiffAt ℝ 0 lowerZ2 0 := by
    dsimp only [lowerZ2]
    fun_prop
  have hlowerZS : ContDiffAt ℝ 0 lowerZS 0 := by
    dsimp only [lowerZS]
    fun_prop
  have hlowerS2 : ContDiffAt ℝ 0 lowerS2 0 := by
    dsimp only [lowerS2]
    fun_prop
  have hupperZ2 : ContDiffAt ℝ 0 upperZ2 0 := by
    dsimp only [upperZ2]
    fun_prop
  have hupperZS : ContDiffAt ℝ 0 upperZS 0 := by
    dsimp only [upperZS]
    fun_prop
  have hupperS2 : ContDiffAt ℝ 0 upperS2 0 := by
    dsimp only [upperS2]
    fun_prop
  have hlowerIntrinsic : ∀ᶠ x in nhds 0,
      d.positiveFourLineLowerActualPrimaryRemainder
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        z x ^ 2 * lowerZ2 x + z x * s x * lowerZS x +
          s x ^ 2 * lowerS2 x := by
    filter_upwards [hlowerDecomp, change.primary_eq,
      change.opposite_eq] with x hx hp ho
    rw [hp, ho] at hx
    rw [hx]
    dsimp only [z, s, lowerZ2, lowerZS, lowerS2]
    ring
  have hupperIntrinsic : ∀ᶠ x in nhds 0,
      d.positiveFourLineUpperActualPrimaryRemainder
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        z x ^ 2 * upperZ2 x + z x * s x * upperZS x +
          s x ^ 2 * upperS2 x := by
    filter_upwards [hupperDecomp, change.primary_eq,
      change.opposite_eq] with x hx hp ho
    rw [hp, ho] at hx
    rw [hx]
    dsimp only [z, s, upperZ2, upperZS, upperS2]
    ring
  let phi : SixNodeCubicGcdFourLineSource → SixNodeProbabilityTangent :=
    fun x ↦ d.positiveRootKProbabilityTangentChart
      hord.injective hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x)
  have hphi : ContDiffAt ℝ 1 phi 0 := by
    have hinner : ContDiffAt ℝ 1 sixNodeCubicGcdFourLineToRootK 0 :=
      (contDiff_sixNodeCubicGcdFourLineToRootK 1).contDiffAt
    have houter : ContDiffAt ℝ 1
        (d.positiveRootKProbabilityTangentChart
          hord.injective hbasePos hbaseSum hbaseFixed)
        (sixNodeCubicGcdFourLineToRootK 0) := by
      rw [sixNodeCubicGcdFourLineToRootK_zero]
      exact (d.positiveRootKProbabilityTangentChart_contDiffAt_twelve
        hord.injective hbasePos hbaseSum hbaseFixed).of_le (by norm_num)
    simpa only [phi, Function.comp_def] using houter.comp 0 hinner
  have hphi0 : phi 0 = 0 := by simp [phi]
  let phiEquiv : SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeProbabilityTangent :=
    d.positiveFourLineProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hord.injective hbasePos hbaseSum hbaseFixed
  have hphiDeriv : HasFDerivAt phi
      (phiEquiv : SixNodeCubicGcdFourLineSource →L[ℝ]
        SixNodeProbabilityTangent) 0 := by
    simpa only [phi, phiEquiv] using
      d.hasFDerivAt_positiveFourLineProbabilityTangentChart_equiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hord.injective hbasePos hbaseSum hbaseFixed
  have horder : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let psi : SixNodeProbabilityTangent → SixNodeCubicGcdFourLineSource :=
    hphi.localInverse hphiDeriv horder
  have hpsi0 : psi 0 = 0 := by
    have himage := hphi.localInverse_apply_image hphiDeriv horder
    simpa only [psi, hphi0] using himage
  have hpsi : ContDiffAt ℝ 1 psi 0 := by
    have hinv := hphi.to_localInverse hphiDeriv horder
    simpa only [psi, hphi0] using hinv
  have hpsiT : Tendsto psi (nhds 0) (nhds 0) := by
    simpa only [hpsi0] using hpsi.continuousAt.tendsto
  have hright : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      phi (psi p) = p := by
    have hstrict := hphi.hasStrictFDerivAt' hphiDeriv horder
    simpa only [psi, ContDiffAt.localInverse, hphi0] using
      hstrict.eventually_right_inverse
  let zT := sixNodePositiveTangentCurrentLowerNormal lam base
  let sT := sixNodePositiveTangentCurrentUpperNormal lam base
  let lowerL := sixNodePositiveTangentLowerRootRegularizedPrincipal lam base
  let upperL := sixNodePositiveTangentUpperRootRegularizedPrincipal lam base
  let lowerGap : SixNodeProbabilityTangent → ℝ := fun p ↦
    sixNodeLowerRootGapWeight lam
      (sixNodePositiveTangentCurrentLowerRoot lam base p)
  let upperGap : SixNodeProbabilityTangent → ℝ := fun p ↦
    sixNodeUpperRootGapWeight lam
      (sixNodePositiveTangentCurrentUpperRoot lam base p)
  obtain ⟨hrho, hsigma, _hDeltaL, _hDeltaU, _hqL, _hqU, hLL, hLU⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hord.injective hdet henergy hdetNext henergyNext hbaseFixed hK hrs
        hlowerGap hupperGap
  obtain ⟨hzT, hsT⟩ := contDiffAt_sixNodePositiveTangentCurrentNormals
    hord.injective hbasePos hbaseFixed hK hrs
  have hlowerGapSmooth : ContDiffAt ℝ 0 lowerGap 0 := by
    dsimp only [lowerGap, sixNodeLowerRootGapWeight]
    exact ((hrho.of_le (by simp)).sub contDiffAt_const).mul
      (contDiffAt_const.sub (hrho.of_le (by simp)))
  have hupperGapSmooth : ContDiffAt ℝ 0 upperGap 0 := by
    dsimp only [upperGap, sixNodeUpperRootGapWeight]
    exact ((hsigma.of_le (by simp)).sub contDiffAt_const).mul
      (contDiffAt_const.sub (hsigma.of_le (by simp)))
  obtain ⟨hrho0, hsigma0⟩ := positiveTangent_currentRoots_origin_eq hK hrs
  have hlowerGap0 : lowerGap 0 ≠ 0 := by
    change sixNodeLowerRootGapWeight lam
      (sixNodePositiveTangentCurrentLowerRoot lam base 0) ≠ 0
    rw [hrho0]
    exact hlowerGap
  have hupperGap0 : upperGap 0 ≠ 0 := by
    change sixNodeUpperRootGapWeight lam
      (sixNodePositiveTangentCurrentUpperRoot lam base 0) ≠ 0
    rw [hsigma0]
    exact hupperGap
  let lowerA : SixNodeProbabilityTangent → ℝ := fun p ↦
    lowerL p + zT p * lowerZ2 (psi p) + sT p * lowerZS (psi p)
  let lowerB : SixNodeProbabilityTangent → ℝ := fun p ↦
    lowerS2 (psi p) / upperGap p
  let upperA : SixNodeProbabilityTangent → ℝ := fun p ↦
    upperL p + sT p * upperS2 (psi p) + zT p * upperZS (psi p)
  let upperB : SixNodeProbabilityTangent → ℝ := fun p ↦
    upperZ2 (psi p) / lowerGap p
  have hlowerZ2Comp : ContDiffAt ℝ 0 (lowerZ2 ∘ psi) 0 := by
    have hout : ContDiffAt ℝ 0 lowerZ2 (psi 0) := by
      simpa only [hpsi0] using hlowerZ2
    exact hout.comp 0 (hpsi.of_le (by norm_num))
  have hlowerZSComp : ContDiffAt ℝ 0 (lowerZS ∘ psi) 0 := by
    have hout : ContDiffAt ℝ 0 lowerZS (psi 0) := by
      simpa only [hpsi0] using hlowerZS
    exact hout.comp 0 (hpsi.of_le (by norm_num))
  have hlowerS2Comp : ContDiffAt ℝ 0 (lowerS2 ∘ psi) 0 := by
    have hout : ContDiffAt ℝ 0 lowerS2 (psi 0) := by
      simpa only [hpsi0] using hlowerS2
    exact hout.comp 0 (hpsi.of_le (by norm_num))
  have hupperZ2Comp : ContDiffAt ℝ 0 (upperZ2 ∘ psi) 0 := by
    have hout : ContDiffAt ℝ 0 upperZ2 (psi 0) := by
      simpa only [hpsi0] using hupperZ2
    exact hout.comp 0 (hpsi.of_le (by norm_num))
  have hupperZSComp : ContDiffAt ℝ 0 (upperZS ∘ psi) 0 := by
    have hout : ContDiffAt ℝ 0 upperZS (psi 0) := by
      simpa only [hpsi0] using hupperZS
    exact hout.comp 0 (hpsi.of_le (by norm_num))
  have hupperS2Comp : ContDiffAt ℝ 0 (upperS2 ∘ psi) 0 := by
    have hout : ContDiffAt ℝ 0 upperS2 (psi 0) := by
      simpa only [hpsi0] using hupperS2
    exact hout.comp 0 (hpsi.of_le (by norm_num))
  have hlowerA : ContDiffAt ℝ 0 lowerA 0 := by
    dsimp only [lowerA, Function.comp_apply] at *
    exact ((hLL.of_le (by norm_num)).add
      ((hzT.of_le (by norm_num)).mul hlowerZ2Comp)).add
        ((hsT.of_le (by norm_num)).mul hlowerZSComp)
  have hlowerB : ContDiffAt ℝ 0 lowerB 0 := by
    dsimp only [lowerB, Function.comp_apply] at *
    exact hlowerS2Comp.div hupperGapSmooth hupperGap0
  have hupperA : ContDiffAt ℝ 0 upperA 0 := by
    dsimp only [upperA, Function.comp_apply] at *
    exact ((hLU.of_le (by norm_num)).add
      ((hsT.of_le (by norm_num)).mul hupperS2Comp)).add
        ((hzT.of_le (by norm_num)).mul hupperZSComp)
  have hupperB : ContDiffAt ℝ 0 upperB 0 := by
    dsimp only [upperB, Function.comp_apply] at *
    exact hupperZ2Comp.div hlowerGapSmooth hlowerGap0
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates
      hord.injective hbasePos hbaseFixed).2.2
  have hnormalCoeff : sixNodeExplicitFactorNormalCoefficients lam base = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  have hzT0 : zT 0 = 0 := by
    simp [zT, sixNodePositiveTangentCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hsT0 : sT 0 = 0 := by
    simp [sT, sixNodePositiveTangentCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  have hlowerA0 : lowerA 0 = lowerL 0 := by
    simp [lowerA, hzT0, hsT0]
  have hupperA0 : upperA 0 = upperL 0 := by
    simp [upperA, hzT0, hsT0]
  have hlowerGapNe : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      lowerGap p ≠ 0 := hlowerGapSmooth.continuousAt
        (eventually_ne_nhds hlowerGap0)
  have hupperGapNe : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      upperGap p ≠ 0 := hupperGapSmooth.continuousAt
        (eventually_ne_nhds hupperGap0)
  have hlowerColon : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p =
        zT p * lowerA p + upperGap p * sT p ^ 2 * lowerB p := by
    have hpull := hpsiT.eventually hlowerIntrinsic
    filter_upwards [hpull, hright, hupperGapNe] with p hp hrightp hgap
    change
      sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base
            (phi (psi p)) -
          sixNodePositiveTangentCurrentLowerNormal lam base (phi (psi p)) *
            sixNodePositiveTangentLowerRootRegularizedPrincipal lam base
              (phi (psi p)) = _ at hp
    rw [hrightp] at hp
    have hzPull : z (psi p) = zT p := by
      change sixNodePositiveTangentCurrentLowerNormal lam base
          (phi (psi p)) =
        sixNodePositiveTangentCurrentLowerNormal lam base p
      rw [hrightp]
    have hsPull : s (psi p) = sT p := by
      change sixNodePositiveTangentCurrentUpperNormal lam base
          (phi (psi p)) =
        sixNodePositiveTangentCurrentUpperNormal lam base p
      rw [hrightp]
    rw [hzPull, hsPull] at hp
    change sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p =
      zT p * lowerA p + upperGap p * sT p ^ 2 * lowerB p
    rw [show sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p =
        zT p * lowerL p +
          (zT p ^ 2 * lowerZ2 (psi p) +
            zT p * sT p * lowerZS (psi p) +
            sT p ^ 2 * lowerS2 (psi p)) by
      linear_combination hp]
    dsimp only [lowerA, lowerB]
    field_simp [hgap]
    ring
  have hupperColon : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p =
        sT p * upperA p + lowerGap p * zT p ^ 2 * upperB p := by
    have hpull := hpsiT.eventually hupperIntrinsic
    filter_upwards [hpull, hright, hlowerGapNe] with p hp hrightp hgap
    change
      sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base
            (phi (psi p)) -
          sixNodePositiveTangentCurrentUpperNormal lam base (phi (psi p)) *
            sixNodePositiveTangentUpperRootRegularizedPrincipal lam base
              (phi (psi p)) = _ at hp
    rw [hrightp] at hp
    have hzPull : z (psi p) = zT p := by
      change sixNodePositiveTangentCurrentLowerNormal lam base
          (phi (psi p)) =
        sixNodePositiveTangentCurrentLowerNormal lam base p
      rw [hrightp]
    have hsPull : s (psi p) = sT p := by
      change sixNodePositiveTangentCurrentUpperNormal lam base
          (phi (psi p)) =
        sixNodePositiveTangentCurrentUpperNormal lam base p
      rw [hrightp]
    rw [hzPull, hsPull] at hp
    change sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p =
      sT p * upperA p + lowerGap p * zT p ^ 2 * upperB p
    rw [show sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p =
        sT p * upperL p +
          (zT p ^ 2 * upperZ2 (psi p) +
            zT p * sT p * upperZS (psi p) +
            sT p ^ 2 * upperS2 (psi p)) by
      linear_combination hp]
    dsimp only [upperA, upperB]
    field_simp [hgap]
    ring
  refine ⟨lowerA, lowerB, upperA, upperB, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact (hlowerA.eventually (by norm_num)).mono fun _ hp ↦ hp.continuousAt
  · exact (hlowerB.eventually (by norm_num)).mono fun _ hp ↦ hp.continuousAt
  · exact (hupperA.eventually (by norm_num)).mono fun _ hp ↦ hp.continuousAt
  · exact (hupperB.eventually (by norm_num)).mono fun _ hp ↦ hp.continuousAt
  · simpa only [lowerL] using hlowerA0
  · simpa only [upperL] using hupperA0
  · filter_upwards [] with p hzP hsP
    simp [lowerA, lowerL, zT, sT, hzP, hsP]
  · filter_upwards [] with p hsP hzP
    simp [upperA, upperL, zT, sT, hzP, hsP]
  · simpa only [zT, sT, upperGap] using hlowerColon
  · simpa only [zT, sT, lowerGap] using hupperColon

/-- The concrete positive self-dual determinant calculation discharges the
only generator-change input of the local-colon theorem. -/
theorem exists_positiveActualPrimaryLocalColons_of_selfDualCubicGcd_actual
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma ≠ 0)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    ∃ lowerA lowerB upperA upperB : SixNodeProbabilityTangent → ℝ,
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt lowerA p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt lowerB p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt upperA p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt upperB p) ∧
      lowerA 0 = sixNodePositiveTangentLowerRootRegularizedPrincipal lam base 0 ∧
      upperA 0 = sixNodePositiveTangentUpperRootRegularizedPrincipal lam base 0 ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentCurrentLowerNormal lam base p = 0 →
        sixNodePositiveTangentCurrentUpperNormal lam base p = 0 →
        lowerA p =
          sixNodePositiveTangentLowerRootRegularizedPrincipal lam base p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentCurrentUpperNormal lam base p = 0 →
        sixNodePositiveTangentCurrentLowerNormal lam base p = 0 →
        upperA p =
          sixNodePositiveTangentUpperRootRegularizedPrincipal lam base p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p =
          sixNodePositiveTangentCurrentLowerNormal lam base p * lowerA p +
            sixNodeUpperRootGapWeight lam
                (sixNodePositiveTangentCurrentUpperRoot lam base p) *
              sixNodePositiveTangentCurrentUpperNormal lam base p ^ 2 * lowerB p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p =
          sixNodePositiveTangentCurrentUpperNormal lam base p * upperA p +
            sixNodeLowerRootGapWeight lam
                (sixNodePositiveTangentCurrentLowerRoot lam base p) *
              sixNodePositiveTangentCurrentLowerNormal lam base p ^ 2 * upperB p) := by
  obtain ⟨coeff, hcoeff⟩ :=
    sixNodePositiveSelfDualCubicGcdCoefficientDeterminantProvider_actual
      hord hbasePos hbaseSum hbaseFixed hself hK hrs d
        hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  exact d.exists_positiveActualPrimaryLocalColons_of_selfDualCubicGcd
    hord hbasePos hbaseSum hbaseFixed hself hdet henergy hdetNext
      henergyNext hK hrs hlowerGap hupperGap hr₀r₁ hr₀r₂ hr₁r₂
        hPzero coeff hcoeff

end SixNodeCubicGcdSplitRootData

end

end ProofProject
