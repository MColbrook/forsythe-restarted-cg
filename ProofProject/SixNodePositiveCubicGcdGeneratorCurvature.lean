module

public import ProofProject.SixNodePositiveCubicGcdGeneratorChange
public import ProofProject.SixNodePositiveCubicGcdCurvatureTransport

@[expose] public section


/-!
# Curvature positivity for the four-line current-normal generator change

Once the coefficient matrix from the two complete-intersection generators
to the current moving normals is invertible, its inverse transports
any continuous four-line square to a continuous pair square in the affine
probability tangent. The collision curvature theorem then forces the two
opposite coefficients of the transported square to be positive.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeCubicGcdSplitRootData
namespace PositiveFourLineCurrentNormalCoefficientData

variable {r₀ r₁ r₂ : ℝ}

/-- Invertibility of the four-line current-normal coefficient matrix makes
the inverse generator change satisfy the exact curvature-sign interface
used by the positive self-dual fixed-forward closure. -/
theorem generatorChange_hasPositiveOppositeCoefficients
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hord.injective hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    (coeff.generatorChange hcoeff).HasPositiveOppositeCoefficients := by
  let change := coeff.generatorChange hcoeff
  have hPdiag : d.diagonalLeftCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.diagonalLeftCubic_eq_positiveCubic]
    change d.positiveCubic 0 = _
    exact hPzero
  have hQdiag : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.diagonalRightCubic_zero, hself]
    rw [d.positiveCubic_zero] at hPzero
    exact hPzero
  intro lowerQuad lowerCross lowerOpposite
      upperQuad upperCross upperOpposite
      hlowerQuad hlowerCross hlowerOpposite
      hupperQuad hupperCross hupperOpposite
      hlowerDecomp hupperDecomp
  let lowerCurrent : SixNodeCubicGcdFourLineSource → ℝ :=
    d.positiveFourLineCurrentLowerNormal
      lam base hord.injective hbasePos hbaseSum hbaseFixed
  let upperCurrent : SixNodeCubicGcdFourLineSource → ℝ :=
    d.positiveFourLineCurrentUpperNormal
      lam base hord.injective hbasePos hbaseSum hbaseFixed
  let lowerA : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryLower x ^ 2 * lowerQuad x +
      change.primaryLower x * change.oppositeLower x * lowerCross x +
      change.oppositeLower x ^ 2 * lowerOpposite x
  let lowerMixed : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryLower x * change.primaryUpper x * lowerQuad x +
      (change.primaryLower x * change.oppositeUpper x +
          change.primaryUpper x * change.oppositeLower x) * lowerCross x +
      2 * change.oppositeLower x * change.oppositeUpper x * lowerOpposite x
  let lowerB : SixNodeCubicGcdFourLineSource → ℝ :=
    change.lowerOppositeCoefficient lowerQuad lowerCross lowerOpposite
  let upperA : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryUpper x ^ 2 * upperQuad x +
      change.primaryUpper x * change.oppositeUpper x * upperCross x +
      change.oppositeUpper x ^ 2 * upperOpposite x
  let upperMixed : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryUpper x * change.primaryLower x * upperQuad x +
      (change.primaryUpper x * change.oppositeLower x +
          change.primaryLower x * change.oppositeUpper x) * upperCross x +
      2 * change.oppositeUpper x * change.oppositeLower x * upperOpposite x
  let upperB : SixNodeCubicGcdFourLineSource → ℝ :=
    change.upperOppositeCoefficient upperQuad upperCross upperOpposite
  have hprimaryLower : ContDiffAt ℝ 0 change.primaryLower 0 := by
    simpa only [change] using
      coeff.generatorChange_primaryLower_contDiffAt_zero hcoeff
  have hprimaryUpper : ContDiffAt ℝ 0 change.primaryUpper 0 := by
    simpa only [change] using
      coeff.generatorChange_primaryUpper_contDiffAt_zero hcoeff
  have hoppositeLower : ContDiffAt ℝ 0 change.oppositeLower 0 := by
    simpa only [change] using
      coeff.generatorChange_oppositeLower_contDiffAt_zero hcoeff
  have hoppositeUpper : ContDiffAt ℝ 0 change.oppositeUpper 0 := by
    simpa only [change] using
      coeff.generatorChange_oppositeUpper_contDiffAt_zero hcoeff
  have hlowerA : ContDiffAt ℝ 0 lowerA 0 := by
    dsimp only [lowerA]
    exact (((hprimaryLower.pow 2).mul hlowerQuad).add
      ((hprimaryLower.mul hoppositeLower).mul hlowerCross)).add
        ((hoppositeLower.pow 2).mul hlowerOpposite)
  have hlowerMixed : ContDiffAt ℝ 0 lowerMixed 0 := by
    dsimp only [lowerMixed]
    exact ((((contDiffAt_const.mul hprimaryLower).mul hprimaryUpper).mul
      hlowerQuad).add
        (((hprimaryLower.mul hoppositeUpper).add
          (hprimaryUpper.mul hoppositeLower)).mul hlowerCross)).add
      (((contDiffAt_const.mul hoppositeLower).mul hoppositeUpper).mul
        hlowerOpposite)
  have hlowerB : ContDiffAt ℝ 0 lowerB 0 := by
    dsimp only [lowerB,
      PositiveFourLineCurrentNormalGeneratorChangeData.lowerOppositeCoefficient]
    exact (((hprimaryUpper.pow 2).mul hlowerQuad).add
      ((hprimaryUpper.mul hoppositeUpper).mul hlowerCross)).add
        ((hoppositeUpper.pow 2).mul hlowerOpposite)
  have hupperA : ContDiffAt ℝ 0 upperA 0 := by
    dsimp only [upperA]
    exact (((hprimaryUpper.pow 2).mul hupperQuad).add
      ((hprimaryUpper.mul hoppositeUpper).mul hupperCross)).add
        ((hoppositeUpper.pow 2).mul hupperOpposite)
  have hupperMixed : ContDiffAt ℝ 0 upperMixed 0 := by
    dsimp only [upperMixed]
    exact ((((contDiffAt_const.mul hprimaryUpper).mul hprimaryLower).mul
      hupperQuad).add
        (((hprimaryUpper.mul hoppositeLower).add
          (hprimaryLower.mul hoppositeUpper)).mul hupperCross)).add
      (((contDiffAt_const.mul hoppositeUpper).mul hoppositeLower).mul
        hupperOpposite)
  have hupperB : ContDiffAt ℝ 0 upperB 0 := by
    dsimp only [upperB,
      PositiveFourLineCurrentNormalGeneratorChangeData.upperOppositeCoefficient]
    exact (((hprimaryLower.pow 2).mul hupperQuad).add
      ((hprimaryLower.mul hoppositeLower).mul hupperCross)).add
        ((hoppositeLower.pow 2).mul hupperOpposite)
  have hlowerIntrinsic : ∀ᶠ x in nhds 0,
      d.positiveFourLineLowerIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        lowerCurrent x ^ 2 * lowerA x +
          lowerCurrent x * upperCurrent x * lowerMixed x +
          upperCurrent x ^ 2 * lowerB x := by
    filter_upwards [hlowerDecomp, change.primary_eq,
      change.opposite_eq] with x hx hp ho
    rw [hp, ho] at hx
    rw [hx]
    dsimp only [lowerA, lowerMixed, lowerB,
      PositiveFourLineCurrentNormalGeneratorChangeData.lowerOppositeCoefficient]
    ring
  have hupperIntrinsic : ∀ᶠ x in nhds 0,
      d.positiveFourLineUpperIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        upperCurrent x ^ 2 * upperA x +
          upperCurrent x * lowerCurrent x * upperMixed x +
          lowerCurrent x ^ 2 * upperB x := by
    filter_upwards [hupperDecomp, change.primary_eq,
      change.opposite_eq] with x hx hp ho
    rw [hp, ho] at hx
    rw [hx]
    dsimp only [upperA, upperMixed, upperB,
      PositiveFourLineCurrentNormalGeneratorChangeData.upperOppositeCoefficient]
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
    exact houter.comp 0 hinner
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hphiDeriv :=
    d.hasFDerivAt_positiveFourLineProbabilityTangentChart_equiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hord.injective hbasePos hbaseSum hbaseFixed
  let phiEquiv : SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeProbabilityTangent :=
    d.positiveFourLineProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hord.injective hbasePos hbaseSum hbaseFixed
  have hphiDeriv' : HasFDerivAt phi
      (phiEquiv : SixNodeCubicGcdFourLineSource →L[ℝ]
        SixNodeProbabilityTangent) 0 := by
    simpa only [phi, phiEquiv] using hphiDeriv
  have horder : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let psi : SixNodeProbabilityTangent → SixNodeCubicGcdFourLineSource :=
    hphi.localInverse hphiDeriv' horder
  have hpsi0 : psi 0 = 0 := by
    have himage := hphi.localInverse_apply_image hphiDeriv' horder
    simpa only [psi, hphi0] using himage
  have hpsiSmooth : ContDiffAt ℝ 1 psi 0 := by
    have hinv := hphi.to_localInverse hphiDeriv' horder
    simpa only [psi, hphi0] using hinv
  have hpsiT : Tendsto psi (nhds 0) (nhds 0) := by
    simpa only [hpsi0] using hpsiSmooth.continuousAt.tendsto
  have hright : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      phi (psi z) = z := by
    have hstrict := hphi.hasStrictFDerivAt' hphiDeriv' horder
    have hr := hstrict.eventually_right_inverse
    simpa only [psi, ContDiffAt.localInverse, hphi0] using hr
  let pair : SixNodePositiveTangentReturnedNormalPairSquareData lam base := {
    lowerQuad := fun z ↦ lowerA (psi z)
    lowerCross := fun z ↦ lowerMixed (psi z)
    lowerResidual := fun z ↦ lowerB (psi z)
    upperQuad := fun z ↦ upperA (psi z)
    upperCross := fun z ↦ upperMixed (psi z)
    upperResidual := fun z ↦ upperB (psi z)
    lowerQuad_contDiffAt := by
      have hout : ContDiffAt ℝ 0 lowerA (psi 0) := by
        simpa only [hpsi0] using hlowerA
      exact hout.comp 0 (hpsiSmooth.of_le (by norm_num))
    lowerCross_contDiffAt := by
      have hout : ContDiffAt ℝ 0 lowerMixed (psi 0) := by
        simpa only [hpsi0] using hlowerMixed
      exact hout.comp 0 (hpsiSmooth.of_le (by norm_num))
    lowerResidual_contDiffAt := by
      have hout : ContDiffAt ℝ 0 lowerB (psi 0) := by
        simpa only [hpsi0] using hlowerB
      exact hout.comp 0 (hpsiSmooth.of_le (by norm_num))
    upperQuad_contDiffAt := by
      have hout : ContDiffAt ℝ 0 upperA (psi 0) := by
        simpa only [hpsi0] using hupperA
      exact hout.comp 0 (hpsiSmooth.of_le (by norm_num))
    upperCross_contDiffAt := by
      have hout : ContDiffAt ℝ 0 upperMixed (psi 0) := by
        simpa only [hpsi0] using hupperMixed
      exact hout.comp 0 (hpsiSmooth.of_le (by norm_num))
    upperResidual_contDiffAt := by
      have hout : ContDiffAt ℝ 0 upperB (psi 0) := by
        simpa only [hpsi0] using hupperB
      exact hout.comp 0 (hpsiSmooth.of_le (by norm_num))
    lower_square := by
      have hpull := hpsiT.eventually hlowerIntrinsic
      filter_upwards [hpull, hright] with z hz hrightz
      change sixNodePositiveTangentLowerIncrement lam base (phi (psi z)) =
        sixNodePositiveTangentCurrentLowerNormal lam base (phi (psi z)) ^ 2 *
            lowerA (psi z) +
          sixNodePositiveTangentCurrentLowerNormal lam base (phi (psi z)) *
              sixNodePositiveTangentCurrentUpperNormal lam base (phi (psi z)) *
            lowerMixed (psi z) +
          sixNodePositiveTangentCurrentUpperNormal lam base (phi (psi z)) ^ 2 *
            lowerB (psi z) at hz
      simpa only [hrightz] using hz
    upper_square := by
      have hpull := hpsiT.eventually hupperIntrinsic
      filter_upwards [hpull, hright] with z hz hrightz
      change sixNodePositiveTangentUpperIncrement lam base (phi (psi z)) =
        sixNodePositiveTangentCurrentUpperNormal lam base (phi (psi z)) ^ 2 *
            upperA (psi z) +
          sixNodePositiveTangentCurrentUpperNormal lam base (phi (psi z)) *
              sixNodePositiveTangentCurrentLowerNormal lam base (phi (psi z)) *
            upperMixed (psi z) +
          sixNodePositiveTangentCurrentLowerNormal lam base (phi (psi z)) ^ 2 *
            upperB (psi z) at hz
      simpa only [hrightz] using hz }
  have hpositive := d.pairSquare_residuals_pos_of_positiveFixedFactorAllocation
    pair hord hbasePos hbaseSum hbaseFixed hK hrho hsigma hPdiag hQdiag
  simpa only [pair, hpsi0, lowerB, upperB, change] using hpositive

/-- Completion form: a single coefficient matrix with nonzero base
determinant supplies both the inverse generator change and its curvature
positivity package. -/
theorem exists_generatorChange_with_positiveOppositeCoefficients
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hord.injective hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    ∃ change : PositiveFourLineCurrentNormalGeneratorChangeData d
        lam base hord.injective hbasePos hbaseSum hbaseFixed,
      change.HasPositiveOppositeCoefficients := by
  obtain ⟨hrho, hsigma⟩ :=
    sixNode_positiveFixedSheet_namedRoots_mem_Ioo
      hord hbasePos hbaseFixed hrs hK
  refine ⟨coeff.generatorChange hcoeff, ?_⟩
  exact coeff.generatorChange_hasPositiveOppositeCoefficients d hord
    hbasePos hbaseSum hbaseFixed hself hK hrho hsigma
      hr₀r₁ hr₀r₂ hr₁r₂ hPzero hcoeff

end PositiveFourLineCurrentNormalCoefficientData
end SixNodeCubicGcdSplitRootData

end

end ProofProject
