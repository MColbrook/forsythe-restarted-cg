module

public import ProofProject.SixNodePositiveTangentCornerJet
public import ProofProject.SixNodeSignedSourceRootOuterPositiveJet

@[expose] public section


/-!
# Ordinary intrinsic squares at a positive simple common-factor collision

On the affine probability chart the two current moving normals have
differential equal to evaluation of the actual affine-normal differential
at the two separated recovered roots.  The linear-gcd rank theorem makes
this pair onto.  Together with the collision-safe corner first jet, smooth
pair division therefore gives ordinary quadratic expansions without a
coprime factor chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

/-- At a positive fixed sheet, the differential of the two current moving
normals in the probability chart is exactly the collision-safe affine-normal
evaluation map. -/
theorem fderiv_sixNodePositiveTangentCurrentNormals_apply
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (v : SixNodeProbabilityTangent) :
    (fderiv ℝ (sixNodePositiveTangentCurrentLowerNormal lam base) 0) v =
        sixNodePositiveFactorNormalEvaluationTangentMap
          lam base rho sigma v 0 ∧
      (fderiv ℝ (sixNodePositiveTangentCurrentUpperNormal lam base) 0) v =
        sixNodePositiveFactorNormalEvaluationTangentMap
          lam base rho sigma v 1 := by
  let W := sixNodeProbabilityAffineChart base
  let Kc := fun z : SixNodeProbabilityTangent ↦
    sixNodeExplicitRecoveredQuadraticCoefficients lam (W z)
  let lower := fun z : SixNodeProbabilityTangent ↦
    sixNodeLowerRootOfCoefficients (Kc z)
  let upper := fun z : SixNodeProbabilityTangent ↦
    sixNodeUpperRootOfCoefficients (Kc z)
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase
  have hnextPos :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbase hfixed
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero
    hlam hnextPos
  have hHnext := sixNode_threeStepWeightEnergy_pos_of_positive
    hlam hnextPos
  have hreg0 : (finiteMomentGram 3 lam base).det ≠ 0 ∧
      threeStepWeightEnergy lam base ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0 :=
    ⟨hdet, hHpos.ne', hdetNext, hHnext.ne'⟩
  have hreg := eventually_sixNodeProbabilityAffineChart_regular_denominators
    hdet hHpos.ne' hdetNext hHnext.ne'
  have hW : ContDiffAt ℝ 1 W 0 := by
    have hconst : ContDiffAt ℝ 1
        (fun _ : SixNodeProbabilityTangent ↦ base) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ 1
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ 1
      (fun z : SixNodeProbabilityTangent ↦ base + z.1) 0
    exact hconst.add hsub
  have hW0 : W 0 = base := by simp [W]
  have heval : ∀ i, threeStepWeightEval lam base (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hbase hfixed
  have hcoords :=
    contDiffAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
      hlam hbase heval
  have hKcSmooth : ContDiffAt ℝ ⊤ Kc 0 := by
    simpa only [Kc, W, sixNodeLocalFactorCoordinateMap,
      sixNodeExplicitFactorCoordinates] using hcoords.snd.fst
  have hk0 : Kc 0 0 = rho * sigma := by
    simp only [Kc, W, sixNodeProbabilityAffineChart_zero,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : Kc 0 1 = -(rho + sigma) := by
    simp only [Kc, W, sixNodeProbabilityAffineChart_zero,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant (Kc 0) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (Kc 0) =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hlower : ContDiffAt ℝ 1 lower 0 := by
    have h := (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).comp
      0 hKcSmooth
    simpa only [lower, Function.comp_def] using h.of_le (by norm_num)
  have hupper : ContDiffAt ℝ 1 upper 0 := by
    have h := (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).comp
      0 hKcSmooth
    simpa only [upper, Function.comp_def] using h.of_le (by norm_num)
  have hlower0 : lower 0 = rho :=
    sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs
  have hupper0 : upper 0 = sigma :=
    sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs
  have hUzero : sixNodeExplicitFactorNormal lam base = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hbase hfixed).2.2
  have hWderiv : (fderiv ℝ W 0) v = v.1 := by
    have h := congrArg (fun L ↦ L v)
      (hasFDerivAt_sixNodeProbabilityAffineChart base).fderiv
    change (fderiv ℝ W 0) v =
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL v
    simpa only [W] using h
  have hlowerEq : (fun z ↦
      (sixNodeExplicitFactorNormal lam (W z)).eval (lower z)) =ᶠ[nhds 0]
        sixNodePositiveTangentCurrentLowerNormal lam base := by
    filter_upwards [hreg] with z hz
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)]
    rfl
  have hupperEq : (fun z ↦
      (sixNodeExplicitFactorNormal lam (W z)).eval (upper z)) =ᶠ[nhds 0]
        sixNodePositiveTangentCurrentUpperNormal lam base := by
    filter_upwards [hreg] with z hz
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)]
    rfl
  have hlowerMove :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := lower) (p := (0 : SixNodeProbabilityTangent))
      (v := v) (rho := rho) hlam hW hlower hW0 hlower0 hUzero hreg0 hreg
  have hupperMove :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := upper) (p := (0 : SixNodeProbabilityTangent))
      (v := v) (rho := sigma) hlam hW hupper hW0 hupper0 hUzero hreg0 hreg
  constructor
  · rw [← hlowerEq.fderiv_eq]
    rw [hlowerMove, hWderiv]
    simp [sixNodeAffinePolynomialDirectionalVariation,
      sixNodePositiveFactorNormalEvaluationTangentMap,
      sixNodePositiveFactorNormalCoefficientTangentMap]
  · rw [← hupperEq.fderiv_eq]
    rw [hupperMove, hWderiv]
    simp [sixNodeAffinePolynomialDirectionalVariation,
      sixNodePositiveFactorNormalEvaluationTangentMap,
      sixNodePositiveFactorNormalCoefficientTangentMap]

/-- Two probability-tangent vectors normalizing the lower/upper moving
normal pair on the positive chart. -/
structure SixNodePositiveTangentMovingNormalPairSubmersionData
    (lam base : Fin 6 → ℝ) where
  upperVector : SixNodeProbabilityTangent
  lowerVector : SixNodeProbabilityTangent
  upper_upper :
    fderiv ℝ (sixNodePositiveTangentCurrentUpperNormal lam base) 0
      upperVector = 1
  upper_lower :
    fderiv ℝ (sixNodePositiveTangentCurrentUpperNormal lam base) 0
      lowerVector = 0
  lower_upper :
    fderiv ℝ (sixNodePositiveTangentCurrentLowerNormal lam base) 0
      upperVector = 0
  lower_lower :
    fderiv ℝ (sixNodePositiveTangentCurrentLowerNormal lam base) 0
      lowerVector = 1

/-- Ordinary pair-square expansions of the two returned-normal
increments on the positive probability chart. -/
structure SixNodePositiveTangentReturnedNormalPairSquareData
    (lam base : Fin 6 → ℝ) where
  lowerQuad : SixNodeProbabilityTangent → ℝ
  lowerCross : SixNodeProbabilityTangent → ℝ
  lowerResidual : SixNodeProbabilityTangent → ℝ
  upperQuad : SixNodeProbabilityTangent → ℝ
  upperCross : SixNodeProbabilityTangent → ℝ
  upperResidual : SixNodeProbabilityTangent → ℝ
  lowerQuad_contDiffAt : ContDiffAt ℝ 0 lowerQuad 0
  lowerCross_contDiffAt : ContDiffAt ℝ 0 lowerCross 0
  lowerResidual_contDiffAt : ContDiffAt ℝ 0 lowerResidual 0
  upperQuad_contDiffAt : ContDiffAt ℝ 0 upperQuad 0
  upperCross_contDiffAt : ContDiffAt ℝ 0 upperCross 0
  upperResidual_contDiffAt : ContDiffAt ℝ 0 upperResidual 0
  lower_square : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
    sixNodePositiveTangentLowerIncrement lam base z =
      sixNodePositiveTangentCurrentLowerNormal lam base z ^ 2 * lowerQuad z +
        sixNodePositiveTangentCurrentLowerNormal lam base z *
            sixNodePositiveTangentCurrentUpperNormal lam base z * lowerCross z +
        sixNodePositiveTangentCurrentUpperNormal lam base z ^ 2 * lowerResidual z
  upper_square : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
    sixNodePositiveTangentUpperIncrement lam base z =
      sixNodePositiveTangentCurrentUpperNormal lam base z ^ 2 * upperQuad z +
        sixNodePositiveTangentCurrentUpperNormal lam base z *
            sixNodePositiveTangentCurrentLowerNormal lam base z * upperCross z +
        sixNodePositiveTangentCurrentLowerNormal lam base z ^ 2 * upperResidual z

/-- Positive opposite-square coefficients turn the collision-safe pair square
into the two fixed-multiplier forward germs used by the compactness sampler. -/
theorem SixNodePositiveTangentReturnedNormalPairSquareData.eventually_fixedMultiplier
    {lam base : Fin 6 → ℝ}
    (d : SixNodePositiveTangentReturnedNormalPairSquareData lam base)
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hlowerResidual : 0 < d.lowerResidual 0)
    (hupperResidual : 0 < d.upperResidual 0)
    {m : ℝ} (hm : m < 1) :
    ((∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
        0 ≤ sixNodePositiveTangentCurrentLowerNormal lam base z →
          m * sixNodePositiveTangentCurrentLowerNormal lam base z ≤
            sixNodePositiveTangentReturnedLowerNormal lam base z) ∧
      ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
        0 ≤ sixNodePositiveTangentCurrentUpperNormal lam base z →
          m * sixNodePositiveTangentCurrentUpperNormal lam base z ≤
            sixNodePositiveTangentReturnedUpperNormal lam base z) := by
  obtain ⟨hlower, hupper⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hlam hbase hfixed hK hrs
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hbase hfixed).2.2
  have hnormalCoeff :
      sixNodeExplicitFactorNormalCoefficients lam base = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  have hlower0 : sixNodePositiveTangentCurrentLowerNormal lam base 0 = 0 := by
    simp [sixNodePositiveTangentCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hupper0 : sixNodePositiveTangentCurrentUpperNormal lam base 0 = 0 := by
    simp [sixNodePositiveTangentCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  constructor
  · have hjet : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentReturnedLowerNormal lam base z =
          sixNodePositiveTangentCurrentLowerNormal lam base z * (1 : ℝ) +
            sixNodePositiveTangentCurrentLowerNormal lam base z ^ 2 *
              d.lowerQuad z +
            sixNodePositiveTangentCurrentLowerNormal lam base z *
              sixNodePositiveTangentCurrentUpperNormal lam base z *
                d.lowerCross z +
            sixNodePositiveTangentCurrentUpperNormal lam base z ^ 2 *
              d.lowerResidual z := by
      filter_upwards [d.lower_square] with z hz
      simp only [sixNodePositiveTangentLowerIncrement] at hz
      linarith
    exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
      hlower.continuousAt hlower0 hupper.continuousAt hupper0
        continuousAt_const rfl d.lowerQuad_contDiffAt.continuousAt
          d.lowerCross_contDiffAt.continuousAt
            d.lowerResidual_contDiffAt.continuousAt hlowerResidual hm hjet
  · have hjet : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentReturnedUpperNormal lam base z =
          sixNodePositiveTangentCurrentUpperNormal lam base z * (1 : ℝ) +
            sixNodePositiveTangentCurrentUpperNormal lam base z ^ 2 *
              d.upperQuad z +
            sixNodePositiveTangentCurrentUpperNormal lam base z *
              sixNodePositiveTangentCurrentLowerNormal lam base z *
                d.upperCross z +
            sixNodePositiveTangentCurrentLowerNormal lam base z ^ 2 *
              d.upperResidual z := by
      filter_upwards [d.upper_square] with z hz
      simp only [sixNodePositiveTangentUpperIncrement] at hz
      linarith
    exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
      hupper.continuousAt hupper0 hlower.continuousAt hlower0
        continuousAt_const rfl d.upperQuad_contDiffAt.continuousAt
          d.upperCross_contDiffAt.continuousAt
            d.upperResidual_contDiffAt.continuousAt hupperResidual hm hjet

/-- Ordinary rank two of the moving-normal pair produces collision-safe
pair-square expansions directly in the positive probability chart. -/
theorem
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_pairSubmersion
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (rankTwo : SixNodePositiveTangentMovingNormalPairSubmersionData
      lam base) :
    Nonempty (SixNodePositiveTangentReturnedNormalPairSquareData
      lam base) := by
  let lowerZ := sixNodePositiveTangentCurrentLowerNormal lam base
  let lowerS := sixNodePositiveTangentCurrentUpperNormal lam base
  let lowerF := sixNodePositiveTangentLowerIncrement lam base
  let upperZ := sixNodePositiveTangentCurrentUpperNormal lam base
  let upperS := sixNodePositiveTangentCurrentLowerNormal lam base
  let upperF := sixNodePositiveTangentUpperIncrement lam base
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hlam hbase hfixed hK hrs
  obtain ⟨hlowerReturned, hupperReturned⟩ :=
    contDiffAt_sixNodePositiveTangentReturnedNormals
      hlam hbase hfixed hK hrs
  have hlowerF : ContDiffAt ℝ ⊤ lowerF 0 := by
    exact hlowerReturned.sub hlowerCurrent
  have hupperF : ContDiffAt ℝ ⊤ upperF 0 := by
    exact hupperReturned.sub hupperCurrent
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hbase hfixed).2.2
  have hnormalCoeff :
      sixNodeExplicitFactorNormalCoefficients lam base = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  have hlower0 : lowerZ 0 = 0 := by
    simp [lowerZ, sixNodePositiveTangentCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hupper0 : lowerS 0 = 0 := by
    simp [lowerS, sixNodePositiveTangentCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  have hcorner :=
    eventually_sixNodePositiveTangentMovingNormalIncrement_cornerJets
      hlam hbase hsum hfixed hK hrs
  have hlowerCorner : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      lowerS z = 0 → lowerZ z = 0 →
        lowerF z = 0 ∧ fderiv ℝ lowerF z = 0 := by
    filter_upwards [hcorner] with z hz
    intro hupper hlower
    have hz' := hz hlower hupper
    exact ⟨hz'.1.1, hz'.1.2.fderiv⟩
  have hupperCorner : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      upperS z = 0 → upperZ z = 0 →
        upperF z = 0 ∧ fderiv ℝ upperF z = 0 := by
    filter_upwards [hcorner] with z hz
    intro hlower hupper
    have hz' := hz hlower hupper
    exact ⟨hz'.2.1, hz'.2.2.fderiv⟩
  obtain ⟨lowerQuad, lowerCross, lowerResidual,
      hlowerQuad, hlowerCross, hlowerResidual, hlowerSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 4) (normalS := lowerS) (normalZ := lowerZ) (f := lowerF)
      (hupperCurrent.of_le (by norm_num))
      (hlowerCurrent.of_le (by norm_num)) hupper0 hlower0
      rankTwo.upper_upper rankTwo.upper_lower
      rankTwo.lower_upper rankTwo.lower_lower
      (hlowerF.of_le (by norm_num)) hlowerCorner
  obtain ⟨upperQuad, upperCross, upperResidual,
      hupperQuad, hupperCross, hupperResidual, hupperSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 4) (normalS := upperS) (normalZ := upperZ) (f := upperF)
      (hlowerCurrent.of_le (by norm_num))
      (hupperCurrent.of_le (by norm_num)) hlower0 hupper0
      rankTwo.lower_lower rankTwo.lower_upper
      rankTwo.upper_lower rankTwo.upper_upper
      (hupperF.of_le (by norm_num)) hupperCorner
  exact ⟨{
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerResidual := lowerResidual
    upperQuad := upperQuad
    upperCross := upperCross
    upperResidual := upperResidual
    lowerQuad_contDiffAt := hlowerQuad.of_le (by norm_num)
    lowerCross_contDiffAt := hlowerCross.of_le (by norm_num)
    lowerResidual_contDiffAt := hlowerResidual.of_le (by norm_num)
    upperQuad_contDiffAt := hupperQuad.of_le (by norm_num)
    upperCross_contDiffAt := hupperCross.of_le (by norm_num)
    upperResidual_contDiffAt := hupperResidual.of_le (by norm_num)
    lower_square := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerSquare
    upper_square := by
      simpa only [upperF, upperZ, upperS] using hupperSquare }⟩

/-- Surjectivity of the collision-safe affine-normal evaluation map supplies
the normalized vectors required by pair-square division. -/
theorem
    nonempty_sixNodePositiveTangentMovingNormalPairSubmersionData_of_surjective
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hsurj : Function.Surjective
      (sixNodePositiveFactorNormalEvaluationTangentMap
        lam base rho sigma)) :
    Nonempty (SixNodePositiveTangentMovingNormalPairSubmersionData
      lam base) := by
  obtain ⟨lowerVector, hlower⟩ := hsurj ![1, 0]
  obtain ⟨upperVector, hupper⟩ := hsurj ![0, 1]
  have hlowerDeriv := fderiv_sixNodePositiveTangentCurrentNormals_apply
    hlam hbase hsum hfixed hK hrs lowerVector
  have hupperDeriv := fderiv_sixNodePositiveTangentCurrentNormals_apply
    hlam hbase hsum hfixed hK hrs upperVector
  refine ⟨{
    upperVector := upperVector
    lowerVector := lowerVector
    upper_upper := ?_
    upper_lower := ?_
    lower_upper := ?_
    lower_lower := ?_ }⟩
  · rw [hupperDeriv.2, hupper]
    rfl
  · rw [hlowerDeriv.2, hlower]
    rfl
  · rw [hupperDeriv.1, hupper]
    rfl
  · rw [hlowerDeriv.1, hlower]
    rfl

/-- Any surjective affine-normal coefficient map gives the collision-safe
positive pair-square expansion. -/
theorem
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_surjective
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hsurj : Function.Surjective
      (sixNodePositiveFactorNormalCoefficientTangentMap lam base)) :
    Nonempty (SixNodePositiveTangentReturnedNormalPairSquareData
      lam base) := by
  have hEvalSurj : Function.Surjective
      (sixNodePositiveFactorNormalEvaluationTangentMap
        lam base rho sigma) :=
    sixNodePositiveFactorNormalEvaluationTangentMap_surjective
      hrs.ne hsurj
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodePositiveTangentMovingNormalPairSubmersionData_of_surjective
      hlam hbase hsum hfixed hK hrs hEvalSurj
  exact
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_pairSubmersion
      hlam hbase hsum hfixed hK hrs rankTwo

/-- Simple-common-factor specialization: the positive linear-gcd stratum
has an ordinary pair square without using the singular coprime factor
chart. -/
theorem
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_linearGcd
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hG : Polynomial.IsMonicOfDegree G 1)
    (hA : Polynomial.IsMonicOfDegree A 2)
    (hB : Polynomial.IsMonicOfDegree B 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Nonempty (SixNodePositiveTangentReturnedNormalPairSquareData
      lam base) := by
  apply
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_surjective
      hlam hbase hsum hfixed hK hrs
  exact
    sixNodePositiveFactorNormalCoefficientTangentMap_surjective_of_linearGcd
      hlam hbase hsum hfixed hG hA hB hPA hQB hcoprime

end

end ProofProject
