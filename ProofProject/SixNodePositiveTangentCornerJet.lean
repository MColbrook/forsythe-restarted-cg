module

public import ProofProject.SixNodePositiveCollisionNormalRank
public import ProofProject.SixNodeBoundaryNormalFixedSheet
public import ProofProject.SixNodeWeightRootIncrementExactShear
public import ProofProject.SixNodeCleanFactorCoordinateRegularSquare
public import ProofProject.SixNodePositiveWeightMovingNormalJets
public import ProofProject.SmoothPairSubmersionSquareDivision

@[expose] public section


/-!
# Collision-safe moving-normal corner jets on the positive probability chart

The affine probability chart is regular at every positive fixed sheet,
including common-factor collisions.  This file works directly in that
five-dimensional chart, rather than using the singular `(H,K,U)` inverse.
The two current moving normals are evaluations of the actual affine factor
normal at the two recovered-quadratic roots.

If both evaluations vanish near the origin, the affine normal itself
vanishes, hence the represented probability weight is an exact positive
fixed sheet.  The collision-safe first-return identities then kill the full
first jet of both returned-minus-current moving normals on this corner.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

/-- The four regular denominators persist on the affine probability chart. -/
theorem eventually_sixNodeProbabilityAffineChart_regular_denominators
    {lam base : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      (finiteMomentGram 3 lam
          (sixNodeProbabilityAffineChart base z)).det ≠ 0 ∧
      threeStepWeightEnergy lam
          (sixNodeProbabilityAffineChart base z) ≠ 0 ∧
      (finiteMomentGram 3 lam
          (threeStepWeightMap lam
            (sixNodeProbabilityAffineChart base z))).det ≠ 0 ∧
      threeStepWeightEnergy lam
          (threeStepWeightMap lam
            (sixNodeProbabilityAffineChart base z)) ≠ 0 := by
  let W := sixNodeProbabilityAffineChart base
  let W₁ := fun z ↦ threeStepWeightMap lam (W z)
  have hW : ContinuousAt W (0 : SixNodeProbabilityTangent) :=
    (hasFDerivAt_sixNodeProbabilityAffineChart base).continuousAt
  have hW0 : W 0 = base := sixNodeProbabilityAffineChart_zero base
  have hWt : Tendsto W (nhds 0) (nhds base) := by
    simpa only [hW0] using hW.tendsto
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) base :=
    contDiffAt_threeStepWeightMap lam hdet henergy
  have hW₁t : Tendsto W₁ (nhds 0)
      (nhds (threeStepWeightMap lam base)) := by
    simpa only [W₁, Function.comp_def] using
      hmap.continuousAt.tendsto.comp hWt
  have hdetT : Tendsto
      (fun z ↦ (finiteMomentGram 3 lam (W z)).det)
      (nhds 0) (nhds (finiteMomentGram 3 lam base).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hWt
  have henergyT : Tendsto
      (fun z ↦ threeStepWeightEnergy lam (W z))
      (nhds 0) (nhds (threeStepWeightEnergy lam base)) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hWt
  have hdetNextT : Tendsto
      (fun z ↦ (finiteMomentGram 3 lam (W₁ z)).det)
      (nhds 0)
      (nhds (finiteMomentGram 3 lam
        (threeStepWeightMap lam base)).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hW₁t
  have henergyNextT : Tendsto
      (fun z ↦ threeStepWeightEnergy lam (W₁ z))
      (nhds 0)
      (nhds (threeStepWeightEnergy lam
        (threeStepWeightMap lam base))) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt.tendsto.comp
        hW₁t
  filter_upwards
    [hdetT.eventually (eventually_ne_nhds hdet),
      henergyT.eventually (eventually_ne_nhds henergy),
      hdetNextT.eventually (eventually_ne_nhds hdetNext),
      henergyNextT.eventually (eventually_ne_nhds henergyNext)] with
      z hzDet hzEnergy hzDetNext hzEnergyNext
  exact ⟨hzDet, hzEnergy, hzDetNext, hzEnergyNext⟩

/-- Positivity persists on the affine probability chart. -/
theorem eventually_sixNodeProbabilityAffineChart_positive
    {base : Fin 6 → ℝ} (hbase : ∀ i, 0 < base i) :
    ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      ∀ i, 0 < sixNodeProbabilityAffineChart base z i := by
  let W := sixNodeProbabilityAffineChart base
  have hWt : Tendsto W (nhds 0) (nhds base) := by
    simpa [W] using
      (hasFDerivAt_sixNodeProbabilityAffineChart base).continuousAt.tendsto
  rw [Filter.eventually_all]
  intro i
  have hi : Tendsto (fun z ↦ W z i) (nhds 0) (nhds (base i)) :=
    (continuousAt_apply i base).tendsto.comp hWt
  exact hi.eventually (eventually_gt_nhds (hbase i))

/-- The affine probability chart has mass one. -/
theorem sum_sixNodeProbabilityAffineChart
    {base : Fin 6 → ℝ} (hsum : ∑ i : Fin 6, base i = 1)
    (z : SixNodeProbabilityTangent) :
    ∑ i : Fin 6, sixNodeProbabilityAffineChart base z i = 1 := by
  have hzsum : ∑ i : Fin 6, z.1 i = 0 := by
    exact z.property
  simp only [sixNodeProbabilityAffineChart, Pi.add_apply,
    Finset.sum_add_distrib, hsum, hzsum, add_zero]

/-- Current lower moving normal in the positive probability chart. -/
def sixNodePositiveTangentCurrentLowerNormal
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeCleanFactorCoordinateCurrentLowerNormal
    (sixNodeExplicitFactorCoordinates lam
      (sixNodeProbabilityAffineChart base z))

/-- Current upper moving normal in the positive probability chart. -/
def sixNodePositiveTangentCurrentUpperNormal
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeCleanFactorCoordinateCurrentUpperNormal
    (sixNodeExplicitFactorCoordinates lam
      (sixNodeProbabilityAffineChart base z))

/-- Returned lower moving normal in the positive probability chart. -/
def sixNodePositiveTangentReturnedLowerNormal
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeActualWeightMovingLowerRootNormalReturn lam
    (sixNodeProbabilityAffineChart base z)

/-- Returned upper moving normal in the positive probability chart. -/
def sixNodePositiveTangentReturnedUpperNormal
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeActualWeightMovingUpperRootNormalReturn lam
    (sixNodeProbabilityAffineChart base z)

def sixNodePositiveTangentLowerIncrement
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodePositiveTangentReturnedLowerNormal lam base z -
    sixNodePositiveTangentCurrentLowerNormal lam base z

def sixNodePositiveTangentUpperIncrement
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodePositiveTangentReturnedUpperNormal lam base z -
    sixNodePositiveTangentCurrentUpperNormal lam base z

/-- Smoothness of both current moving normals at a positive fixed sheet. -/
theorem contDiffAt_sixNodePositiveTangentCurrentNormals
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤ (sixNodePositiveTangentCurrentLowerNormal lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentCurrentUpperNormal lam base) 0 := by
  let a := sixNodeExplicitFactorCoordinates lam base
  have heval : ∀ i, threeStepWeightEval lam base (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hbase hfixed
  have hcoords : ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦
        sixNodeExplicitFactorCoordinates lam
          (sixNodeProbabilityAffineChart base z)) 0 := by
    exact contDiffAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
      hlam hbase heval
  have ha0 : a.2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have ha1 : a.2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  constructor
  · have houter : ContDiffAt ℝ ⊤
        sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeExplicitFactorCoordinates lam
          (sixNodeProbabilityAffineChart base 0)) := by
      simpa [a] using
        contDiffAt_sixNodeCleanFactorCoordinateCurrentLowerNormal hdisc
    exact houter.comp 0 hcoords
  · have houter : ContDiffAt ℝ ⊤
        sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeExplicitFactorCoordinates lam
          (sixNodeProbabilityAffineChart base 0)) := by
      simpa [a] using
        contDiffAt_sixNodeCleanFactorCoordinateCurrentUpperNormal hdisc
    exact houter.comp 0 hcoords

/-- Smoothness of both returned moving normals at a positive fixed
sheet, without a coprimality assumption. -/
theorem contDiffAt_sixNodePositiveTangentReturnedNormals
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤ (sixNodePositiveTangentReturnedLowerNormal lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentReturnedUpperNormal lam base) 0 := by
  let W := sixNodeProbabilityAffineChart base
  let R := threeStepWeightReturn lam
  let returned := fun z : SixNodeProbabilityTangent ↦
    sixNodeExplicitFactorCoordinates lam (R (W z))
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase
  have hnextPositive :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbase hfixed
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero
    hlam hnextPositive
  have henergyNext := sixNode_threeStepWeightEnergy_pos_of_positive
    hlam hnextPositive
  have hreturn : R base = base := by
    simpa [R] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet
        hlam hbase hfixed
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ base) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦ base + z.1) 0
    exact hconst.add hsub
  have hR : ContDiffAt ℝ ⊤ R base :=
    contDiffAt_threeStepWeightReturn lam hdet hHpos.ne'
      hdetNext henergyNext.ne'
  have heval : ∀ i, threeStepWeightEval lam base (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hbase hfixed
  have hcoord : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam) base :=
    contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hbase heval
  have hreturned : ContDiffAt ℝ ⊤ returned 0 := by
    have hRW : ContDiffAt ℝ ⊤ (fun z ↦ R (W z)) 0 := by
      have hR' : ContDiffAt ℝ ⊤ R (W 0) := by
        simpa [W] using hR
      exact hR'.comp 0 hW
    have hout : ContDiffAt ℝ ⊤
        (sixNodeExplicitFactorCoordinates lam) (R (W 0)) := by
      simpa [W, hreturn] using hcoord
    exact hout.comp 0 hRW
  have hb0 : (returned 0).2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam (R (W 0))).coeff 0 = _
    simp only [W, sixNodeProbabilityAffineChart_zero, hreturn]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hb1 : (returned 0).2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam (R (W 0))).coeff 1 = _
    simp only [W, sixNodeProbabilityAffineChart_zero, hreturn]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant (returned 0).2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (returned 0).2.1 =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hb0, hb1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hlowerRoot : ContDiffAt ℝ ⊤
      (fun z ↦ sixNodeLowerRootOfCoefficients (returned z).2.1) 0 :=
    by
      simpa only [Function.comp_def] using
        (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).comp 0
          hreturned.snd.fst
  have hupperRoot : ContDiffAt ℝ ⊤
      (fun z ↦ sixNodeUpperRootOfCoefficients (returned z).2.1) 0 :=
    by
      simpa only [Function.comp_def] using
        (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).comp 0
          hreturned.snd.fst
  have hU1 : ContDiffAt ℝ ⊤ (fun z ↦ (returned z).2.2 1) 0 :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 _).comp 0 hreturned.snd.snd
  have hU0 : ContDiffAt ℝ ⊤ (fun z ↦ (returned z).2.2 0) 0 :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 _).comp 0 hreturned.snd.snd
  constructor
  · change ContDiffAt ℝ ⊤
      (fun z ↦ (returned z).2.2 1 *
        sixNodeLowerRootOfCoefficients (returned z).2.1 +
          (returned z).2.2 0) 0
    exact (hU1.mul hlowerRoot).add hU0
  · change ContDiffAt ℝ ⊤
      (fun z ↦ (returned z).2.2 1 *
        sixNodeUpperRootOfCoefficients (returned z).2.1 +
          (returned z).2.2 0) 0
    exact (hU1.mul hupperRoot).add hU0

/-- Both moving-normal increments have zero value and zero complete
first derivative on the nearby two-normal corner of the positive probability
chart. This statement is collision-safe: it uses only regularity and the
exact fixed-sheet return identity, not an inverse factor chart. -/
theorem eventually_sixNodePositiveTangentMovingNormalIncrement_cornerJets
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
    (hrs : rho < sigma) :
    ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentCurrentLowerNormal lam base z = 0 →
      sixNodePositiveTangentCurrentUpperNormal lam base z = 0 →
        (sixNodePositiveTangentLowerIncrement lam base z = 0 ∧
            HasFDerivAt (sixNodePositiveTangentLowerIncrement lam base)
              (0 : SixNodeProbabilityTangent →L[ℝ] ℝ) z) ∧
          (sixNodePositiveTangentUpperIncrement lam base z = 0 ∧
            HasFDerivAt (sixNodePositiveTangentUpperIncrement lam base)
              (0 : SixNodeProbabilityTangent →L[ℝ] ℝ) z) := by
  let W := sixNodeProbabilityAffineChart base
  let Kc := fun z : SixNodeProbabilityTangent ↦
    sixNodeExplicitRecoveredQuadraticCoefficients lam (W z)
  let lower := fun z : SixNodeProbabilityTangent ↦
    sixNodeLowerRootOfCoefficients (Kc z)
  let upper := fun z : SixNodeProbabilityTangent ↦
    sixNodeUpperRootOfCoefficients (Kc z)
  have heval : ∀ i, threeStepWeightEval lam base (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hbase hfixed
  have hcoords :=
    contDiffAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
      hlam hbase heval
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
  have hdisc0 : sixNodeQuadraticDiscriminant (Kc 0) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (Kc 0) =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hKcSmooth : ContDiffAt ℝ ⊤ Kc 0 := by
    simpa only [Kc, W, sixNodeLocalFactorCoordinateMap,
      sixNodeExplicitFactorCoordinates] using hcoords.snd.fst
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower 0 := by
    simpa only [lower, Function.comp_def] using
      (contDiffAt_sixNodeLowerRootOfCoefficients hdisc0).comp 0 hKcSmooth
  have hupperSmooth : ContDiffAt ℝ ⊤ upper 0 := by
    simpa only [upper, Function.comp_def] using
      (contDiffAt_sixNodeUpperRootOfCoefficients hdisc0).comp 0 hKcSmooth
  have hlower0 : lower 0 = rho :=
    sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs
  have hupper0 : upper 0 = sigma :=
    sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs
  have hrootOrder : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      lower z < upper z := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper 0 - lower 0 := by
      rw [hupper0, hlower0]
      exact sub_pos.mpr hrs
    filter_upwards [hcont (eventually_gt_nhds hpos)] with z hz
    exact sub_pos.mp hz
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase
  have hnextPos :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbase hfixed
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero
    hlam hnextPos
  have hHnext := sixNode_threeStepWeightEnergy_pos_of_positive
    hlam hnextPos
  have hregular :=
    eventually_sixNodeProbabilityAffineChart_regular_denominators
      hdet hHpos.ne' hdetNext hHnext.ne'
  have hpositive := eventually_sixNodeProbabilityAffineChart_positive hbase
  filter_upwards [hrootOrder, hregular, hpositive] with
      z horder hreg hw
  intro hlowerZero hupperZero
  let w := W z
  let U := sixNodeExplicitFactorNormal lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUlower : U.eval (lower z) = 0 := by
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simpa [U, w, lower, Kc, W,
      sixNodePositiveTangentCurrentLowerNormal,
      sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using hlowerZero
  have hUupper : U.eval (upper z) = 0 := by
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simpa [U, w, upper, Kc, W,
      sixNodePositiveTangentCurrentUpperNormal,
      sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using hupperZero
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree horder.ne hUlower hUupper
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa only [w, W] using
      sum_sixNodeProbabilityAffineChart hsum z
  have hfixedW : sixNodeCanonicalCubic lam w *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0 := by
    intro hzero
    change sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) <
      sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) at horder
    unfold sixNodeLowerRootOfCoefficients
      sixNodeUpperRootOfCoefficients at horder
    rw [hzero, Real.sqrt_zero] at horder
    linarith
  have hWdiff : DifferentiableAt ℝ W z := by
    have hconst : DifferentiableAt ℝ
        (fun _ : SixNodeProbabilityTangent ↦ base) z :=
      differentiableAt_const _
    have hsub : DifferentiableAt ℝ
        (fun p : SixNodeProbabilityTangent ↦ (p.1 : Fin 6 → ℝ)) z :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.differentiableAt
    change DifferentiableAt ℝ
      (fun p : SixNodeProbabilityTangent ↦ base + p.1) z
    exact hconst.add hsub
  have hmassGerm : (fun p ↦ ∑ i : Fin 6, W p i) =ᶠ[nhds z]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [] with p
    exact sum_sixNodeProbabilityAffineChart hsum p
  have hjets :=
    parameterized_positiveWeight_movingNormal_increment_zeroJets
      (W := W) (x := z) hlam hw hmass hfixedW hdisc hWdiff rfl hmassGerm
  have hlowerEq : sixNodePositiveTangentLowerIncrement lam base =
      fun p ↦
        sixNodeActualWeightMovingLowerRootNormalReturn lam
            (sixNodeProbabilityAffineChart base p) -
          sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam
              (sixNodeProbabilityAffineChart base p)) := by
    rfl
  have hupperEq : sixNodePositiveTangentUpperIncrement lam base =
      fun p ↦
        sixNodeActualWeightMovingUpperRootNormalReturn lam
            (sixNodeProbabilityAffineChart base p) -
          sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam
              (sixNodeProbabilityAffineChart base p)) := by
    rfl
  rw [hlowerEq, hupperEq]
  exact hjets

end

end ProofProject
