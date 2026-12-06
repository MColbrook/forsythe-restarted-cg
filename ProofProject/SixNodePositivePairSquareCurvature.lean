module

public import ProofProject.SixNodePositiveLinearGcdRegularSquare
public import ProofProject.SixNodeSignedSourceReturnedNormalTransverseProductCoprime

@[expose] public section


/-!
# Curvature values of positive-chart pair-square coefficients

At a positive coprime fixed sheet, the opposite coefficient in any ordinary
pair-square decomposition is intrinsic.  Restricting the decomposition to
the exact pure-normal weight curve identifies it with the canonical positive
root curvature.  These identities are the punctured-sheet input for
transporting the signs through a proper common-factor collision.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

/-- The lower equation's pure-upper coefficient is the first canonical root
curvature. -/
theorem
    SixNodePositiveTangentReturnedNormalPairSquareData.lowerResidual_eq_curvature_of_coprime
    {lam w : Fin 6 → ℝ}
    (d : SixNodePositiveTangentReturnedNormalPairSquareData lam w)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    d.lowerResidual 0 =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![0, 1])
          (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval rho := by
  let e : Fin 2 → ℝ := ![0, 1]
  let W : ℝ → Fin 6 → ℝ := sixNodeLowerPureNormalWeightCurve
    (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma
  let tangent : ℝ → SixNodeProbabilityTangent := fun s ↦
    sixNodeProbabilityTangentBetween (W s) w
      (sixNodeLowerPureNormalWeightCurve_sum
        (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma s)
      hsum
  let F : ℝ → ℝ := fun s ↦
    sixNodeActualMovingLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let q : ℝ → ℝ := fun s ↦ d.lowerResidual (tangent s)
  have hWcont : ContinuousAt W 0 := by
    simpa only [W] using continuousAt_sixNodeLowerPureNormalWeightCurve
      (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma
  have hWzero : W 0 = w := by
    simpa only [W] using sixNodeLowerPureNormalWeightCurve_zero
      (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma
  have htangent : Tendsto tangent (nhds 0)
      (nhds (0 : SixNodeProbabilityTangent)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun s ↦ W s - w) (nhds 0)
      (nhds (0 : Fin 6 → ℝ))
    have ht : Tendsto (fun s : ℝ ↦ W s - w) (nhds 0)
        (nhds (W 0 - w)) :=
      hWcont.tendsto.sub tendsto_const_nhds
    simpa only [hWzero, sub_self] using ht
  have htangent0 : tangent 0 = 0 := by
    apply Subtype.ext
    simp [tangent, W, sixNodeProbabilityTangentBetween, hWzero]
  have htangentCont : ContinuousAt tangent 0 := by
    change Tendsto tangent (nhds 0) (nhds (tangent 0))
    rw [htangent0]
    exact htangent
  have hchart (s : ℝ) :
      sixNodeProbabilityAffineChart w (tangent s) = W s := by
    apply _root_.funext
    intro i
    have h := congrFun
      (sixNodeTangentWeight_probabilityTangentBetween
        (W s) w
          (sixNodeLowerPureNormalWeightCurve_sum
            (lam := lam) (w := w) hlam hw hsum hfixed hcoprime
              rho sigma s) hsum) i
    simpa only [sixNodeProbabilityAffineChart, Pi.add_apply,
      sixNodeTangentWeight] using h
  have hcoordsRaw := eventually_sixNodeActualPureNormalWeightCurve_coordinates
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma e)
  have hcoords : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitFactorCoordinates lam (W s) =
        sixNodeRootValueNormalFibre lam w rho sigma (s • e) := by
    filter_upwards [hcoordsRaw] with s hs
    rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
    simpa only [W, e, sixNodeLowerPureNormalWeightCurve] using hs
  have hlowerCurrent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodePositiveTangentCurrentLowerNormal lam w (tangent s) = 0 := by
    filter_upwards [hcoords] with s hs
    calc
      sixNodePositiveTangentCurrentLowerNormal lam w (tangent s) =
          sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam (W s)) := by
              rw [sixNodePositiveTangentCurrentLowerNormal, hchart]
      _ = sixNodeCleanFactorCoordinateCurrentLowerNormal
          (sixNodeRootValueNormalFibre lam w rho sigma (s • e)) := by
            rw [hs]
      _ = (s • e) 0 :=
        sixNodeCleanFactorCoordinateCurrentLowerNormal_rootValueNormalFibre
          hlam hw hfixed hK hrs (s • e)
      _ = 0 := by simp [e]
  have hupperCurrent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodePositiveTangentCurrentUpperNormal lam w (tangent s) = s := by
    filter_upwards [hcoords] with s hs
    calc
      sixNodePositiveTangentCurrentUpperNormal lam w (tangent s) =
          sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam (W s)) := by
              rw [sixNodePositiveTangentCurrentUpperNormal, hchart]
      _ = sixNodeCleanFactorCoordinateCurrentUpperNormal
          (sixNodeRootValueNormalFibre lam w rho sigma (s • e)) := by
            rw [hs]
      _ = (s • e) 1 :=
        sixNodeCleanFactorCoordinateCurrentUpperNormal_rootValueNormalFibre
          hlam hw hfixed hK hrs (s • e)
      _ = s := by simp [e]
  have hreturned : ∀ᶠ s in nhds (0 : ℝ),
      sixNodePositiveTangentReturnedLowerNormal lam w (tangent s) = F s := by
    filter_upwards [] with s
    have hreconstruct : sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma (s • e)) = W s := by
      rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
      rfl
    have hmoving := sixNodeActualMovingLowerRootNormalReturn_eq_weight
      (lam := lam) (baseWeight := w) (v := W s)
        hlam hw hsum hfixed hcoprime rho sigma (s • e) hreconstruct
    calc
      sixNodePositiveTangentReturnedLowerNormal lam w (tangent s) =
          sixNodeActualWeightMovingLowerRootNormalReturn lam (W s) := by
            rw [sixNodePositiveTangentReturnedLowerNormal, hchart]
      _ = F s := by
        simpa only [F] using hmoving.symm
  have hsquare := htangent.eventually d.lower_square
  have hfactor : ∀ᶠ s in nhds (0 : ℝ),
      F s = (fun _ : ℝ ↦ (1 : ℝ)) s * s ^ 2 * q s := by
    filter_upwards [hsquare, hlowerCurrent, hupperCurrent, hreturned] with
      s hs hlower hupper hreturn
    rw [sixNodePositiveTangentLowerIncrement, hlower, hupper, hreturn] at hs
    simpa [q] using hs
  have hqzero : q 0 = d.lowerResidual 0 := by
    simp only [q, htangent0]
  have hq : ContinuousAt q 0 := by
    change Tendsto q (nhds 0) (nhds (q 0))
    rw [hqzero]
    exact d.lowerResidual_contDiffAt.continuousAt.tendsto.comp htangent
  have hcurvature := lower_pureNormal_squareCoefficient_eq_curvature
    hlam hw hsum hfixed hcoprime hK hrs continuousAt_const hq
      (by simpa only [F, e] using hfactor)
  simpa only [q, htangent0, one_mul] using hcurvature

/-- The upper equation's pure-lower coefficient is the second canonical root
curvature. -/
theorem
    SixNodePositiveTangentReturnedNormalPairSquareData.upperResidual_eq_curvature_of_coprime
    {lam w : Fin 6 → ℝ}
    (d : SixNodePositiveTangentReturnedNormalPairSquareData lam w)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    d.upperResidual 0 =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![1, 0])
          (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma := by
  let e : Fin 2 → ℝ := ![1, 0]
  let W : ℝ → Fin 6 → ℝ := sixNodeUpperPureNormalWeightCurve
    (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma
  let tangent : ℝ → SixNodeProbabilityTangent := fun s ↦
    sixNodeProbabilityTangentBetween (W s) w
      (sixNodeUpperPureNormalWeightCurve_sum
        (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma s)
      hsum
  let F : ℝ → ℝ := fun s ↦
    sixNodeActualMovingUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let q : ℝ → ℝ := fun s ↦ d.upperResidual (tangent s)
  have hWcont : ContinuousAt W 0 := by
    simpa only [W] using continuousAt_sixNodeUpperPureNormalWeightCurve
      (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma
  have hWzero : W 0 = w := by
    simpa only [W] using sixNodeUpperPureNormalWeightCurve_zero
      (lam := lam) (w := w) hlam hw hsum hfixed hcoprime rho sigma
  have htangent : Tendsto tangent (nhds 0)
      (nhds (0 : SixNodeProbabilityTangent)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun s ↦ W s - w) (nhds 0)
      (nhds (0 : Fin 6 → ℝ))
    have ht : Tendsto (fun s : ℝ ↦ W s - w) (nhds 0)
        (nhds (W 0 - w)) :=
      hWcont.tendsto.sub tendsto_const_nhds
    simpa only [hWzero, sub_self] using ht
  have htangent0 : tangent 0 = 0 := by
    apply Subtype.ext
    simp [tangent, W, sixNodeProbabilityTangentBetween, hWzero]
  have hchart (s : ℝ) :
      sixNodeProbabilityAffineChart w (tangent s) = W s := by
    apply _root_.funext
    intro i
    have h := congrFun
      (sixNodeTangentWeight_probabilityTangentBetween
        (W s) w
          (sixNodeUpperPureNormalWeightCurve_sum
            (lam := lam) (w := w) hlam hw hsum hfixed hcoprime
              rho sigma s) hsum) i
    simpa only [sixNodeProbabilityAffineChart, Pi.add_apply,
      sixNodeTangentWeight] using h
  have hcoordsRaw := eventually_sixNodeActualPureNormalWeightCurve_coordinates
    hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma e)
  have hcoords : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitFactorCoordinates lam (W s) =
        sixNodeRootValueNormalFibre lam w rho sigma (s • e) := by
    filter_upwards [hcoordsRaw] with s hs
    rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
    simpa only [W, e, sixNodeUpperPureNormalWeightCurve] using hs
  have hlowerCurrent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodePositiveTangentCurrentLowerNormal lam w (tangent s) = s := by
    filter_upwards [hcoords] with s hs
    calc
      sixNodePositiveTangentCurrentLowerNormal lam w (tangent s) =
          sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam (W s)) := by
              rw [sixNodePositiveTangentCurrentLowerNormal, hchart]
      _ = sixNodeCleanFactorCoordinateCurrentLowerNormal
          (sixNodeRootValueNormalFibre lam w rho sigma (s • e)) := by
            rw [hs]
      _ = (s • e) 0 :=
        sixNodeCleanFactorCoordinateCurrentLowerNormal_rootValueNormalFibre
          hlam hw hfixed hK hrs (s • e)
      _ = s := by simp [e]
  have hupperCurrent : ∀ᶠ s in nhds (0 : ℝ),
      sixNodePositiveTangentCurrentUpperNormal lam w (tangent s) = 0 := by
    filter_upwards [hcoords] with s hs
    calc
      sixNodePositiveTangentCurrentUpperNormal lam w (tangent s) =
          sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam (W s)) := by
              rw [sixNodePositiveTangentCurrentUpperNormal, hchart]
      _ = sixNodeCleanFactorCoordinateCurrentUpperNormal
          (sixNodeRootValueNormalFibre lam w rho sigma (s • e)) := by
            rw [hs]
      _ = (s • e) 1 :=
        sixNodeCleanFactorCoordinateCurrentUpperNormal_rootValueNormalFibre
          hlam hw hfixed hK hrs (s • e)
      _ = 0 := by simp [e]
  have hreturned : ∀ᶠ s in nhds (0 : ℝ),
      sixNodePositiveTangentReturnedUpperNormal lam w (tangent s) = F s := by
    filter_upwards [] with s
    have hreconstruct : sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma (s • e)) = W s := by
      rw [sixNodeRootValueNormalFibre_smul_eq_coordinateLine]
      rfl
    have hmoving := sixNodeActualMovingUpperRootNormalReturn_eq_weight
      (lam := lam) (baseWeight := w) (v := W s)
        hlam hw hsum hfixed hcoprime rho sigma (s • e) hreconstruct
    calc
      sixNodePositiveTangentReturnedUpperNormal lam w (tangent s) =
          sixNodeActualWeightMovingUpperRootNormalReturn lam (W s) := by
            rw [sixNodePositiveTangentReturnedUpperNormal, hchart]
      _ = F s := by
        simpa only [F] using hmoving.symm
  have hsquare := htangent.eventually d.upper_square
  have hfactor : ∀ᶠ s in nhds (0 : ℝ),
      F s = (fun _ : ℝ ↦ (1 : ℝ)) s * s ^ 2 * q s := by
    filter_upwards [hsquare, hlowerCurrent, hupperCurrent, hreturned] with
      s hs hlower hupper hreturn
    rw [sixNodePositiveTangentUpperIncrement, hlower, hupper, hreturn] at hs
    simpa [q] using hs
  have hqzero : q 0 = d.upperResidual 0 := by
    simp only [q, htangent0]
  have hq : ContinuousAt q 0 := by
    change Tendsto q (nhds 0) (nhds (q 0))
    rw [hqzero]
    exact d.upperResidual_contDiffAt.continuousAt.tendsto.comp htangent
  have hcurvature := upper_pureNormal_squareCoefficient_eq_curvature
    hlam hw hsum hfixed hcoprime hK hrs continuousAt_const hq
      (by simpa only [F, e] using hfactor)
  simpa only [q, htangent0, one_mul] using hcurvature

end

end ProofProject
