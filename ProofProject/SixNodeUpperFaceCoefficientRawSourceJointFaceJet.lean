module

public import ProofProject.AnalyticSeparateEvenJointFaceZeroJet
public import ProofProject.SixNodeFaceCoefficientAllGcdRawSourceSquare
public import ProofProject.SixNodeUpperFaceCoefficientCubicFaceJets

@[expose] public section


/-!
# The concrete source on the doubly deleted face

When both signed endpoint amplitudes vanish, the exact two-block weight
return is the identity. The normalized returned upper normal is therefore
the current upper physical normal. Separate signed-amplitude evenness then
kills the complete first jet on that joint face.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-- If the exact weight return is the identity, the concrete normalized
upper source is zero. -/
theorem sixNodeUpperFaceCoefficientRawSourceDifference_eq_zero_of_return_eq_self
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    (hreturn : threeStepWeightReturn lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) =
      sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)
    (hdegree : (sixNodeExplicitFactorNormal lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)).natDegree ≤ 1) :
    sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot x = 0 := by
  let w := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x
  have heval := affinePolynomial_eval_eq_coefficients
    (U := sixNodeExplicitFactorNormal lam w)
    (t := sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w))
    hdegree
  unfold sixNodeUpperFaceCoefficientRawSourceDifference
  unfold sixNodeUpperFaceCoefficientReturnedPhysicalQ sixNodeUpperFaceCoefficientPhysicalQ
  unfold sixNodeSignedEndpointUpperRawReturnedNormal
    sixNodeSignedEndpointReturnedUpperMovingNormal
    sixNodeActualWeightMovingUpperRootNormalReturn
  unfold sixNodeSignedEndpointUpperRawPrimaryNormal
    sixNodeSignedEndpointCurrentUpperMovingNormal
  unfold sixNodeUpperFaceCoefficientCurrentUpperRoot
    sixNodeUpperFaceCoefficientCurrentLowerRoot
  unfold sixNodeSignedEndpointReturnedUpperRoot
    sixNodeSignedEndpointReturnedLowerRoot
    sixNodeSignedEndpointCurrentUpperRoot
    sixNodeSignedEndpointCurrentLowerRoot
  unfold sixNodeSignedEndpointReturnedQuadraticCoefficients
    sixNodeSignedEndpointCurrentQuadraticCoefficients
  change
    -(sixNodeAffineCoefficientEval
          (sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam
              (threeStepWeightReturn lam w)))
          (sixNodeExplicitFactorNormalCoefficients lam
            (threeStepWeightReturn lam w))) /
        (sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam w)) -
          sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam w))) -
      -(sixNodeExplicitFactorNormal lam w).eval
          (sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) /
        (sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam w) -
          sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) = 0
  rw [hreturn]
  rw [sixNodeAffineCoefficientEval_apply]
  change
    -((sixNodeExplicitFactorNormal lam w).coeff 1 *
          sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam w) +
        (sixNodeExplicitFactorNormal lam w).coeff 0) / _ -
      -(sixNodeExplicitFactorNormal lam w).eval
          (sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) / _ = 0
  rw [← heval]
  ring

/-- The concrete normalized upper source vanishes all along the joint
`p=y=0` face near the two-face base. -/
theorem eventually_sixNodeUpperFaceCoefficientRawSourceDifference_eq_zero_on_pY
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ v : sixNodeSignedEndpointRetainedTangent gamma beta in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        ((v, 0), 0) = 0 := by
  let insert : sixNodeSignedEndpointRetainedTangent gamma beta →
      SixNodeUpperFaceCoefficientConcreteChart gamma beta := fun v ↦ ((v, 0), 0)
  have hinsert : Tendsto insert (nhds 0)
      (nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta)) := by
    have hc : ContinuousAt insert 0 := by
      dsimp only [insert]
      fun_prop
    simpa only [show insert 0 =
        (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta) by rfl] using hc.tendsto
  have hregular := hinsert.eventually
    (eventually_sixNodeUpperFaceCoefficient_regular_and_root_order
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder)
  filter_upwards [hregular] with v hreg
  let x : SixNodeUpperFaceCoefficientConcreteChart gamma beta := insert v
  let w := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa [w, x, insert, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using
        sum_sixNodeSignedEndpointWeight hsum gamma beta pivot
          (v, ((0 : ℝ), (0 : ℝ)))
  have hzeroGamma : w gamma = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (v, ((0 : ℝ), (0 : ℝ)))
    simpa [w, x, insert, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using hcoord
  have hzeroBeta : w beta = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (v, ((0 : ℝ), (0 : ℝ)))
    simpa [w, x, insert, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using hcoord
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_self_of_two_deleted_nodes
      hlam hgb hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.1 hmass
        hzeroGamma hzeroBeta
  have hdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.1
  change sixNodeUpperFaceCoefficientRawSourceDifference
      lam base gamma beta pivot x = 0
  exact sixNodeUpperFaceCoefficientRawSourceDifference_eq_zero_of_return_eq_self
    (x := x) hreturn hdegree

/-- Complete first-jet vanishing of the normalized source on the
doubly deleted face. -/
theorem eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pY
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hsource : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot) 0) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      x.1.2 = 0 → x.2 = 0 →
      sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot) x = 0 := by
  apply eventually_value_and_fderiv_zero_on_jointFace_of_separatelyEven
      hsource
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientRawSourceDifference_reflectFirst
        lam base gamma beta pivot x
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientRawSourceDifference_reflectSecond
        lam base gamma beta pivot x
  · exact eventually_sixNodeUpperFaceCoefficientRawSourceDifference_eq_zero_on_pY
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb hgp
        hbp hbaseGamma hbaseBeta horder

end

end ProofProject
