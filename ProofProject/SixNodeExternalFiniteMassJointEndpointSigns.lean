module

public import ProofProject.SixNodeExternalFiniteMassJointCompactBarrier

@[expose] public section


/-!
# Endpoint-safe signs for the joint six-node external response

This is normal derivative in the joint parameter space used by compact continuation:
the base core weight and the evaluation endpoint are coordinates of the
same map, while the differentiated direction changes only one external
squared mass.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Exact endpoint signs for the zero-external-mass joint coordinate
partial, with the positive affine-Jacobi chart and exceptional points kept
explicit. -/
theorem sixNodeExternalReturnedNormalJointEval_fderiv_endpoint_signs
    {lam w : Fin 6 → ℝ} {eta : κ → ℝ} {k : κ}
    {rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma)
    (hPchart : sixNodeCanonicalCubic lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hRchart : twoStepWeightPolynomial lam w =
      sixNodeAffinePrecedingQuadratic rho sigma a b c)
    (hHPchart : twoStepWeightPolynomialEnergy lam w =
      sixNodeAffinePrecedingNorm rho sigma b c)
    (hRQchart : twoStepWeightPolynomial lam (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingQuadratic rho sigma A B f)
    (hHQchart : twoStepWeightPolynomialEnergy lam
        (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingNorm rho sigma B f)
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval (eta k) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (eta k) =
          -threeStepWeightEnergy lam w)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hkrho : eta k ≠ rho) (hksigma : eta k ≠ sigma)
    (hregularZero : SixNodeExternalReturnedJointRegular
      lam eta ((w, rho), 0)) :
    let g (t : ℝ) :=
      (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, t), 0)) (sixNodeExternalJointDirection k)
    (((rho < eta k → 0 < g rho) ∧
        (eta k < rho → g rho < 0)) ∧
      ((eta k < sigma → 0 < g sigma) ∧
        (sigma < eta k → g sigma < 0))) := by
  dsimp only
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam (eta k)
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  let zCore := sixNodeOneExternalCoreRestriction
    (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
  let deltaU := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) w zCore
  have hsigns :=
    sixNode_oneExternalReturned_actualNormalVariation_endpoint_signs_of_jacobiChart
      hlam hw hfixed hKchart hPchart hQchart hRchart hHPchart
        hRQchart hHQchart hneutral hrhosigma hb hc hc1 hB hf hf1
        hkrho hksigma
  have hregular (t : ℝ) : SixNodeExternalReturnedJointRegular
      lam eta ((w, t), 0) :=
    (sixNodeExternalReturnedJointRegular_endpoint_iff
      lam eta w 0 rho t).mp hregularZero
  have heq (t : ℝ) :
      (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, t), 0)) (sixNodeExternalJointDirection k) =
        deltaU.eval t := by
    simpa [H, lam₇, w₇, insertion₇, zCore, deltaU] using
      (fderiv_sixNodeExternalReturnedNormalJointEval_zero_apply_external
        eta k t hlam hw hfixed (hregular t))
  rw [heq rho, heq sigma]
  simpa [H, lam₇, w₇, insertion₇, zCore, deltaU] using hsigns

end

end ProofProject
