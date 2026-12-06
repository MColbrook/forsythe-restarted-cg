module

public import ProofProject.SixNodeExternalMovingRootDerivative

@[expose] public section


/-!
# Signs for the moving-root returned normals

The one-node Uvarov response signs were proved first for an independent
endpoint coordinate. The moving-root derivative identities transfer them
without change to the intrinsic lower and upper returned normal maps.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 500000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Exact endpoint signs for the intrinsic returned normals evaluated
at the corresponding returned roots. -/
theorem sixNodeExternalReturnedMovingNormalJoint_fderiv_endpoint_signs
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
    (hregularZero : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0)) :
    let gLower :=
      (fderiv ℝ (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k)
    let gUpper :=
      (fderiv ℝ (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k)
    (((rho < eta k → 0 < gLower) ∧
        (eta k < rho → gLower < 0)) ∧
      ((eta k < sigma → 0 < gUpper) ∧
        (sigma < eta k → gUpper < 0))) := by
  dsimp only
  have hKfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma) := by
    simpa only [sixNodeAffineSecondKind] using hKchart
  have hregularUpper : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, sigma), 0) :=
    (sixNodeExternalReturnedMovingRootRegular_endpoint_iff
      lam eta w 0 rho sigma).mp hregularZero
  have hsigns :=
    sixNodeExternalReturnedNormalJointEval_fderiv_endpoint_signs
      hlam hw hfixed hKchart hPchart hQchart hRchart hHPchart
        hRQchart hHQchart hneutral hrhosigma hb hc hc1 hB hf hf1
        hkrho hksigma hregularZero.1
  have hLower :=
    fderiv_sixNodeExternalReturnedMovingLowerNormalJoint_zero_external_eq
      eta k hlam hw hfixed hKfactor hrhosigma hregularZero
  have hUpper :=
    fderiv_sixNodeExternalReturnedMovingUpperNormalJoint_zero_external_eq
      eta k hlam hw hfixed hKfactor hrhosigma hregularUpper
  rw [hLower, hUpper]
  exact hsigns

end

end ProofProject
