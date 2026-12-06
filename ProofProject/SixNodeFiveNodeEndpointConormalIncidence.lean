module

public import ProofProject.FiveNodeEndpointConormalLower
public import ProofProject.SixNodeExternalMovingRootFiniteMassBarrier

@[expose] public section


/-!
# Six-to-five endpoint conormal incidence

At a support face of the six-node completion, the affine response polynomial
is the same polynomial as the response in the adjacent five-node chart. The
two constructions use different Euclidean divisions before specialization,
but their checked Jacobi formulas are identical after the common
linear factor is cancelled (kernel variation).

This module gives that incidence without assuming that all six core weights
are positive. It then combines the exact response identifications on the two
sides with the endpoint-safe five-node estimate of the five-node estimates. The conclusion
needed for continuation is strict nonvanishing of the six-node
moving-root derivative; no upper bound on the conormal normalization factor
is required for that conclusion.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## The common affine response -/

@[simp] theorem sixNodeAffineSecondKind_eq_fiveNodeAffineSecondKind
    (rho sigma : ℝ) :
    sixNodeAffineSecondKind rho sigma =
      fiveNodeAffineSecondKind rho sigma := by
  rfl

@[simp] theorem sixNodeAffinePhaseCubic_eq_fiveNodeAffinePhaseCubic
    (rho sigma a b c : ℝ) :
    sixNodeAffinePhaseCubic rho sigma a b c =
      fiveNodeAffinePhaseCubic rho sigma a b c := by
  rfl

@[simp] theorem sixNodeAffinePrecedingQuadratic_eq_fiveNodeAffinePrecedingQuadratic
    (rho sigma a b c : ℝ) :
    sixNodeAffinePrecedingQuadratic rho sigma a b c =
      fiveNodeAffinePrecedingQuadratic rho sigma a b c := by
  rfl

@[simp] theorem sixNodeAffinePrecedingNorm_eq_fiveNodeAffinePrecedingNorm
    (rho sigma b c : ℝ) :
    sixNodeAffinePrecedingNorm rho sigma b c =
      fiveNodeAffinePrecedingNorm rho sigma b c := by
  rfl

@[simp] theorem sixNodeAffineExternalResponseSlope_eq_fiveNodeAffineExternalResponseSlope
    (rho sigma a b c A B f h : ℝ) :
    sixNodeAffineExternalResponseSlope rho sigma a b c A B f h =
      fiveNodeAffineExternalResponseSlope rho sigma a b c A B f h := by
  rfl

/-- The exact response-polynomial incidence used at a six-to-five support
face. This is the algebraic cancellation asserted just before five-node estimates and
used again in the six-node normal form. -/
@[simp] theorem sixNodeAffineExternalResponse_eq_fiveNodeAffineExternalResponse
    (rho sigma a b c A B f h : ℝ) :
    sixNodeAffineExternalResponse rho sigma a b c A B f h =
      fiveNodeAffineExternalResponse rho sigma a b c A B f h := by
  rfl

/-! ## Incidence with the actual moving-root derivative -/

/-- At the lower root, the five-node moment conormal coefficient is the
normalization of the six-node moving-return derivative.

The two hypotheses are not new analytic assumptions: `hsix` is the checked
six-node Uvarov response identity and `hfive` is the checked five-node
conormal identity. This lemma records their exact incidence through the
common response polynomial. -/
theorem sixNodeExternalReturnedMovingLowerNormalJoint_fderiv_fiveNodeConormal_incidence
    {lam6 w6 : Fin 6 → ℝ} {lam5 w5 : Fin 5 → ℝ}
    {eta : κ → ℝ} {C0 rho sigma a b c A B f : ℝ} (k : κ)
    (hsix :
      (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint lam6 eta)
          ((w6, rho), 0)) (sixNodeExternalJointDirection k) =
        (sixNodeAffineExternalResponse
          rho sigma a b c A B f (eta k)).eval rho)
    (hfive :
      fiveNodeActualExternalReturnedNormalCoefficient
          lam5 eta w5 C0 k =
        fiveNodeMomentCurvature lam5 w5 rho *
            (Lagrange.nodal Finset.univ lam5).eval rho / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval rho) :
    fiveNodeActualExternalReturnedNormalCoefficient
          lam5 eta w5 C0 k =
      (fiveNodeMomentCurvature lam5 w5 rho *
          (Lagrange.nodal Finset.univ lam5).eval rho / C0) *
        (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam6 eta)
            ((w6, rho), 0)) (sixNodeExternalJointDirection k) := by
  rw [hfive, hsix,
    sixNodeAffineExternalResponse_eq_fiveNodeAffineExternalResponse]

/-- Reflected incidence at the upper moving root. -/
theorem sixNodeExternalReturnedMovingUpperNormalJoint_fderiv_fiveNodeConormal_incidence
    {lam6 w6 : Fin 6 → ℝ} {lam5 w5 : Fin 5 → ℝ}
    {eta : κ → ℝ} {C0 rho sigma a b c A B f : ℝ} (k : κ)
    (hsix :
      (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint lam6 eta)
          ((w6, sigma), 0)) (sixNodeExternalJointDirection k) =
        (sixNodeAffineExternalResponse
          rho sigma a b c A B f (eta k)).eval sigma)
    (hfive :
      fiveNodeActualExternalReturnedNormalCoefficient
          lam5 eta w5 C0 k =
        fiveNodeMomentCurvature lam5 w5 sigma *
            (Lagrange.nodal Finset.univ lam5).eval sigma / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval sigma) :
    fiveNodeActualExternalReturnedNormalCoefficient
          lam5 eta w5 C0 k =
      (fiveNodeMomentCurvature lam5 w5 sigma *
          (Lagrange.nodal Finset.univ lam5).eval sigma / C0) *
        (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam6 eta)
            ((w6, sigma), 0)) (sixNodeExternalJointDirection k) := by
  rw [hfive, hsix,
    sixNodeAffineExternalResponse_eq_fiveNodeAffineExternalResponse]

/-- A positive lower bound for an incident conormal coefficient forces the
underlying moving-normal derivative to be nonzero.  Notice that no bound on
the (possibly endpoint-singular before cancellation) conormal scale is used. -/
theorem abs_pos_of_incident_conormal_lower_bound
    {L coefficient scale derivative : ℝ}
    (hL : 0 < L) (hbound : L ≤ |coefficient|)
    (hincidence : coefficient = scale * derivative) :
    0 < |derivative| := by
  rw [hincidence] at hbound
  by_contra hnot
  have hzero : derivative = 0 := by
    simpa only [not_lt, abs_nonpos_iff] using hnot
  rw [hzero, mul_zero, abs_zero] at hbound
  linarith

/-! ## Endpoint-safe transfer of the quantitative five-node estimate -/

/-- The lower-pivot estimate transfers strict nonvanishing to the
actual six-node lower moving-return derivative at the incident face. -/
theorem sixNodeExternalReturnedMovingLowerNormalJoint_fderiv_abs_pos_of_fiveNodeEndpoint
    {lam6 w6 : Fin 6 → ℝ} {lam5 w5 : Fin 5 → ℝ}
    {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    {rho sigma a b c A B f s0 M : ℝ}
    (hord : FiveNodeStrictOrder lam5)
    (hw5 : ∀ i, 0 ≤ w5 i)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hs0 : 0 < s0) (hM : 0 < M)
    (hrho : rho ∈ Icc (lam5 1) (lam5 2))
    (hratio : ∀ i, s0 ≤ |w5 i / (lam5 i - rho)|)
    (hh : eta k ≠ rho)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hharmless :
      |eta k - rho| *
          |(fiveNodeAffinePhaseCubic rho sigma A B f).eval rho| ≤ M)
    (hsix :
      (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint lam6 eta)
          ((w6, rho), 0)) (sixNodeExternalJointDirection k) =
        (sixNodeAffineExternalResponse
          rho sigma a b c A B f (eta k)).eval rho)
    (hfive :
      fiveNodeActualExternalReturnedNormalCoefficient
          lam5 eta w5 C0 k =
        fiveNodeMomentCurvature lam5 w5 rho *
            (Lagrange.nodal Finset.univ lam5).eval rho / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval rho) :
    0 < |(fderiv ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint lam6 eta)
        ((w6, rho), 0)) (sixNodeExternalJointDirection k)| := by
  let L := 4 *
    (s0 * ((lam5 1 - lam5 0) * (lam5 3 - lam5 2) *
      (lam5 4 - lam5 2)) * ((lam5 2 - lam5 1) / 2)) / M
  have hbound : L ≤
      |fiveNodeActualExternalReturnedNormalCoefficient
        lam5 eta w5 C0 k| := by
    simpa only [L] using
      fiveNodeActualExternalReturnedNormalCoefficient_lower_abs_lower_bound
        k hord hw5 hrhosigma hb hc hc1 hB hf hf1 hC0 hs0 hM
          hrho hratio hh hneutral hharmless hfive
  have hL : 0 < L := by
    rcases hord with ⟨h01, h12, h23, h34⟩
    have h24 : lam5 2 < lam5 4 := h23.trans h34
    dsimp [L]
    positivity
  apply abs_pos_of_incident_conormal_lower_bound hL hbound
  exact
    sixNodeExternalReturnedMovingLowerNormalJoint_fderiv_fiveNodeConormal_incidence
      k hsix hfive

/-- Reflected upper-pivot transfer. -/
theorem sixNodeExternalReturnedMovingUpperNormalJoint_fderiv_abs_pos_of_fiveNodeEndpoint
    {lam6 w6 : Fin 6 → ℝ} {lam5 w5 : Fin 5 → ℝ}
    {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    {rho sigma a b c A B f s0 M : ℝ}
    (hord : FiveNodeStrictOrder lam5)
    (hw5 : ∀ i, 0 ≤ w5 i)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hs0 : 0 < s0) (hM : 0 < M)
    (hsigma : sigma ∈ Icc (lam5 2) (lam5 3))
    (hratio : ∀ i, s0 ≤ |w5 i / (lam5 i - sigma)|)
    (hh : eta k ≠ sigma)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hharmless :
      |eta k - sigma| *
          |(fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma| ≤ M)
    (hsix :
      (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint lam6 eta)
          ((w6, sigma), 0)) (sixNodeExternalJointDirection k) =
        (sixNodeAffineExternalResponse
          rho sigma a b c A B f (eta k)).eval sigma)
    (hfive :
      fiveNodeActualExternalReturnedNormalCoefficient
          lam5 eta w5 C0 k =
        fiveNodeMomentCurvature lam5 w5 sigma *
            (Lagrange.nodal Finset.univ lam5).eval sigma / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval sigma) :
    0 < |(fderiv ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint lam6 eta)
        ((w6, sigma), 0)) (sixNodeExternalJointDirection k)| := by
  let L := 4 *
    (s0 * ((lam5 2 - lam5 0) * (lam5 2 - lam5 1) *
      (lam5 4 - lam5 3)) * ((lam5 3 - lam5 2) / 2)) / M
  have hbound : L ≤
      |fiveNodeActualExternalReturnedNormalCoefficient
        lam5 eta w5 C0 k| := by
    simpa only [L] using
      fiveNodeActualExternalReturnedNormalCoefficient_upper_abs_lower_bound
        k hord hw5 hrhosigma hb hc hc1 hB hf hf1 hC0 hs0 hM
          hsigma hratio hh hneutral hharmless hfive
  have hL : 0 < L := by
    rcases hord with ⟨h01, h12, h23, h34⟩
    have h02 : lam5 0 < lam5 2 := h01.trans h12
    dsimp [L]
    positivity
  apply abs_pos_of_incident_conormal_lower_bound hL hbound
  exact
    sixNodeExternalReturnedMovingUpperNormalJoint_fderiv_fiveNodeConormal_incidence
      k hsix hfive

end

end ProofProject
