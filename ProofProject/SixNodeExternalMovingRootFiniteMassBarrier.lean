module

public import ProofProject.SixNodeExternalFiniteMassJointEndpointSigns
public import ProofProject.SixNodeQuadraticRoots
public import ProofProject.SixNodeRootValueBarrier

@[expose] public section


/-!
# Finite external mass evaluated at the returned roots

The endpoint in the six-node one-crossing recurrence is not an independent
parameter: it is the corresponding root of the returned recovered
quadratic. This module gives that exact composite. At a fixed sheet
the returned affine normal vanishes, so differentiating the moving root
contributes no first-order term; the external coordinate derivative is
therefore exactly the endpoint response already computed in the normal derivative.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Free coefficients of the recovered quadratic of the returned
six-node core. -/
def sixNodeExternalReturnedQuadraticCoefficientsJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : Fin 2 → ℝ :=
  sixNodeExplicitRecoveredQuadraticCoefficients lam
    (sixNodeExternalReturnedCoreJointChart lam eta p)

/-- Affine-normal coefficients of the returned six-node core. -/
def sixNodeExternalReturnedNormalCoefficientsJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : Fin 2 → ℝ :=
  sixNodeExplicitFactorNormalCoefficients lam
    (sixNodeExternalReturnedCoreJointChart lam eta p)

/-- The lower root of the returned recovered quadratic. -/
def sixNodeExternalReturnedLowerRootJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeExternalReturnedQuadraticCoefficientsJoint lam eta p)

/-- The upper root of the returned recovered quadratic. -/
def sixNodeExternalReturnedUpperRootJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeExternalReturnedQuadraticCoefficientsJoint lam eta p)

/-- Intrinsic returned lower normal, evaluated at the moved lower root. -/
def sixNodeExternalReturnedMovingLowerNormalJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  (sixNodeExplicitFactorNormalJointEval lam ∘
    (fun q : SixNodeExternalReturnPoint κ ↦
      (sixNodeExternalReturnedCoreJointChart lam eta q,
        sixNodeExternalReturnedLowerRootJoint lam eta q))) p

/-- Intrinsic returned upper normal, evaluated at the moved upper root. -/
def sixNodeExternalReturnedMovingUpperNormalJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  (sixNodeExplicitFactorNormalJointEval lam ∘
    (fun q : SixNodeExternalReturnPoint κ ↦
      (sixNodeExternalReturnedCoreJointChart lam eta q,
        sixNodeExternalReturnedUpperRootJoint lam eta q))) p

/-- Joint regularity together with separation of the two returned roots. -/
def SixNodeExternalReturnedMovingRootRegular
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : Prop :=
  SixNodeExternalReturnedJointRegular lam eta p ∧
    sixNodeQuadraticDiscriminant
      (sixNodeExternalReturnedQuadraticCoefficientsJoint lam eta p) ≠ 0

theorem sixNodeExternalReturnedMovingLowerNormalJoint_eq_comp
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) :
    sixNodeExternalReturnedMovingLowerNormalJoint lam eta =
      sixNodeExplicitFactorNormalJointEval lam ∘
        (fun p : SixNodeExternalReturnPoint κ ↦
          (sixNodeExternalReturnedCoreJointChart lam eta p,
            sixNodeExternalReturnedLowerRootJoint lam eta p)) := by
  rfl

theorem sixNodeExternalReturnedMovingUpperNormalJoint_eq_comp
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) :
    sixNodeExternalReturnedMovingUpperNormalJoint lam eta =
      sixNodeExplicitFactorNormalJointEval lam ∘
        (fun p : SixNodeExternalReturnPoint κ ↦
          (sixNodeExternalReturnedCoreJointChart lam eta p,
            sixNodeExternalReturnedUpperRootJoint lam eta p)) := by
  rfl

private theorem contDiffAt_returnedQuadraticCoefficientsJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedJointRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedQuadraticCoefficientsJoint lam eta) p := by
  have hchart :=
    contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hregular
  rw [contDiffAt_pi]
  intro j
  exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff hlam
      hregular.2.2.2.2.1 hregular.2.2.2.2.2.1 (j : ℕ)).comp p hchart

private theorem contDiffAt_returnedNormalCoefficientsJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedJointRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedNormalCoefficientsJoint lam eta) p := by
  have hchart :=
    contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hregular
  rw [contDiffAt_pi]
  intro j
  exact (contDiffAt_sixNodeExplicitFactorNormal_coeff hlam
      hregular.2.2.2.2.1 hregular.2.2.2.2.2.1
        hregular.2.2.2.2.2.2 j).comp p hchart

/-- The lower returned root is smooth wherever the joint return chart is
regular and the returned quadratic has two separated roots. -/
theorem contDiffAt_sixNodeExternalReturnedLowerRootJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedLowerRootJoint lam eta) p := by
  exact (contDiffAt_sixNodeLowerRootOfCoefficients hregular.2).comp p
    (contDiffAt_returnedQuadraticCoefficientsJoint eta hlam hregular.1)

/-- The upper returned root is smooth on the same separated regular locus. -/
theorem contDiffAt_sixNodeExternalReturnedUpperRootJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedUpperRootJoint lam eta) p := by
  exact (contDiffAt_sixNodeUpperRootOfCoefficients hregular.2).comp p
    (contDiffAt_returnedQuadraticCoefficientsJoint eta hlam hregular.1)

/-- Moving-root regularity is independent of the endpoint coordinate of
the joint parameter: both the returned chart and its discriminant depend
only on the core weight and the external masses. -/
theorem sixNodeExternalReturnedMovingRootRegular_endpoint_iff
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (E : κ → ℝ) (t s : ℝ) :
    SixNodeExternalReturnedMovingRootRegular lam eta ((w, t), E) ↔
      SixNodeExternalReturnedMovingRootRegular lam eta ((w, s), E) := by
  rfl

/-- The intrinsic moving-lower-root returned normal is smooth on the
separated joint regular locus. -/
theorem contDiffAt_sixNodeExternalReturnedMovingLowerNormalJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p := by
  have hK := contDiffAt_returnedQuadraticCoefficientsJoint
    eta hlam hregular.1
  have hroot : ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedLowerRootJoint lam eta) p :=
    contDiffAt_sixNodeExternalReturnedLowerRootJoint eta hlam hregular
  have hpair : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint κ ↦
        (sixNodeExternalReturnedCoreJointChart lam eta q,
          sixNodeExternalReturnedLowerRootJoint lam eta q)) p :=
    (contDiffAt_sixNodeExternalReturnedCoreJointChart
      lam eta hregular.1).prodMk hroot
  have houter : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalJointEval lam)
      (sixNodeExternalReturnedCoreJointChart lam eta p,
        sixNodeExternalReturnedLowerRootJoint lam eta p) := by
    exact contDiffAt_sixNodeExplicitFactorNormal_jointEval hlam
      hregular.1.2.2.2.2.1 hregular.1.2.2.2.2.2.1
        hregular.1.2.2.2.2.2.2
  have hcomp : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalJointEval lam ∘
        (fun q : SixNodeExternalReturnPoint κ ↦
          (sixNodeExternalReturnedCoreJointChart lam eta q,
            sixNodeExternalReturnedLowerRootJoint lam eta q))) p :=
    houter.comp p hpair
  rw [sixNodeExternalReturnedMovingLowerNormalJoint_eq_comp]
  exact hcomp

/-- The intrinsic moving-upper-root returned normal is smooth on the same
locus. -/
theorem contDiffAt_sixNodeExternalReturnedMovingUpperNormalJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p := by
  have hK := contDiffAt_returnedQuadraticCoefficientsJoint
    eta hlam hregular.1
  have hroot : ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedUpperRootJoint lam eta) p :=
    contDiffAt_sixNodeExternalReturnedUpperRootJoint eta hlam hregular
  have hpair : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint κ ↦
        (sixNodeExternalReturnedCoreJointChart lam eta q,
          sixNodeExternalReturnedUpperRootJoint lam eta q)) p :=
    (contDiffAt_sixNodeExternalReturnedCoreJointChart
      lam eta hregular.1).prodMk hroot
  have houter : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalJointEval lam)
      (sixNodeExternalReturnedCoreJointChart lam eta p,
        sixNodeExternalReturnedUpperRootJoint lam eta p) := by
    exact contDiffAt_sixNodeExplicitFactorNormal_jointEval hlam
      hregular.1.2.2.2.2.1 hregular.1.2.2.2.2.2.1
        hregular.1.2.2.2.2.2.2
  have hcomp : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalJointEval lam ∘
        (fun q : SixNodeExternalReturnPoint κ ↦
          (sixNodeExternalReturnedCoreJointChart lam eta q,
            sixNodeExternalReturnedUpperRootJoint lam eta q))) p :=
    houter.comp p hpair
  rw [sixNodeExternalReturnedMovingUpperNormalJoint_eq_comp]
  exact hcomp

/-! ## Fixed-sheet base values -/

theorem sixNodeExternalReturnedCoreJointChart_zero_of_fixedSheet
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ) (t : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeExternalReturnedCoreJointChart lam eta ((w, t), 0) = w := by
  change sixNodeExternalReturnedCoreChart lam eta w 0 = w
  have hmass : sixNodeExternalSingleMass k 0 = (0 : κ → ℝ) := by
    funext j
    simp [sixNodeExternalSingleMass]
  rw [← hmass,
    sixNodeExternalReturnedCoreChart_singleMass_eq_oneExternal]
  exact sixNodeOneExternalReturnedCoreChart_zero (eta k) hlam hw hfixed

theorem sixNodeExternalReturnedLowerRootJoint_zero_of_fixedSheet
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ)
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeExternalReturnedLowerRootJoint lam eta ((w, rho), 0) = rho := by
  unfold sixNodeExternalReturnedLowerRootJoint
    sixNodeExternalReturnedQuadraticCoefficientsJoint
  rw [sixNodeExternalReturnedCoreJointChart_zero_of_fixedSheet
    eta k rho hlam hw hfixed]
  apply sixNodeLowerRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  · exact hrs

theorem sixNodeExternalReturnedUpperRootJoint_zero_of_fixedSheet
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ)
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeExternalReturnedUpperRootJoint lam eta ((w, sigma), 0) = sigma := by
  unfold sixNodeExternalReturnedUpperRootJoint
    sixNodeExternalReturnedQuadraticCoefficientsJoint
  rw [sixNodeExternalReturnedCoreJointChart_zero_of_fixedSheet
    eta k sigma hlam hw hfixed]
  apply sixNodeUpperRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  · exact hrs

end

end ProofProject
