module

public import ProofProject.SixNodeExternalFiniteMassJointContinuation

@[expose] public section


/-!
# Joint external-coordinate derivatives for the six-node endpoint normal

The base six-node weight and the selected endpoint are allowed to move.
Only the derivative direction is external: its core-weight and endpoint
components vanish.  This is the form needed for compact-uniform continuation
of the one-node Uvarov sign.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Inclusion of an external-mass variation into the joint parameter
space, with zero core-weight and endpoint variation. -/
def sixNodeExternalJointInclusion :
    (κ → ℝ) →L[ℝ] SixNodeExternalReturnPoint κ :=
  (0 : (κ → ℝ) →L[ℝ] SixNodeExternalReturnBase).prod
    (ContinuousLinearMap.id ℝ (κ → ℝ))

/-- The joint coordinate direction corresponding to one external mass. -/
def sixNodeExternalJointDirection (k : κ) :
    SixNodeExternalReturnPoint κ :=
  sixNodeExternalJointInclusion (Pi.single k 1)

/-- On a common joint regular set, every selected external-coordinate
partial of the moving-endpoint returned normal is continuous. -/
theorem continuousOn_sixNodeExternalReturnedNormalJointEval_fderiv_apply
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam)
    {U : Set (SixNodeExternalReturnPoint κ)}
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedJointRegular lam eta p) (k : κ) :
    ContinuousOn
      (fun p ↦ (fderiv ℝ
        (sixNodeExternalReturnedNormalJointEval lam eta) p)
          (sixNodeExternalJointDirection k)) U := by
  intro p hp
  have hC := contDiffAt_sixNodeExternalReturnedNormalJointEval
    eta hlam (hregular p hp)
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : SixNodeExternalReturnPoint κ ↦
        sixNodeExternalJointDirection k) p)
    |>.continuousWithinAt

/-- A joint external partial is exactly the external partial of the fixed
core/endpoint slice.  This holds at arbitrary finite external background,
not only at zero mass. -/
theorem fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (t : ℝ) (E : κ → ℝ)
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedJointRegular
      lam eta ((w, t), E)) (k : κ) :
    (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, t), E)) (sixNodeExternalJointDirection k) =
      (fderiv ℝ
        (sixNodeExternalReturnedNormalChartEval lam eta w t) E)
          (Pi.single k 1) := by
  let embed : (κ → ℝ) → SixNodeExternalReturnPoint κ :=
    fun Z ↦ ((w, t), id Z)
  have hembed : HasFDerivAt embed sixNodeExternalJointInclusion E := by
    simpa only [embed, sixNodeExternalJointInclusion] using
      ((hasFDerivAt_const (x := E) (w, t)).prodMk
        (hasFDerivAt_id E))
  have hjoint : DifferentiableAt ℝ
      (sixNodeExternalReturnedNormalJointEval lam eta) ((w, t), E) :=
    (contDiffAt_sixNodeExternalReturnedNormalJointEval
      eta hlam hregular).differentiableAt (by simp)
  have hchain : HasFDerivAt
      (sixNodeExternalReturnedNormalJointEval lam eta ∘ embed)
      ((fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, t), E)).comp sixNodeExternalJointInclusion) E :=
    hjoint.hasFDerivAt.comp E hembed
  have hfixed : DifferentiableAt ℝ
      (sixNodeExternalReturnedNormalChartEval lam eta w t) E :=
    (contDiffAt_sixNodeExternalReturnedNormalChartEval eta w t hlam
      hregular.2.2).differentiableAt (by simp)
  have heq : sixNodeExternalReturnedNormalChartEval lam eta w t =
      sixNodeExternalReturnedNormalJointEval lam eta ∘ embed := by
    rfl
  have hchainFixed : HasFDerivAt
      (sixNodeExternalReturnedNormalChartEval lam eta w t)
      ((fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, t), E)).comp sixNodeExternalJointInclusion) E := by
    rw [heq]
    exact hchain
  have hlinear := hchainFixed.unique hfixed.hasFDerivAt
  have happ := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦
    L (Pi.single k 1)) hlinear
  simpa only [ContinuousLinearMap.comp_apply,
    sixNodeExternalJointDirection] using happ

/-- At zero external mass, the moving-base external partial is the checked
one-node Uvarov response. -/
theorem fderiv_sixNodeExternalReturnedNormalJointEval_zero_apply_external
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ) (t : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hregularZero : SixNodeExternalReturnedJointRegular
      lam eta ((w, t), 0)) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam (eta k)
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, t), 0)) (sixNodeExternalJointDirection k) =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w zCore).eval t := by
  dsimp only
  calc
    (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, t), 0)) (sixNodeExternalJointDirection k) =
        (fderiv ℝ
          (sixNodeExternalReturnedNormalChartEval lam eta w t) 0)
            (Pi.single k 1) :=
      fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
        eta w t 0 hlam hregularZero k
    _ = _ :=
      fderiv_sixNodeExternalReturnedNormalChartEval_zero_apply_single
        eta k t hlam hw hfixed hregularZero.2.2

end

end ProofProject
