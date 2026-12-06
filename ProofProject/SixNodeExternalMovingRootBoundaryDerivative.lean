module

public import ProofProject.SixNodeExternalMovingRootDerivative

@[expose] public section


/-!
# Moving-root differentiation at a boundary fixed point

The moving-root chain rule does not use positivity of the six core weights.
Positivity was only used by the original interior wrapper to establish the
three base identities. This module exposes the boundary-safe form in which
those identities are hypotheses. It is the differential part of the
six-to-five incidence: once the returned core and returned root agree
with their base values and the affine normal vanishes, motion of the root
contributes no first-order term.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Boundary fixed-sheet base identities -/

/-- The explicit affine factor normal vanishes whenever the canonical cubic
product is on the fixed sheet and the recovered quadratic is the displayed
monic root pair.  No positivity of the weights is used. -/
theorem sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)) :
    sixNodeExplicitFactorNormal lam w = 0 := by
  let D := sixNodeNodalPolynomial lam
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let H := threeStepWeightEnergy lam w
  let G := sixNodeExplicitFactorProduct lam w
  have hKmonic : Polynomial.IsMonicOfDegree K 2 := by
    dsimp [K]
    rw [hK]
    exact sixNodeAffineSecondKind_isMonicOfDegree rho sigma
  have hRdeg : (Polynomial.C H * K).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le H K).trans hKmonic.natDegree_eq.le
  have hfactor : G = D * K + Polynomial.C H * K := by
    calc
      G = K * (sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w)) := by
        dsimp [G, K, sixNodeExplicitFactorProduct]
        ring
      _ = K * (D + Polynomial.C H) := by
        rw [hfixed]
      _ = D * K + Polynomial.C H * K := by ring
  have hquot : sixNodeExplicitFactorQuotient lam w = K := by
    exact sixNodeMonicSexticTopQuotient_eq_of_factor
      (sixNodeNodalPolynomial_isMonicOfDegree lam) hKmonic hRdeg hfactor
  unfold sixNodeExplicitFactorNormal
  rw [hquot]
  exact sub_self K

/-- If the returned core has its base value, a displayed separated root pair
identifies the lower returned root even on a support face. -/
theorem sixNodeExternalReturnedLowerRootJoint_zero_of_core_and_rootPair
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) {rho sigma : ℝ}
    (hcore :
      sixNodeExternalReturnedCoreJointChart lam eta ((w, rho), 0) = w)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeExternalReturnedLowerRootJoint lam eta ((w, rho), 0) = rho := by
  unfold sixNodeExternalReturnedLowerRootJoint
    sixNodeExternalReturnedQuadraticCoefficientsJoint
  rw [hcore]
  apply sixNodeLowerRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  · exact hrs

/-- Upper-root counterpart of the preceding boundary identity. -/
theorem sixNodeExternalReturnedUpperRootJoint_zero_of_core_and_rootPair
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) {rho sigma : ℝ}
    (hcore :
      sixNodeExternalReturnedCoreJointChart lam eta ((w, sigma), 0) = w)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeExternalReturnedUpperRootJoint lam eta ((w, sigma), 0) = sigma := by
  unfold sixNodeExternalReturnedUpperRootJoint
    sixNodeExternalReturnedQuadraticCoefficientsJoint
  rw [hcore]
  apply sixNodeUpperRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  · exact hrs

/-- Boundary-safe lower-root version of the moving-root/fixed-endpoint
derivative identity. -/
theorem fderiv_sixNodeExternalReturnedMovingLowerNormalJoint_eq_fixed_of_base
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ) {rho : ℝ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0))
    (hcore :
      sixNodeExternalReturnedCoreJointChart lam eta ((w, rho), 0) = w)
    (hroot :
      sixNodeExternalReturnedLowerRootJoint lam eta ((w, rho), 0) = rho)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0) :
    (fderiv ℝ (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k) =
      (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k) := by
  let x : SixNodeExternalReturnPoint κ := ((w, rho), 0)
  let d : SixNodeExternalReturnPoint κ := sixNodeExternalJointDirection k
  let V := sixNodeExternalReturnedCoreJointChart lam eta
  let r := sixNodeExternalReturnedLowerRootJoint lam eta
  let t : SixNodeExternalReturnPoint κ → ℝ := fun q ↦ q.1.2
  let G := sixNodeExplicitFactorNormalJointEval lam
  have hV : DifferentiableAt ℝ V x :=
    (contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hregular.1)
      |>.differentiableAt (by simp)
  have hr : DifferentiableAt ℝ r x :=
    (contDiffAt_sixNodeExternalReturnedLowerRootJoint eta hlam hregular)
      |>.differentiableAt (by simp)
  have ht : DifferentiableAt ℝ t x := by
    dsimp [t]
    fun_prop
  have hVx : V x = w := by simpa [V, x] using hcore
  have hrx : r x = rho := by simpa [r, x] using hroot
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.1
  have hH : threeStepWeightEnergy lam w ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.2.1
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.2.2
  have hGbase : DifferentiableAt ℝ G (w, rho) :=
    (contDiffAt_sixNodeExplicitFactorNormal_jointEval
      (p := (w, rho)) (lam := lam) hlam hdet hH hdetNext)
      |>.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G (V x, r x) := by
    rw [hVx, hrx]
    exact hGbase
  have hvertical : ∀ a : ℝ,
      (fderiv ℝ G (V x, r x)) (0, a) = 0 := by
    intro a
    rw [hVx, hrx]
    exact fderiv_sixNodeExplicitFactorNormalJointEval_vertical_eq_zero
      hGbase hnormal a
  have hdt : (fderiv ℝ t x) d = 0 := by
    simpa only [t, x, d] using
      fderiv_sixNodeExternal_endpoint_apply_jointDirection w rho 0 k
  have hresponse := fderiv_comp_prod_eq_of_second_tangent_zero
    hV hr ht hrx hdt hG hvertical
  have hmoveFn :
      sixNodeExternalReturnedMovingLowerNormalJoint lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, r q)) := by
    simpa only [G, V, r] using
      sixNodeExternalReturnedMovingLowerNormalJoint_eq_comp lam eta
  have hfixedFn :
      sixNodeExternalReturnedNormalJointEval lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, t q)) := by
    simpa only [G, V, t] using
      sixNodeExternalReturnedNormalJointEval_eq_comp lam eta
  rw [hmoveFn, hfixedFn]
  simpa only [x, d] using hresponse

/-- Boundary-safe upper-root version of the same identity. -/
theorem fderiv_sixNodeExternalReturnedMovingUpperNormalJoint_eq_fixed_of_base
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ) {sigma : ℝ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, sigma), 0))
    (hcore :
      sixNodeExternalReturnedCoreJointChart lam eta ((w, sigma), 0) = w)
    (hroot :
      sixNodeExternalReturnedUpperRootJoint lam eta ((w, sigma), 0) = sigma)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0) :
    (fderiv ℝ (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k) =
      (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k) := by
  let x : SixNodeExternalReturnPoint κ := ((w, sigma), 0)
  let d : SixNodeExternalReturnPoint κ := sixNodeExternalJointDirection k
  let V := sixNodeExternalReturnedCoreJointChart lam eta
  let r := sixNodeExternalReturnedUpperRootJoint lam eta
  let t : SixNodeExternalReturnPoint κ → ℝ := fun q ↦ q.1.2
  let G := sixNodeExplicitFactorNormalJointEval lam
  have hV : DifferentiableAt ℝ V x :=
    (contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hregular.1)
      |>.differentiableAt (by simp)
  have hr : DifferentiableAt ℝ r x :=
    (contDiffAt_sixNodeExternalReturnedUpperRootJoint eta hlam hregular)
      |>.differentiableAt (by simp)
  have ht : DifferentiableAt ℝ t x := by
    dsimp [t]
    fun_prop
  have hVx : V x = w := by simpa [V, x] using hcore
  have hrx : r x = sigma := by simpa [r, x] using hroot
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.1
  have hH : threeStepWeightEnergy lam w ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.2.1
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.2.2
  have hGbase : DifferentiableAt ℝ G (w, sigma) :=
    (contDiffAt_sixNodeExplicitFactorNormal_jointEval
      (p := (w, sigma)) (lam := lam) hlam hdet hH hdetNext)
      |>.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G (V x, r x) := by
    rw [hVx, hrx]
    exact hGbase
  have hvertical : ∀ a : ℝ,
      (fderiv ℝ G (V x, r x)) (0, a) = 0 := by
    intro a
    rw [hVx, hrx]
    exact fderiv_sixNodeExplicitFactorNormalJointEval_vertical_eq_zero
      hGbase hnormal a
  have hdt : (fderiv ℝ t x) d = 0 := by
    simpa only [t, x, d] using
      fderiv_sixNodeExternal_endpoint_apply_jointDirection w sigma 0 k
  have hresponse := fderiv_comp_prod_eq_of_second_tangent_zero
    hV hr ht hrx hdt hG hvertical
  have hmoveFn :
      sixNodeExternalReturnedMovingUpperNormalJoint lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, r q)) := by
    simpa only [G, V, r] using
      sixNodeExternalReturnedMovingUpperNormalJoint_eq_comp lam eta
  have hfixedFn :
      sixNodeExternalReturnedNormalJointEval lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, t q)) := by
    simpa only [G, V, t] using
      sixNodeExternalReturnedNormalJointEval_eq_comp lam eta
  rw [hmoveFn, hfixedFn]
  simpa only [x, d] using hresponse

end

end ProofProject
