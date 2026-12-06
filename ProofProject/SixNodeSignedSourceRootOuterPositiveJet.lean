module

public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingPunctured
public import ProofProject.SixNodeSignedSourceRootOuterFaceVanishing
public import ProofProject.SixNodeWeightRootIncrementExactShear
public import ProofProject.SixNodeSignedEndpointMovingNormalPrincipalSigns

@[expose] public section


/-!
# The root outer-quotient jet on the positive fixed sheet

This module treats normal-crossing factorization before any collision continuation. At a
positive zero-normal state the exact two-block root shear is divided by the
signed-amplitude square factor. The resulting statement is
for the named analytic outer quotient itself and retains the full Fréchet
derivative, not merely one chosen normal direction.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a zero affine factor normal, differentiating evaluation at a moving
root gives coefficientwise affine-normal variation at the fixed root. -/
theorem fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
    {lam w : Fin 6 → ℝ} {W : E → Fin 6 → ℝ} {r : E → ℝ}
    {p v : E} {rho : ℝ}
    (hlam : Function.Injective lam)
    (hW : ContDiffAt ℝ 1 W p) (hr : ContDiffAt ℝ 1 r p)
    (hW0 : W p = w) (hr0 : r p = rho)
    (hUzero : sixNodeExplicitFactorNormal lam w = 0)
    (hreg0 : (finiteMomentGram 3 lam w).det ≠ 0 ∧
      threeStepWeightEnergy lam w ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hreg : ∀ᶠ x in nhds p,
      (finiteMomentGram 3 lam (W x)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W x) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W x))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W x)) ≠ 0) :
    (fderiv ℝ (fun x ↦
      (sixNodeExplicitFactorNormal lam (W x)).eval (r x)) p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval rho := by
  let line := sixNodeCoordinateLine p v
  let z := (fderiv ℝ W p) v
  let dr := (fderiv ℝ r p) v
  have hline : HasDerivAt line v 0 := hasDerivAt_sixNodeCoordinateLine p v
  have hline0 : line 0 = p := by simp [line, sixNodeCoordinateLine]
  have hWline : HasDerivAt (fun s ↦ W (line s)) z 0 := by
    exact (hW.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hrline : HasDerivAt (fun s ↦ r (line s)) dr 0 := by
    exact (hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hlineT : Tendsto line (nhds 0) (nhds p) := by
    simpa only [hline0] using hline.continuousAt.tendsto
  have hregLine := hlineT.eventually hreg
  have haffine : ∀ᶠ s in nhds (0 : ℝ),
      (sixNodeExplicitFactorNormal lam (W (line s))).natDegree ≤ 1 := by
    filter_upwards [hregLine] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hcoeffDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun u ↦ (sixNodeExplicitFactorNormal lam u).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hreg0.1 hreg0.2.1 hreg0.2.2.1 j).differentiableAt (by simp)
  have hmove :=
    hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
      hWline (by simpa [hline0] using hW0)
      hrline (by simpa [hline0] using hr0)
      hUzero haffine hcoeffDiff
  let moving : E → ℝ := fun x ↦
    (sixNodeExplicitFactorNormal lam (W x)).eval (r x)
  have hcoeff (j : Fin 2) : ContDiffAt ℝ 1
      (fun x ↦ (sixNodeExplicitFactorNormal lam (W x)).coeff (j : ℕ)) p := by
    have hout : ContDiffAt ℝ 1
        (fun u ↦ (sixNodeExplicitFactorNormal lam u).coeff (j : ℕ)) w :=
      (contDiffAt_sixNodeExplicitFactorNormal_coeff
        hlam hreg0.1 hreg0.2.1 hreg0.2.2.1 j).of_le (by norm_num)
    have houtW : ContDiffAt ℝ 1
        (fun u ↦ (sixNodeExplicitFactorNormal lam u).coeff (j : ℕ))
        (W p) := by rw [hW0]; exact hout
    exact houtW.comp p hW
  let explicit : E → ℝ := fun x ↦
    (sixNodeExplicitFactorNormal lam (W x)).coeff 1 * r x +
      (sixNodeExplicitFactorNormal lam (W x)).coeff 0
  have hexplicit : ContDiffAt ℝ 1 explicit p :=
    (hcoeff 1).mul hr |>.add (hcoeff 0)
  have hmovingEq : moving =ᶠ[nhds p] explicit := by
    filter_upwards [hreg] with x hx
    exact affinePolynomial_eval_eq_coefficients
      (sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hx.1 hx.2.1 hx.2.2.1 hx.2.2.2) (r x)
  have hmoving : DifferentiableAt ℝ moving p :=
    hexplicit.congr_of_eventuallyEq hmovingEq |>.differentiableAt (by norm_num)
  have hchain : HasDerivAt (fun s ↦ moving (line s))
      ((fderiv ℝ moving p) v) 0 :=
    hmoving.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm
  have heqLine : (fun s ↦ moving (line s)) =
      (fun s ↦ (sixNodeExplicitFactorNormal lam (W (line s))).eval
        (r (line s))) := by rfl
  rw [heqLine] at hchain
  simpa only [moving, z] using hchain.unique hmove

end

end ProofProject
