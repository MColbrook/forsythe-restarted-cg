module

public import ProofProject.FiveNodeVirtualFactorChart
public import ProofProject.SixNodeBoundaryFactorCoordinates
public import ProofProject.SixNodeRootValueCoordinates
public import Mathlib.Data.Real.Sign

@[expose] public section


/-!
# The source transverse coordinates on the virtual five-node face

This file fixes the coordinate convention of five-node estimates on the virtual
six-node factor chart. The missing node is adjoined with zero weight, the
recovered quadratic is `(X - theta) (X - alpha)`, and the affine factor
normal is evaluated at those two labelled roots.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The affine completion normal on the virtual six-node realization of a
five-node weight. -/
def fiveNodeVirtualFactorNormal
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ[X] :=
  sixNodeExplicitFactorNormal
    (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w)

/-- Root gap. -/
def fiveNodeVirtualTransverseGap
    (mu : Fin 5 → ℝ) (w : Fin 5 → ℝ) (alpha : ℝ) : ℝ :=
  alpha - fiveNodeCurrentRecoveryPivot mu w

/-- Canonical normal `a = -U(theta)`. -/
def fiveNodeVirtualTransverseA
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  -(fiveNodeVirtualFactorNormal mu alpha w).eval
    (fiveNodeCurrentRecoveryPivot mu w)

/-- Transverse normal `e = -U(alpha)/(alpha-theta)`. -/
def fiveNodeVirtualTransverseE
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  -(fiveNodeVirtualFactorNormal mu alpha w).eval alpha /
    fiveNodeVirtualTransverseGap mu w alpha

/-- The adapted one-sided coordinate `q = sign(alpha-theta) e`. -/
def fiveNodeVirtualTransverseQ
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  Real.sign (fiveNodeVirtualTransverseGap mu w alpha) *
    fiveNodeVirtualTransverseE mu alpha w

theorem fiveNodeVirtualTransverseQ_eq_E_of_pivot_lt
    {mu w : Fin 5 → ℝ} {alpha : ℝ}
    (h : fiveNodeCurrentRecoveryPivot mu w < alpha) :
    fiveNodeVirtualTransverseQ mu alpha w =
      fiveNodeVirtualTransverseE mu alpha w := by
  rw [fiveNodeVirtualTransverseQ]
  simp [fiveNodeVirtualTransverseGap, Real.sign_of_pos (sub_pos.mpr h)]

theorem fiveNodeVirtualTransverseQ_eq_neg_E_of_alpha_lt
    {mu w : Fin 5 → ℝ} {alpha : ℝ}
    (h : alpha < fiveNodeCurrentRecoveryPivot mu w) :
    fiveNodeVirtualTransverseQ mu alpha w =
      -fiveNodeVirtualTransverseE mu alpha w := by
  rw [fiveNodeVirtualTransverseQ]
  simp [fiveNodeVirtualTransverseGap, Real.sign_of_neg (sub_neg.mpr h)]

/-- Exact square division on the actual virtual factor chart. The only analytic
hypotheses are the four moment-system denominators needed to know that the
explicit completion normal is affine. -/
theorem fiveNodeVirtualFactorNormal_eq_transverse_coordinates
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hthetaAlpha : fiveNodeCurrentRecoveryPivot mu w ≠ alpha)
    (hdet : (finiteMomentGram 3
      (fiveNodeVirtualSpectrum mu alpha)
      (fiveNodeVirtualWeight w)).det ≠ 0)
    (henergy : threeStepWeightEnergy
      (fiveNodeVirtualSpectrum mu alpha)
      (fiveNodeVirtualWeight w) ≠ 0)
    (hdetNext : (finiteMomentGram 3
      (fiveNodeVirtualSpectrum mu alpha)
      (threeStepWeightMap (fiveNodeVirtualSpectrum mu alpha)
        (fiveNodeVirtualWeight w))).det ≠ 0)
    (henergyNext : threeStepWeightEnergy
      (fiveNodeVirtualSpectrum mu alpha)
      (threeStepWeightMap (fiveNodeVirtualSpectrum mu alpha)
        (fiveNodeVirtualWeight w)) ≠ 0) :
    let theta := fiveNodeCurrentRecoveryPivot mu w
    let g := alpha - theta
    let a := fiveNodeVirtualTransverseA mu alpha w
    let e := fiveNodeVirtualTransverseE mu alpha w
    fiveNodeVirtualFactorNormal mu alpha w =
      C (a / g) * (X - C alpha) - C e * (X - C theta) := by
  dsimp only
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let g := alpha - theta
  let U := fiveNodeVirtualFactorNormal mu alpha w
  let a := fiveNodeVirtualTransverseA mu alpha w
  let e := fiveNodeVirtualTransverseE mu alpha w
  have hthetaAlpha' : theta ≠ alpha := by
    simpa only [theta] using hthetaAlpha
  have hdegree : U.natDegree ≤ 1 := by
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      (fiveNodeVirtualSpectrum_injective hmu halpha)
      hdet henergy hdetNext henergyNext
  change U = C (a / g) * (X - C alpha) - C e * (X - C theta)
  rw [affinePolynomial_eq_of_two_evals hdegree hthetaAlpha']
  have hfirst : U.eval theta / (theta - alpha) = a / g := by
    dsimp [a, g, theta, U, fiveNodeVirtualTransverseA]
    field_simp [sub_ne_zero.mpr hthetaAlpha,
      sub_ne_zero.mpr hthetaAlpha.symm]
    ring
  have hsecond : U.eval alpha / (alpha - theta) = -e := by
    dsimp [e, g, theta, U, fiveNodeVirtualTransverseE,
      fiveNodeVirtualTransverseGap]
    field_simp [sub_ne_zero.mpr hthetaAlpha,
      sub_ne_zero.mpr hthetaAlpha.symm]
  rw [hfirst, hsecond]
  simp only [map_neg, neg_mul]
  ring

end

end ProofProject
