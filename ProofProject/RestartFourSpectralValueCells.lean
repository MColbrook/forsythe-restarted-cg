module

public import ProofProject.RestartFourSpectralBridge

@[expose] public section


/-!
# Scalar-cell assembly of the restart-four spectral invariants

This file factors the reduced Hopf expression through the twelve tangent and
normal cells plus the three elementary completion-factor cells.  Numerical
certificates can therefore bound each shared quantity once and do
the final, cancellation-sensitive assembly in a very small rational DAG.
-/

namespace ProofProject

noncomputable section

def restartFourAmplitudeZeroFromSpectralCellsArithmetic
    (n0 n1 t00 t01 : ℝ) : ℝ :=
  2 * n1 / (n1 * t00 - n0 * t01)

def restartFourAmplitudeOneFromSpectralCellsArithmetic
    (n0 n1 t00 t01 : ℝ) : ℝ :=
  2 * (-n0) / (n1 * t00 - n0 * t01)

def restartFourTraceFromSpectralCellsArithmetic
    (n0 n1 dn0 dn1 t00 t01 t10 t11
      ta00 ta01 ta10 ta11 kappa ell0 ell1 : ℝ) : ℝ :=
  let c0 := restartFourAmplitudeZeroFromSpectralCellsArithmetic n0 n1 t00 t01
  let c1 := restartFourAmplitudeOneFromSpectralCellsArithmetic n0 n1 t00 t01
  let p := c0 * dn0 + c1 * dn1
  let r := c0 * n0
  let de := ell0 - ell1
  let dt := 2 - (c1 * t01 + c0 * t10)
  kappa * p + r * de + dt

def restartFourConstantFromSpectralCellsArithmetic
    (n0 n1 dn0 dn1 t00 t01 t10 t11
      ta00 ta01 ta10 ta11 kappa ell0 ell1 : ℝ) : ℝ :=
  let c0 := restartFourAmplitudeZeroFromSpectralCellsArithmetic n0 n1 t00 t01
  let c1 := restartFourAmplitudeOneFromSpectralCellsArithmetic n0 n1 t00 t01
  let p := c0 * dn0 + c1 * dn1
  let r := c0 * n0
  let g0 := c0 * ta00 + c1 * ta01
  let g1 := c0 * ta10 + c1 * ta11
  let dg := g0 - g1
  let dt := 2 - (c1 * t01 + c0 * t10)
  kappa * (dt * p - r * dg)

def restartFourDiscriminantFromSpectralCellsArithmetic
    (n0 n1 dn0 dn1 t00 t01 t10 t11
      ta00 ta01 ta10 ta11 kappa ell0 ell1 : ℝ) : ℝ :=
  let trace := restartFourTraceFromSpectralCellsArithmetic
    n0 n1 dn0 dn1 t00 t01 t10 t11 ta00 ta01 ta10 ta11
    kappa ell0 ell1
  let constant := restartFourConstantFromSpectralCellsArithmetic
    n0 n1 dn0 dn1 t00 t01 t10 t11 ta00 ta01 ta10 ta11
    kappa ell0 ell1
  trace ^ 2 - 4 * constant

def restartFourHopfFromSpectralCellsArithmetic
    (n0 n1 dn0 dn1 t00 t01 t10 t11
      ta00 ta01 ta10 ta11 kappa ell0 ell1 : ℝ) : ℝ :=
  let trace := restartFourTraceFromSpectralCellsArithmetic
    n0 n1 dn0 dn1 t00 t01 t10 t11 ta00 ta01 ta10 ta11
    kappa ell0 ell1
  let discriminant := restartFourDiscriminantFromSpectralCellsArithmetic
    n0 n1 dn0 dn1 t00 t01 t10 t11 ta00 ta01 ta10 ta11
    kappa ell0 ell1
  trace / 2 - discriminant / 4

lemma restartFourTraceReduced_eq_spectralCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourTraceReducedArithmetic q a h0 h1 x0 x1 =
      restartFourTraceFromSpectralCellsArithmetic
        (restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourDirectNormalPlusArithmetic q a x1)
        (restartFourDirectNormalPlusAlphaDeriv q a x0)
        (restartFourDirectNormalPlusAlphaDeriv q a x1)
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourKappaReducedArithmetic q a h0 h1)
        (restartFourEllReducedArithmetic q a h0 h1 x0)
        (restartFourEllReducedArithmetic q a h0 h1 x1) := by
  rfl

lemma restartFourConstantReduced_eq_spectralCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourConstantReducedArithmetic q a h0 h1 x0 x1 =
      restartFourConstantFromSpectralCellsArithmetic
        (restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourDirectNormalPlusArithmetic q a x1)
        (restartFourDirectNormalPlusAlphaDeriv q a x0)
        (restartFourDirectNormalPlusAlphaDeriv q a x1)
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourKappaReducedArithmetic q a h0 h1)
        (restartFourEllReducedArithmetic q a h0 h1 x0)
        (restartFourEllReducedArithmetic q a h0 h1 x1) := by
  rfl

lemma restartFourDiscriminantReduced_eq_spectralCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourDiscriminantReducedArithmetic q a h0 h1 x0 x1 =
      restartFourDiscriminantFromSpectralCellsArithmetic
        (restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourDirectNormalPlusArithmetic q a x1)
        (restartFourDirectNormalPlusAlphaDeriv q a x0)
        (restartFourDirectNormalPlusAlphaDeriv q a x1)
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourKappaReducedArithmetic q a h0 h1)
        (restartFourEllReducedArithmetic q a h0 h1 x0)
        (restartFourEllReducedArithmetic q a h0 h1 x1) := by
  rw [restartFourDiscriminantReducedArithmetic,
    restartFourDiscriminantFromSpectralCellsArithmetic,
    restartFourTraceReduced_eq_spectralCells,
    restartFourConstantReduced_eq_spectralCells]

lemma restartFourHopfReduced_eq_spectralCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourHopfReducedArithmetic q a h0 h1 x0 x1 =
      restartFourHopfFromSpectralCellsArithmetic
        (restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourDirectNormalPlusArithmetic q a x1)
        (restartFourDirectNormalPlusAlphaDeriv q a x0)
        (restartFourDirectNormalPlusAlphaDeriv q a x1)
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusAlphaDerivArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourKappaReducedArithmetic q a h0 h1)
        (restartFourEllReducedArithmetic q a h0 h1 x0)
        (restartFourEllReducedArithmetic q a h0 h1 x1) := by
  rw [restartFourHopfReducedArithmetic,
    restartFourHopfFromSpectralCellsArithmetic,
    restartFourTraceReduced_eq_spectralCells,
    restartFourDiscriminantReduced_eq_spectralCells]

end

end ProofProject
