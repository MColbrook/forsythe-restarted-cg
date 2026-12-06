module

public import RestartedCG.QuarticExampleTwoRestartJetStatement
public import RestartedCG.QuarticExampleLiteralFixedSheetStatement
public import ProofProject.RestartFourExactRescaledReturn

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

/-- Conditions under which the normalized-residual and monic squared-weight
maps describe the same signed restart. The two evaluations correspond to
the shifted positive spectrum and the centered spectral configuration. -/
structure PrescribedRawCanonicalRegular
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 8 → ℝ) : Prop where
  centeredGram : (finiteMomentGram 4 (restartFourSelectedSpectrum d q) w).det ≠ 0
  shiftedGram : (finiteMomentGram 4 (fun i ↦ prescribedParametricNode i q) w).det ≠ 0
  rawGram : (prescribedJointGram (q, w)).det ≠ 0
  centeredEval : (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q) w).eval 0 ≠ 0
  shiftedEval : (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q) w).eval (-5) ≠ 0

/-- The two signed restarts used in (S.4.4) give the same weights as the centered canonical
two-block map used in the scalar chart. -/
def PrescribedRawCanonicalCovariance : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ)
    (qStar omega q : ℝ) (w : Fin 8 → ℝ),
    let d := restartFourDataOf α c v qStar omega
    let w' := generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q) w
    PrescribedRawCanonicalRegular d q w →
    PrescribedRawCanonicalRegular d q w' →
    prescribedJointRawReturn (q, w) = (q, restartFourSelectedSquaredWeightReturn d q w)

end ForsytheCG
