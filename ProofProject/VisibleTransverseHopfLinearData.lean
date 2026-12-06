module

public import ProofProject.RestartFourHopfSimplicity

@[expose] public section


/-!
# A interface for visible transverse Hopf linear data

This structure records exactly the finite-dimensional linear information
consumed by the later analytic Hopf reduction. It contains no
existence assertion about a nonlinear periodic orbit.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Complete finite-dimensional linear data at a visible, simple, transverse
Hopf point. -/
structure VisibleTransverseHopfLinearData (n : ℕ) where
  linearization : Matrix (Fin n) (Fin n) ℝ
  frequency : ℝ
  visibleIndex : Fin n
  frequency_pos : 0 < frequency
  pureImaginaryRoots : ∀ eta : ℝ,
    Polynomial.IsRoot
        ((linearization.map Complex.ofRealHom).charpoly)
        ((eta : ℂ) * Complex.I) ↔
      eta = frequency ∨ eta = -frequency
  positiveRootSimple :
    Polynomial.eval ((frequency : ℂ) * Complex.I)
      (derivative ((linearization.map Complex.ofRealHom).charpoly)) ≠ 0
  realPairVisible : ∃ u v : Fin n → ℝ,
    (u ≠ 0 ∨ v ≠ 0) ∧
    linearization.mulVec u = (-frequency) • v ∧
    linearization.mulVec v = frequency • u ∧
    (u visibleIndex ≠ 0 ∨ v visibleIndex ≠ 0)
  crossingSpeed : ℝ
  crossing_ne_zero : crossingSpeed ≠ 0

/-- The scalar rate isolated in the exact characteristic reduction. -/
def restartFourHopfCrossingSpeed (d : RestartFourAlgebraicData) : ℝ :=
  -deriv (restartFourHopfFunctional d) d.qStar /
    (1 + 4 * d.omegaStar ^ 2)

/-- The specified certificate gives the stronger quantitative crossing bound
used. -/
theorem restartFourHopfCrossingSpeed_abs_gt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    97 / 50 < abs (restartFourHopfCrossingSpeed d) := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, _hall, _hqStar, _hleftMargin,
    _hrightMargin, _hunique, _htrace, _hconstant, _homegaLower,
    _homegaUpper, hcrossing, _hvisible⟩
  simpa [restartFourHopfCrossingSpeed] using hcrossing

/-- Every specified restart-four certificate instantiates the complete linear
Hopf interface without an additional spectral or visibility assumption. -/
def restartFourVisibleTransverseHopfLinearData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    VisibleTransverseHopfLinearData 7 where
  linearization := restartFourScalarJacobian d d.qStar
  frequency := d.omegaStar
  visibleIndex := 0
  frequency_pos := restartFourOmegaStar_pos hd
  pureImaginaryRoots := restartFourScalarJacobian_pureImaginary_roots hd
  positiveRootSimple :=
    restartFourScalarJacobian_hopfRoot_derivative_ne_zero hd
  realPairVisible := restartFour_exists_visible_real_hopf_eigenpair hd
  crossingSpeed := restartFourHopfCrossingSpeed d
  crossing_ne_zero := by
    have h := restartFourHopfCrossingSpeed_abs_gt hd
    intro hzero
    rw [hzero, abs_zero] at h
    norm_num at h

end

end ProofProject
