module

public import ProofProject.RestartFourLeadingRegularity
public import ProofProject.VisibleTransverseHopfLinearData

@[expose] public section


/-!
# The certified restart-four nonlinear Hopf seed

This module joins the specified spectral certificate to the actual analytic
seven-dimensional leading field.  It is the finite-dimensional input for the
subsequent periodic-orbit construction.
-/

namespace ProofProject

noncomputable section

/-- An analytic vector field at an equilibrium, together with complete
visible transverse Hopf data for its actual Fréchet derivative. -/
structure AnalyticVisibleHopfPoint (n : ℕ) where
  field : (Fin n → ℝ) → (Fin n → ℝ)
  equilibrium : Fin n → ℝ
  linearData : VisibleTransverseHopfLinearData n
  equilibrium_zero : field equilibrium = 0
  analyticAt : AnalyticAt ℝ field equilibrium
  hasFDerivAt : HasFDerivAt field
    ((linearData.linearization).toLin').toContinuousLinearMap equilibrium

/-- Every specified restart-four certificate supplies a analytic Hopf
point for the nonlinear scalar leading field (with the quadratic coefficients
set to zero, which leaves both the equilibrium and linearisation unchanged). -/
def restartFourAnalyticVisibleHopfPoint
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticVisibleHopfPoint 7 := by
  let field :=
    restartFourLeadingField d (fun _ ↦ 0) (fun _ _ ↦ 0) d.qStar
  let equilibrium := restartFourLeadingEquilibrium d d.qStar
  let linearData := restartFourVisibleTransverseHopfLinearData d hd
  rcases hd with ⟨hminusAnalytic, hplusAnalytic, halphaAnalytic,
    hamplitudeAnalytic, htangentAnalytic, hall, hqStar,
    hleftMargin, hrightMargin, hunique, htrace, hconstant,
    homegaLower, homegaUpper, hcrossing, hvisible⟩
  rcases hall d.qStar hqStar with
    ⟨_hminus, _hplus, _hfactor, _halphaMem, hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hd' : IsRestartFourAlgebraicHopfCertificate d :=
    ⟨hminusAnalytic, hplusAnalytic, halphaAnalytic, hamplitudeAnalytic,
      htangentAnalytic, hall, hqStar, hleftMargin, hrightMargin, hunique,
      htrace, hconstant, homegaLower, homegaUpper, hcrossing, hvisible⟩
  exact
    { field := field
      equilibrium := equilibrium
      linearData := linearData
      equilibrium_zero := by
        simpa only [field, equilibrium] using
          (restartFourLeadingField_equilibrium
            (beta := fun _ ↦ 0) (qTwo := fun _ _ ↦ 0) hcritical)
      analyticAt := by
        simpa only [field, equilibrium] using
          restartFourLeadingField_zeroQuadratic_analyticAt hd'
      hasFDerivAt := by
        simpa only [field, equilibrium, linearData,
          restartFourVisibleTransverseHopfLinearData] using
          restartFourLeadingField_zeroQuadratic_hasFDerivAt hd' }

end

end ProofProject
