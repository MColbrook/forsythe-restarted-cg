module

public import ProofProject.RestartFourCertificateAssembly
public import ProofProject.RealComplexEigenpair

@[expose] public section


/-!
# Exact spectrum at the certified restart-four Hopf point

The specified certificate records the characteristic reduction and the two
theta identities separately.  This module combines them into the factorized
characteristic polynomial used by the analytic Hopf argument.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- At the selected point the seven scalar eigenvalues are represented by
the real factors `-1`, `1`, `2`, `± i omega`, and `1 ± i omega`. -/
theorem restartFourScalarJacobian_charpoly_at_hopf
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (restartFourScalarJacobian d d.qStar).charpoly =
      (X + C 1) * (X - C 1) * (X - C 2) *
        ((X ^ 2 + C (d.omegaStar ^ 2)) *
          ((X - C 1) ^ 2 + C (d.omegaStar ^ 2))) := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, hqStar, _hleftMargin,
    _hrightMargin, _hunique, htrace, hconstant, _homegaLower,
    _homegaUpper, _hcrossing, _hvisible⟩
  rcases hall d.qStar hqStar with
    ⟨_hminus, _hplus, _hfactor, _halpha, _hcritical, _hcriticalUnique,
      _htangent, _hweights, _hsumP, _hsumQ, _hampZero, _hampOne,
      _hexternal, _hdiscriminant, hcharpoly, _hderivLower, _hderivUpper⟩
  rw [hcharpoly]
  unfold restartFourExpectedCharpoly
  rw [htrace, hconstant]
  simp only [map_neg, map_mul, map_add, map_one, map_ofNat]
  ring

/-- The certified Hopf frequency is strictly positive. -/
theorem restartFourOmegaStar_pos
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    0 < d.omegaStar := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, _hall, _hqStar, _hleftMargin,
    _hrightMargin, _hunique, _htrace, _hconstant, homegaLower,
    _homegaUpper, _hcrossing, _hvisible⟩
  linarith

/-- The certified characteristic factor supplies a nonzero real Hopf pair,
and the specified visibility clause forces a nonzero recovery-root component. -/
theorem restartFour_exists_visible_real_hopf_eigenpair
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∃ u v : Fin 7 → ℝ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      (restartFourScalarJacobian d d.qStar).mulVec u =
        (-d.omegaStar) • v ∧
      (restartFourScalarJacobian d d.qStar).mulVec v =
        d.omegaStar • u ∧
      (u 0 ≠ 0 ∨ v 0 ≠ 0) := by
  let A := restartFourScalarJacobian d d.qStar
  have hfactor := restartFourScalarJacobian_charpoly_at_hopf hd
  have hroot :
      ((A.map Complex.ofRealHom).charpoly).IsRoot
        ((d.omegaStar : ℂ) * Complex.I) := by
    rw [Matrix.charpoly_map, hfactor]
    simp [Polynomial.IsRoot]
    right
    left
    rw [mul_pow]
    simp [show Complex.I ^ 2 = (-1 : ℂ) by
      simpa [pow_two] using Complex.I_mul_I]
  obtain ⟨u, v, hnonzero, hu, hv⟩ :=
    exists_real_hopf_eigenpair_of_complex_charpoly_root
      A d.omegaStar hroot
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, _hall, _hqStar, _hleftMargin,
    _hrightMargin, _hunique, _htrace, _hconstant, _homegaLower,
    _homegaUpper, _hcrossing, hvisible⟩
  have hvis : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    exact hvisible u v hnonzero (by simpa only [A] using hu)
      (by simpa only [A] using hv)
  exact ⟨u, v, hnonzero, by simpa only [A] using hu,
    by simpa only [A] using hv, hvis⟩

end

end ProofProject
