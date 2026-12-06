module

public import ProofProject.PeriodicShadowNonconvergence

@[expose] public section


/-!
# Exact squared-weight shadows of periodic profiles

Covariance of the weight chart transfers harmonic-time shadowing of a Hopf orbit
to the squared weights. A nonconstant weight profile then gives nonconvergence.
-/

namespace ProofProject

noncomputable section

open Filter

/-- A positive exact two-block squared-weight orbit whose visible coordinate
shadows a nonconstant continuous periodic profile in harmonic time. -/
structure PositiveCanonicalPeriodicShadow (s : ℕ) where
  lam : Fin (s + 4) → ℝ
  evenWeight : ℕ → Fin (s + 4) → ℝ
  spectrum_pos : ∀ i, 0 < lam i
  spectrum_injective : Function.Injective lam
  even_weight_pos : ∀ k i, 0 < evenWeight k i
  even_weight_sum : ∀ k, ∑ i, evenWeight k i = 1
  even_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial s lam (evenWeight k)).eval 0 ≠ 0
  even_factor_ne : ∀ k i,
    (canonicalResidualPolynomial s lam (evenWeight k)).eval (lam i) ≠ 0
  odd_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial s lam
      (generalSquaredWeightMap s lam (evenWeight k))).eval 0 ≠ 0
  odd_factor_ne : ∀ k i,
    (canonicalResidualPolynomial s lam
      (generalSquaredWeightMap s lam (evenWeight k))).eval (lam i) ≠ 0
  return_step : ∀ k,
    evenWeight (k + 1) =
      generalSquaredWeightMap s lam
        (generalSquaredWeightMap s lam (evenWeight k))
  initialIndex : ℕ
  visibleIndex : Fin (s + 4)
  profile : ℝ → ℝ
  profile_continuous : Continuous profile
  period : ℝ
  phaseA : ℝ
  phaseB : ℝ
  period_pos : 0 < period
  profile_periodic : Function.Periodic profile period
  distinct_phases : profile phaseA ≠ profile phaseB
  coordinate_shadow : Tendsto
    (fun k ↦ evenWeight k visibleIndex -
      profile (harmonicMeshTime initialIndex k)) atTop (nhds 0)

/-- The periodic-shadow interface supplies the minimal exact return orbit. -/
def PositiveCanonicalPeriodicShadow.toReturnOrbit
    {s : ℕ} (data : PositiveCanonicalPeriodicShadow s) :
    PositiveCanonicalSquaredWeightReturnOrbit s where
  lam := data.lam
  evenWeight := data.evenWeight
  spectrum_pos := data.spectrum_pos
  spectrum_injective := data.spectrum_injective
  even_weight_pos := data.even_weight_pos
  even_weight_sum := data.even_weight_sum
  even_monic_zero_ne := data.even_monic_zero_ne
  even_factor_ne := data.even_factor_ne
  odd_monic_zero_ne := data.odd_monic_zero_ne
  odd_factor_ne := data.odd_factor_ne
  return_step := data.return_step
  even_weight_nonconvergent :=
    not_exists_tendsto_pi_of_harmonic_periodic_coordinate_shadow
      data.profile_continuous data.period_pos data.profile_periodic
      data.coordinate_shadow data.distinct_phases

theorem PositiveCanonicalPeriodicShadow.hasDiagonalForsytheCounterexample
    {s : ℕ} (data : PositiveCanonicalPeriodicShadow s) :
    HasDiagonalForsytheCounterexample s :=
  data.toReturnOrbit.toOrbit.hasDiagonalForsytheCounterexample

end

end ProofProject
