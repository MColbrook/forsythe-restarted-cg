module

public import ProofProject.CanonicalPositiveShift
public import ProofProject.PeriodicSquaredWeightShadow

@[expose] public section


/-!
# Periodic squared-weight shadows on centred spectra

The analytic Hopf and shadowing construction naturally uses centred spectral
nodes.  This interface records exactly that output.  The checked translation
lemmas convert it, without any additional analytic hypothesis, to the
positive-spectrum interface consumed by the diagonal-CG reconstruction.
-/

namespace ProofProject

noncomputable section

open Filter

/-- A positive exact two-block orbit in weights on a centred spectrum,
together with one shift making every spectral node positive. -/
structure CenteredCanonicalPeriodicShadow (s : ℕ) where
  restart_pos : 0 < s
  lam : Fin (s + 4) → ℝ
  shift : ℝ
  evenWeight : ℕ → Fin (s + 4) → ℝ
  spectrum_injective : Function.Injective lam
  shifted_spectrum_pos : ∀ i, 0 < lam i + shift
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

/-- Translate a centred periodic shadow to a positive spectrum.  Both exact
weight updates are unchanged because the common residual normalization
factor cancels. -/
def CenteredCanonicalPeriodicShadow.toPositiveShadow
    {s : ℕ} (data : CenteredCanonicalPeriodicShadow s) :
    PositiveCanonicalPeriodicShadow s := by
  let shiftedLam : Fin (s + 4) → ℝ := fun i ↦ data.lam i + data.shift
  let oddWeight : ℕ → Fin (s + 4) → ℝ := fun k ↦
    generalSquaredWeightMap s data.lam (data.evenWeight k)
  have hshiftInjective : Function.Injective shiftedLam := by
    intro i j hij
    exact data.spectrum_injective (add_right_cancel hij)
  have hoddPos (k : ℕ) (i : Fin (s + 4)) : 0 < oddWeight k i := by
    exact generalSquaredWeightMap_pos
      (data.even_weight_pos k) (data.even_factor_ne k) i
  have hmapEven (k : ℕ) :
      generalSquaredWeightMap s shiftedLam (data.evenWeight k) =
        oddWeight k := by
    exact generalSquaredWeightMap_add_shift data.restart_pos
      data.spectrum_injective (data.even_weight_pos k)
      data.shifted_spectrum_pos (data.even_monic_zero_ne k)
      (data.even_factor_ne k)
  have hmapOdd (k : ℕ) :
      generalSquaredWeightMap s shiftedLam (oddWeight k) =
        generalSquaredWeightMap s data.lam (oddWeight k) := by
    exact generalSquaredWeightMap_add_shift data.restart_pos
      data.spectrum_injective (hoddPos k)
      data.shifted_spectrum_pos (data.odd_monic_zero_ne k)
      (data.odd_factor_ne k)
  exact
    { lam := shiftedLam
      evenWeight := data.evenWeight
      spectrum_pos := data.shifted_spectrum_pos
      spectrum_injective := hshiftInjective
      even_weight_pos := data.even_weight_pos
      even_weight_sum := data.even_weight_sum
      even_monic_zero_ne := fun k ↦
        canonicalMonicPolynomial_shift_eval_zero_ne data.restart_pos
          data.spectrum_injective (data.even_weight_pos k)
          data.shifted_spectrum_pos
      even_factor_ne := fun k i ↦
        canonicalResidualPolynomial_eval_add_shift_ne_zero data.restart_pos
          data.spectrum_injective (data.even_weight_pos k)
          data.shifted_spectrum_pos (data.even_monic_zero_ne k)
          (data.even_factor_ne k) i
      odd_monic_zero_ne := by
        intro k
        rw [hmapEven k]
        exact canonicalMonicPolynomial_shift_eval_zero_ne data.restart_pos
          data.spectrum_injective (hoddPos k)
          data.shifted_spectrum_pos
      odd_factor_ne := by
        intro k i
        rw [hmapEven k]
        exact canonicalResidualPolynomial_eval_add_shift_ne_zero
          data.restart_pos data.spectrum_injective (hoddPos k)
          data.shifted_spectrum_pos (data.odd_monic_zero_ne k)
          (data.odd_factor_ne k) i
      return_step := by
        intro k
        rw [hmapEven k, hmapOdd k]
        exact data.return_step k
      initialIndex := data.initialIndex
      visibleIndex := data.visibleIndex
      profile := data.profile
      profile_continuous := data.profile_continuous
      period := data.period
      phaseA := data.phaseA
      phaseB := data.phaseB
      period_pos := data.period_pos
      profile_periodic := data.profile_periodic
      distinct_phases := data.distinct_phases
      coordinate_shadow := data.coordinate_shadow }

theorem CenteredCanonicalPeriodicShadow.hasDiagonalForsytheCounterexample
    {s : ℕ} (data : CenteredCanonicalPeriodicShadow s) :
    HasDiagonalForsytheCounterexample s :=
  data.toPositiveShadow.hasDiagonalForsytheCounterexample

end

end ProofProject
