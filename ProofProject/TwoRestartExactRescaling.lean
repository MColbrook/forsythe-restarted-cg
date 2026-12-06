module

public import ProofProject.SpectralDisplacedShadowRealization

@[expose] public section


/-!
# Exact rescaling covariance

This module isolates the smallest exact-map statement needed before the
shadowing theorem. A reconstruction chart defines the rescaled
coordinate return by conjugating the two-block squared-weight map.
The `n^{-1} G + n^{-2} R_n` formula then holds exactly for the displayed
remainder, and covariance transports every coordinate orbit back to one
fixed exact squared-weight map.

The construction supplies this chart from the scalar factor coordinates
together with a uniform `C^1` bound for the exact remainders.
-/

namespace ProofProject

noncomputable section

open Set

/-- The two-block squared-weight return at a fixed, possibly
displaced, source-family parameter. -/
def spectralExactSquaredWeightReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : Fin (r + 4) → ℝ) : Fin (r + 4) → ℝ :=
  generalSquaredWeightMap r (source.spectrumAt q)
    (generalSquaredWeightMap r (source.spectrumAt q) w)

/-- An exact reconstruction/coordinate chart at every physical tail index.
The second inverse law is required only on the return of a
reconstructed point, which is the exact domain needed for covariance. -/
structure TwoRestartCoordinateReconstruction
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) where
  reconstruct : ℕ →
    (Fin (r + 3) → ℝ) → Fin (r + 4) → ℝ
  coordinates : ℕ →
    (Fin (r + 4) → ℝ) → Fin (r + 3) → ℝ
  coordinates_reconstruct : ∀ n z,
    coordinates n (reconstruct n z) = z
  return_reconstruct_coordinates : ∀ n z,
    reconstruct (n + 1)
        (coordinates (n + 1)
          (spectralExactSquaredWeightReturn source q
            (reconstruct n z))) =
      spectralExactSquaredWeightReturn source q (reconstruct n z)

/-- Conjugate the one fixed exact map by the changing physical
scales at indices `n` and `n+1`. -/
def TwoRestartCoordinateReconstruction.rescaledReturn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartCoordinateReconstruction source q)
    (n : ℕ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  chart.coordinates (n + 1)
    (spectralExactSquaredWeightReturn source q
      (chart.reconstruct n z))

/-- The exact remainder obtained after subtracting the retained leading
field and multiplying by `n^2`. Uniform boundedness of this expression and
its first derivative is the nontrivial weighted-Taylor claim. -/
def TwoRestartCoordinateReconstruction.remainder
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartCoordinateReconstruction source q)
    (n : ℕ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  ((n : ℝ) ^ 2) •
    (chart.rescaledReturn n z - z -
      (n : ℝ)⁻¹ •
        scalarHopfLeadingField source.restart_ge_two
          source.P source.Q source.C0 source.germ (q, z))

/-- Two-restart expansion is an exact algebraic identity once the remainder is defined;
all analytic content is in its uniform `C^1` bound. -/
theorem TwoRestartCoordinateReconstruction.rescaledReturn_eq_euler_add_remainder
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartCoordinateReconstruction source q)
    {n : ℕ} (hn : 1 ≤ n) (z : Fin (r + 3) → ℝ) :
    chart.rescaledReturn n z =
      z + (n : ℝ)⁻¹ •
          scalarHopfLeadingField source.restart_ge_two
            source.P source.Q source.C0 source.germ (q, z) +
        ((n : ℝ) ^ 2)⁻¹ • chart.remainder n z := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  ext i
  simp only [TwoRestartCoordinateReconstruction.remainder,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hn0]
  ring

/-- Exact covariance in the Euler-plus-remainder presentation. Hence any
coordinate orbit of the rescaled maps reconstructs to an orbit of one fixed
two-block squared-weight return. -/
theorem TwoRestartCoordinateReconstruction.exactReturn_reconstruct_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartCoordinateReconstruction source q)
    {n : ℕ} (hn : 1 ≤ n) (z : Fin (r + 3) → ℝ) :
    spectralExactSquaredWeightReturn source q
        (chart.reconstruct n z) =
      chart.reconstruct (n + 1)
        (z + (n : ℝ)⁻¹ •
            scalarHopfLeadingField source.restart_ge_two
              source.P source.Q source.C0 source.germ (q, z) +
          ((n : ℝ) ^ 2)⁻¹ • chart.remainder n z) := by
  rw [← chart.rescaledReturn_eq_euler_add_remainder hn z]
  exact (chart.return_reconstruct_coordinates n z).symm

/-- The uniform weighted-Taylor estimate required by the shadowing construction, stated on one
fixed coordinate neighbourhood. -/
def TwoRestartCoordinateReconstruction.HasUniformC1RemainderOn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (chart : TwoRestartCoordinateReconstruction source q)
    (N : ℕ) (V : Set (Fin (r + 3) → ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    ContDiffOn ℝ 1 (chart.remainder n) V ∧
      ∀ z ∈ V,
        ‖chart.remainder n z‖ ≤ C ∧
        ‖fderiv ℝ (chart.remainder n) z‖ ≤ C

/-- The smallest complete input for nonhyperbolic shadowing: an exact
coordinate reconstruction plus one neighbourhood of the chosen periodic
orbit on which the remainders have a uniform first-derivative bound. -/
structure TwoRestartRescalingCompatibility
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) where
  chart : TwoRestartCoordinateReconstruction source
    periodic.orbitParameter
  initialIndex : ℕ
  initialIndex_pos : 1 ≤ initialIndex
  neighborhood : Set (Fin (r + 3) → ℝ)
  periodic_orbit_mem : ∀ t : ℝ,
    source.germ.equilibrium source.restart_ge_two periodic.orbitParameter +
        periodicUnitCurveExtension
          (periodic.branch.picardProfile periodic.amplitude) t ∈ neighborhood
  uniform_remainder :
    chart.HasUniformC1RemainderOn initialIndex neighborhood

end

end ProofProject
