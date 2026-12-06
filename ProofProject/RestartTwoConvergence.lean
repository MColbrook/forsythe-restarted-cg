module

public import ProofProject.TwoStepGlobalConvergence
public import ProofProject.TwoStepTrajectory

@[expose] public section


/-!
# Restart-two convergence in the original Euclidean coordinates

The spectral orbit theorem is transferred through the fixed orthonormal
eigenbasis and packaged in the exact statement-level predicate.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

/-- Forsythe convergence for restart length two. -/
theorem restartTwo_forsytheConvergence : ForsytheConvergenceAt 2 := by
  intro n _hn A b x₀ x hA htraj
  by_cases hterm : Terminates A b x
  · exact Or.inl hterm
  · have hnever : NeverTerminates A b x := by
      intro k hk
      exact hterm ⟨k, hk⟩
    right
    refine ⟨hnever, ?_⟩
    let y : ℕ → RealVector n :=
      spectralResidualTrajectory hA.isHermitian b x
    have hblock : ∀ k,
        IsTwoStepSpectralBlock hA.isHermitian.eigenvalues
          (y k) (y (k + 1)) := by
      intro k
      simpa [y] using
        twoStepTrajectory_isSpectralBlock hA b x₀ x htraj hnever k
    obtain ⟨u, v, hu, hv⟩ :=
      twoStepSpectralOrbit_even_odd_tendsto hA.eigenvalues_pos hblock
    let yₑ : RealVector n := spectralReconstruct hA.isHermitian u
    let yₒ : RealVector n := spectralReconstruct hA.isHermitian v
    have huunit : ∑ i, u i ^ 2 = 1 :=
      sum_sq_eq_one_of_tendsto (fun k ↦ (hblock (2 * k)).1) hu
    have hvunit : ∑ i, v i ^ 2 = 1 :=
      sum_sq_eq_one_of_tendsto (fun k ↦ (hblock (2 * k + 1)).1) hv
    have hyₑunit : euclideanNorm yₑ = 1 := by
      rw [euclideanNorm_spectralReconstruct]
      unfold euclideanNorm dotProduct
      rw [show ∑ i, u i * u i = 1 by simpa [pow_two] using huunit]
      exact Real.sqrt_one
    have hyₒunit : euclideanNorm yₒ = 1 := by
      rw [euclideanNorm_spectralReconstruct]
      unfold euclideanNorm dotProduct
      rw [show ∑ i, v i * v i = 1 by simpa [pow_two] using hvunit]
      exact Real.sqrt_one
    refine ⟨yₑ, yₒ, hyₑunit, hyₒunit, ?_, ?_⟩
    · rw [convergesInEuclideanNorm_spectralCoords_iff hA.isHermitian]
      simp only [yₑ, spectralCoords_spectralReconstruct]
      simpa [y, spectralResidualTrajectory] using
        convergesInEuclideanNorm_of_tendsto_pi hu
    · rw [convergesInEuclideanNorm_spectralCoords_iff hA.isHermitian]
      simp only [yₒ, spectralCoords_spectralReconstruct]
      simpa [y, spectralResidualTrajectory] using
        convergesInEuclideanNorm_of_tendsto_pi hv

end

end ProofProject
