module

public import ProofProject.ThreeStepTrajectory
public import ProofProject.ThreeStepDynamics
public import ProofProject.TwoStepGlobalConvergence

@[expose] public section


/-!
# Reduction of restart-three Forsythe convergence to the spectral orbit theorem

This file keeps the final transfer back to Euclidean coordinates independent
of the six-node dynamical argument.  Once the spectral orbit theorem is
available, the statement-level result follows with no further asymptotics.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

/-- A convergence theorem for every positive finite restart-three spectral
orbit implies Forsythe convergence at restart length three. -/
theorem restartThree_forsytheConvergence_of_spectralOrbit_convergence
    (hspectral :
      ∀ (n : ℕ) (lam : Fin n → ℝ) (y : ℕ → Fin n → ℝ),
        (∀ i, 0 < lam i) →
        (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
        ∃ u v : Fin n → ℝ,
          Tendsto (fun k ↦ y (2 * k)) atTop (nhds u) ∧
          Tendsto (fun k ↦ y (2 * k + 1)) atTop (nhds v)) :
    ForsytheConvergenceAt 3 := by
  intro n _hn A b x0 x hA htraj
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
        IsThreeStepSpectralBlock hA.isHermitian.eigenvalues
          (y k) (y (k + 1)) := by
      intro k
      simpa [y] using
        threeStepTrajectory_isSpectralBlock hA b x0 x htraj hnever k
    obtain ⟨u, v, hu, hv⟩ := hspectral n hA.isHermitian.eigenvalues y
      hA.eigenvalues_pos hblock
    let ye : RealVector n := spectralReconstruct hA.isHermitian u
    let yo : RealVector n := spectralReconstruct hA.isHermitian v
    have huunit : ∑ i, u i ^ 2 = 1 :=
      sum_sq_eq_one_of_tendsto
        (fun k ↦ isThreeStepSpectralBlock_source_unit (hblock (2 * k))) hu
    have hvunit : ∑ i, v i ^ 2 = 1 :=
      sum_sq_eq_one_of_tendsto
        (fun k ↦ isThreeStepSpectralBlock_source_unit (hblock (2 * k + 1))) hv
    have hyeunit : euclideanNorm ye = 1 := by
      rw [euclideanNorm_spectralReconstruct]
      unfold euclideanNorm dotProduct
      rw [show ∑ i, u i * u i = 1 by simpa [pow_two] using huunit]
      exact Real.sqrt_one
    have hyounit : euclideanNorm yo = 1 := by
      rw [euclideanNorm_spectralReconstruct]
      unfold euclideanNorm dotProduct
      rw [show ∑ i, v i * v i = 1 by simpa [pow_two] using hvunit]
      exact Real.sqrt_one
    refine ⟨ye, yo, hyeunit, hyounit, ?_, ?_⟩
    · rw [convergesInEuclideanNorm_spectralCoords_iff hA.isHermitian]
      simp only [ye, spectralCoords_spectralReconstruct]
      simpa [y, spectralResidualTrajectory] using
        convergesInEuclideanNorm_of_tendsto_pi hu
    · rw [convergesInEuclideanNorm_spectralCoords_iff hA.isHermitian]
      simp only [yo, spectralCoords_spectralReconstruct]
      simpa [y, spectralResidualTrajectory] using
        convergesInEuclideanNorm_of_tendsto_pi hv

end

end ProofProject
