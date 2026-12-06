module

public import ProofProject.SpectralPositiveHopfRootFactorization
public import ProofProject.SpectralPhaseSplitting

@[expose] public section


/-!
# Coprimality at the Hopf-selected elevation

The positive-point selection retains the two far-node evaluations that are
open at zero inverse distance.  Consequently an incoming coprime phase pair
remains coprime after the selected one-step elevation.
-/

namespace ProofProject

noncomputable section

open Polynomial

theorem SpectralPositiveHopfElevationPoint.P_at_newQ_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    (source.P point.parameter).eval (point.epsilon⁻¹ + 1) ≠ 0 := by
  have hscaled :
      spectralParametricHomogenizedEvalP source
          ((point.parameter, point.epsilon), 1) =
        point.epsilon ^ r *
          (source.P point.parameter).eval (point.epsilon⁻¹ + 1) := by
    unfold spectralParametricHomogenizedEvalP
    exact oneStepHomogenizedEval_eq_scaled_eval
      (source.P_monic_on point.parameter point.parameter_mem).natDegree_eq.le
      point.epsilon_pos.ne' 1
  intro hzero
  apply point.homogenized_P_at_newQ_ne
  rw [hscaled, hzero, mul_zero]

theorem SpectralPositiveHopfElevationPoint.Q_at_newP_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    (source.Q point.parameter).eval point.epsilon⁻¹ ≠ 0 := by
  have hscaled :
      spectralParametricHomogenizedEvalQ source
          ((point.parameter, point.epsilon), 0) =
        point.epsilon ^ r *
          (source.Q point.parameter).eval (point.epsilon⁻¹ + 0) := by
    unfold spectralParametricHomogenizedEvalQ
    exact oneStepHomogenizedEval_eq_scaled_eval
      (source.Q_monic_on point.parameter point.parameter_mem).natDegree_eq.le
      point.epsilon_pos.ne' 0
  intro hzero
  apply point.homogenized_Q_at_newP_ne
  rw [hscaled, add_zero, hzero, mul_zero]

/-- The exact coprimality transport at the same positive scale and
displaced parameter selected by Hopf persistence. -/
theorem SpectralPositiveHopfElevationPoint.elevated_coprime
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (hcoprime : IsCoprime (source.P point.parameter)
      (source.Q point.parameter)) :
    IsCoprime
      (oneStepElevatedP point.epsilon⁻¹ (source.P point.parameter))
      (oneStepElevatedQ point.epsilon⁻¹ (source.Q point.parameter)) :=
  oneStepElevatedP_coprime_oneStepElevatedQ hcoprime
    point.P_at_newQ_ne point.Q_at_newP_ne

end

end ProofProject
