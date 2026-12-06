module

public import ProofProject.PeriodicEulerShadowBounds
public import ProofProject.SpectralLeadingUniformTaylorTube

@[expose] public section


/-!
# Specialization of the generic Euler forcing bounds
-/

namespace ProofProject

noncomputable section

open Set

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

abbrev spectralLeadingAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) (q : ℝ) :
    SourceState r → SourceState r :=
  fun z ↦ spectralLeadingJoint source (q, z)

theorem spectralLeadingAt_fderiv
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) {z : SourceState r}
    (hz : AnalyticAt ℝ (spectralLeadingJoint source) (q, z)) :
    fderiv ℝ (spectralLeadingAt source q) z =
      parametricStateFDeriv (spectralLeadingJoint source) q z := by
  exact fderiv_state_slice_eq_parametricStateFDeriv hz.differentiableAt

theorem spectral_stateQuadraticRemainder_eq_parametric
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) {z : SourceState r}
    (hz : AnalyticAt ℝ (spectralLeadingJoint source) (q, z))
    (x : SourceState r) :
    stateQuadraticRemainder (spectralLeadingAt source q) z x =
      parametricQuadraticRemainder
        (spectralLeadingJoint source) q z x := by
  unfold stateQuadraticRemainder parametricQuadraticRemainder
    spectralLeadingAt
  rw [spectralLeadingAt_fderiv source q hz]

theorem spectral_periodicEulerShadowLinearPerturbation_norm_le
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (gamma : ℝ → SourceState r) (phase : ℝ)
    (N n : ℕ) (hN : 1 ≤ N) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hanalytic : AnalyticAt ℝ (spectralLeadingJoint source)
      (q, periodicEulerShadowReference gamma phase N n))
    (hderiv :
      ‖parametricStateFDeriv (spectralLeadingJoint source) q
          (periodicEulerShadowReference gamma phase N n) -
        spectralCriticalJacobianCLM source‖ ≤ epsilon) :
    ‖periodicEulerShadowLinearPerturbation
        (spectralLeadingAt source q)
        (spectralCriticalJacobianCLM source) gamma phase N n‖ ≤
      epsilon := by
  apply periodicEulerShadowLinearPerturbation_norm_le _ _ _ _ _ _ hN
    hepsilon
  rw [spectralLeadingAt_fderiv source q hanalytic]
  exact hderiv

theorem spectral_periodicEulerShadowQuadratic_norm_le
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (gamma : ℝ → SourceState r) (phase : ℝ)
    (N n : ℕ) (hN : 1 ≤ N)
    (K : Set (ℝ × SourceState r)) (C : ℝ)
    (hC : 0 ≤ C) (hK : Convex ℝ K)
    (hanalytic : ∀ z ∈ K,
      AnalyticAt ℝ (spectralLeadingJoint source) z)
    (hderiv : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (spectralLeadingJoint source) y -
          fderiv ℝ (spectralLeadingJoint source) x‖ ≤
        C * ‖y - x‖)
    (x : SourceState r)
    (hbase : (q, periodicEulerShadowReference gamma phase N n) ∈ K)
    (hstate :
      (q, periodicEulerShadowReference gamma phase N n +
        (sqrtShiftWeight N n)⁻¹ • x) ∈ K) :
    ‖periodicEulerShadowQuadratic (spectralLeadingAt source q)
        gamma phase N n x‖ ≤ C * ‖x‖ ^ 2 := by
  apply periodicEulerShadowQuadratic_norm_le_of_raw _ _ _ _ _ hN C hC x
  rw [spectral_stateQuadraticRemainder_eq_parametric source q
    (hanalytic _ hbase)]
  exact parametricQuadraticRemainder_norm_le hC hK hanalytic hderiv
    hbase hstate

theorem spectral_periodicEulerShadowQuadratic_dist_le
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (gamma : ℝ → SourceState r) (phase : ℝ)
    (N n : ℕ) (hN : 1 ≤ N)
    (K : Set (ℝ × SourceState r)) (C : ℝ)
    (hC : 0 ≤ C) (hK : Convex ℝ K)
    (hanalytic : ∀ z ∈ K,
      AnalyticAt ℝ (spectralLeadingJoint source) z)
    (hderiv : ∀ u ∈ K, ∀ v ∈ K,
      ‖fderiv ℝ (spectralLeadingJoint source) v -
          fderiv ℝ (spectralLeadingJoint source) u‖ ≤
        C * ‖v - u‖)
    (x y : SourceState r)
    (hbase : (q, periodicEulerShadowReference gamma phase N n) ∈ K)
    (hxstate :
      (q, periodicEulerShadowReference gamma phase N n +
        (sqrtShiftWeight N n)⁻¹ • x) ∈ K)
    (hystate :
      (q, periodicEulerShadowReference gamma phase N n +
        (sqrtShiftWeight N n)⁻¹ • y) ∈ K) :
    dist
        (periodicEulerShadowQuadratic (spectralLeadingAt source q)
          gamma phase N n x)
        (periodicEulerShadowQuadratic (spectralLeadingAt source q)
          gamma phase N n y) ≤
      C * (‖x‖ + ‖y‖) * dist x y := by
  apply periodicEulerShadowQuadratic_dist_le_of_raw
    _ _ _ _ _ hN C hC x y
  rw [spectral_stateQuadraticRemainder_eq_parametric source q
      (hanalytic _ hbase),
    spectral_stateQuadraticRemainder_eq_parametric source q
      (hanalytic _ hbase)]
  exact parametricQuadraticRemainder_dist_le hC hK hanalytic hderiv
    hbase hxstate hystate

end

end ProofProject
