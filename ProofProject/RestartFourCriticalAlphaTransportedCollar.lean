module

public import ProofProject.RestartFourCriticalAlphaRateCertificate
public import ProofProject.RestartFourEndpointAlphaCollar
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-!
# Transported critical-alpha collar on the full restart-four q interval

The q interval has width `2e-12`.  A coarse implicit derivative
bound therefore transports the tight left-endpoint collar to a roughly
`1.4e-12`-wide collar on the whole branch.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourCriticalAlphaTransportLower : ℝ :=
  2952194200015 / 10000000000000

def restartFourCriticalAlphaTransportUpper : ℝ :=
  2952194200029 / 10000000000000

private theorem restartFourQInterval_convex_for_alpha :
    Convex ℝ restartFourQInterval := by
  change Convex ℝ (Icc
    (-1851888497035 / 1000000000000 : ℝ)
    (-1851888497033 / 1000000000000 : ℝ))
  exact convex_Icc _ _

private theorem restartFourCriticalAlpha_increment_coarse
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (-3 / 5 : ℝ) * (q - restartFourQLowerEndpoint) ≤
        restartFourCriticalAlpha hb q -
          restartFourCriticalAlpha hb restartFourQLowerEndpoint ∧
      restartFourCriticalAlpha hb q -
          restartFourCriticalAlpha hb restartFourQLowerEndpoint ≤
        (-1 / 4 : ℝ) * (q - restartFourQLowerEndpoint) := by
  let f := restartFourCriticalAlpha hb
  have hdiff : ∀ x ∈ restartFourQInterval, DifferentiableAt ℝ f x := by
    intro x hx
    exact (restartFourCriticalAlpha_analyticOnNhd hb x hx).differentiableAt
  have hcont : ContinuousOn f restartFourQInterval := by
    intro x hx
    exact (hdiff x hx).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ f (interior restartFourQInterval) := by
    intro x hx
    exact (hdiff x (interior_subset hx)).differentiableWithinAt
  have hqLower : restartFourQLowerEndpoint ≤ q := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using hq.1
  constructor
  · exact restartFourQInterval_convex_for_alpha.mul_sub_le_image_sub_of_le_deriv
      hcont hdiffOn
      (fun x hx => (restartFourCriticalAlpha_deriv_coarseBounds hb
        (interior_subset hx)).1)
      restartFourQLowerEndpoint restartFourQLowerEndpoint_mem q hq hqLower
  · exact restartFourQInterval_convex_for_alpha.image_sub_le_mul_sub_of_deriv_le
      hcont hdiffOn
      (fun x hx => (restartFourCriticalAlpha_deriv_coarseBounds hb
        (interior_subset hx)).2)
      restartFourQLowerEndpoint restartFourQLowerEndpoint_mem q hq hqLower

theorem restartFourCriticalAlpha_mem_transported
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAlpha hb q ∈
      Icc restartFourCriticalAlphaTransportLower
        restartFourCriticalAlphaTransportUpper := by
  have hleft := restartFourCriticalAlpha_left_mem_tight hb
  have hinc := restartFourCriticalAlpha_increment_coarse hb hq
  have hqBounds :
      0 ≤ q - restartFourQLowerEndpoint ∧
        q - restartFourQLowerEndpoint ≤ (2 / 1000000000000 : ℝ) := by
    constructor
    · have h := hq.1
      norm_num [restartFourQInterval, restartFourQLowerEndpoint,
        restartFourQUpperEndpoint] at h ⊢
      linarith
    · have h := hq.2
      norm_num [restartFourQInterval, restartFourQLowerEndpoint,
        restartFourQUpperEndpoint] at h ⊢
      linarith
  constructor
  · dsimp [restartFourCriticalAlphaTransportLower,
      restartFourLeftCriticalAlphaLower] at hleft ⊢
    linarith [hleft.1, hinc.1, hqBounds.2]
  · dsimp [restartFourCriticalAlphaTransportUpper,
      restartFourLeftCriticalAlphaUpper] at hleft ⊢
    linarith [hleft.2, hinc.2, hqBounds.1]

end

end ProofProject
