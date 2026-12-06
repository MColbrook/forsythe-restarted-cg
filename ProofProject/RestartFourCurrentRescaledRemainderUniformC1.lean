module

public import ProofProject.RestartFourCurrentRescaledRemainderUniformExact

@[expose] public section


/-!
# Uniform C1 control of the displaced remainder

The joint analytic extension is restricted to a closed ball contained in
its exactness germ. Compactness then supplies one bound for both the value
and the full first derivative, independent of `q`, the logarithmic state,
and the discrete tail scale.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourRescaledParameter" =>
  ((ℝ × RestartFourState) × ℝ)

set_option maxHeartbeats 4000000

/-- A compact joint tube on which the displaced exact remainders have
one uniform value/first-derivative bound. The last clause records the
corresponding Lipschitz estimate for the analytic extension. -/
theorem exists_restartFourCurrentRescaledRemainder_uniformC1
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∃ (extension : RestartFourRescaledParameter → RestartFourState)
        (rho C : ℝ),
      0 < rho ∧ 0 ≤ C ∧
      (∀ pt ∈ Metric.closedBall
          ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) rho,
        AnalyticAt ℝ extension pt ∧
          ‖extension pt‖ ≤ C ∧
          ‖fderiv ℝ extension pt‖ ≤ C ∧
          RestartFourCurrentRescaledRemainderExactAt d hd extension pt) ∧
      ∀ x ∈ Metric.closedBall
          ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) rho,
        ∀ y ∈ Metric.closedBall
          ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) rho,
          ‖extension y - extension x‖ ≤ C * ‖y - x‖ := by
  let base : RestartFourRescaledParameter :=
    ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0)
  obtain ⟨extension, hextension, hexact⟩ :=
    exists_restartFourCurrentRescaledRemainder_analyticExtension_eventually_exact
      hd halphaInterior
  have hgood : ∀ᶠ pt in nhds base,
      AnalyticAt ℝ extension pt ∧
        RestartFourCurrentRescaledRemainderExactAt d hd extension pt :=
    hextension.eventually_analyticAt.and hexact
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let rho := eps / 2
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hrhoeps : rho < eps := by dsimp [rho]; linarith
  let K : Set RestartFourRescaledParameter := Metric.closedBall base rho
  have hKcompact : IsCompact K := ProperSpace.isCompact_closedBall base rho
  have hKball : K ⊆ Metric.ball base eps := by
    exact Metric.closedBall_subset_ball hrhoeps
  have hgoodK (pt : RestartFourRescaledParameter) (hpt : pt ∈ K) :
      AnalyticAt ℝ extension pt ∧
        RestartFourCurrentRescaledRemainderExactAt d hd extension pt :=
    hball (hKball hpt)
  have hcontinuous : ContinuousOn extension K := by
    intro pt hpt
    exact (hgoodK pt hpt).1.continuousAt.continuousWithinAt
  have hderivContinuous : ContinuousOn (fderiv ℝ extension) K := by
    intro pt hpt
    exact ((hgoodK pt hpt).1.contDiffAt (n := 2)).continuousAt_fderiv
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0) |>.continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := hKcompact.exists_bound_of_continuousOn hcontinuous
  obtain ⟨C₁, hC₁⟩ :=
    hKcompact.exists_bound_of_continuousOn hderivContinuous
  let C := max 0 (max C₀ C₁)
  have hC : 0 ≤ C := le_max_left 0 (max C₀ C₁)
  have hvalue (pt : RestartFourRescaledParameter) (hpt : pt ∈ K) :
      ‖extension pt‖ ≤ C := by
    calc
      ‖extension pt‖ ≤ C₀ := hC₀ pt hpt
      _ ≤ max C₀ C₁ := le_max_left _ _
      _ ≤ C := le_max_right _ _
  have hderiv (pt : RestartFourRescaledParameter) (hpt : pt ∈ K) :
      ‖fderiv ℝ extension pt‖ ≤ C := by
    calc
      ‖fderiv ℝ extension pt‖ ≤ C₁ := hC₁ pt hpt
      _ ≤ max C₀ C₁ := le_max_right _ _
      _ ≤ C := le_max_right _ _
  refine ⟨extension, rho, C, hrho, hC, ?_, ?_⟩
  · intro pt hpt
    exact ⟨(hgoodK pt hpt).1, hvalue pt hpt, hderiv pt hpt,
      (hgoodK pt hpt).2⟩
  · intro x hx y hy
    exact (convex_closedBall base rho).norm_image_sub_le_of_norm_fderiv_le
      (fun pt hpt ↦ (hgoodK pt hpt).1.differentiableAt)
      hderiv hx hy

end

end ProofProject
