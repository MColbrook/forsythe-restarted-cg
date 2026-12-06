module

public import ProofProject.AnalyticLocalRingColon

@[expose] public section


/-!
# Transport of analytic pair-ideal membership through a local chart

An analytic two-generator decomposition established in chart coordinates
pulls back through an analytic local right inverse.  This is the first-order
counterpart of `AnalyticPairSquareMembershipAt.of_analyticLocalRightInverse`.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull analytic membership in a two-generated ideal back from chart
coordinates through an analytic local right inverse. -/
theorem AnalyticPairIdealMembershipAt.of_analyticLocalRightInverse
    {phi : E → F} {psi : F → E} {x : E} {y : F}
    {f z s : F → ℝ}
    (hpsi : AnalyticAt ℝ psi y)
    (hpsi_y : psi y = x)
    (hright : ∀ᶠ p in nhds y, phi (psi p) = p)
    (hmem : AnalyticPairIdealMembershipAt
      (f ∘ phi) (z ∘ phi) (s ∘ phi) x) :
    AnalyticPairIdealMembershipAt f z s y := by
  obtain ⟨coeffZ, coeffS, hcoeffZ, hcoeffS, hdecomp⟩ := hmem
  let coeffZ' : F → ℝ := coeffZ ∘ psi
  let coeffS' : F → ℝ := coeffS ∘ psi
  have hcoeffZAt : AnalyticAt ℝ coeffZ (psi y) := by
    simpa only [hpsi_y] using hcoeffZ
  have hcoeffSAt : AnalyticAt ℝ coeffS (psi y) := by
    simpa only [hpsi_y] using hcoeffS
  have hcoeffZ' : AnalyticAt ℝ coeffZ' y := hcoeffZAt.comp hpsi
  have hcoeffS' : AnalyticAt ℝ coeffS' y := hcoeffSAt.comp hpsi
  have hpsiT : Tendsto psi (nhds y) (nhds x) := by
    simpa only [hpsi_y] using hpsi.continuousAt.tendsto
  have hpull := hpsiT.eventually hdecomp
  refine ⟨coeffZ', coeffS', hcoeffZ', hcoeffS', ?_⟩
  filter_upwards [hpull, hright] with p hp hrightp
  simpa only [Function.comp_apply, Pi.mul_apply, Pi.add_apply,
    coeffZ', coeffS', hrightp] using hp

end

end ProofProject
