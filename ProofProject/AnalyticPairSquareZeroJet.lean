module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnConstructor

@[expose] public section


/-!
# First-jet vanishing of an analytic pair square

An element of `(z,s)^2` has zero value and zero full first derivative on
the common zero set of `z` and `s`.  This generic form avoids coupling the
local analytic argument to any six-node source definition.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem AnalyticPairSquareMembershipAt.eventually_zeroJet_on_common_zero
    {f z s : E → ℝ} {x₀ : E}
    (hmem : AnalyticPairSquareMembershipAt f z s x₀) :
    ∀ᶠ x in nhds x₀, z x = 0 → s x = 0 →
      f x = 0 ∧ fderiv ℝ f x = 0 := by
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
    hmem.toAnalyticData
  let rhs : E → ℝ := fun x ↦
    z x ^ 2 * quad x + z x * s x * cross x +
      s x ^ 2 * opposite x
  have heq : f =ᶠ[nhds x₀] rhs := by
    filter_upwards [hdecomp] with x hx
    simpa only [rhs] using hx
  have hdeq : fderiv ℝ f =ᶠ[nhds x₀] fderiv ℝ rhs := heq.fderiv
  have hzDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ z x :=
    hmem.2.1.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hsDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ s x :=
    hmem.2.2.1.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hquadDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ quad x :=
    hquad.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hcrossDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ cross x :=
    hcross.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hoppositeDiff : ∀ᶠ x in nhds x₀,
      DifferentiableAt ℝ opposite x :=
    hopposite.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  filter_upwards [heq, hdeq, hzDiff, hsDiff, hquadDiff, hcrossDiff,
      hoppositeDiff] with x hx hdx hzd hsd hqd hcd hod
  intro hz0 hs0
  have hrhsFD :=
    ((((hzd.hasFDerivAt.pow 2).mul hqd.hasFDerivAt).add
      ((hzd.hasFDerivAt.mul hsd.hasFDerivAt).mul hcd.hasFDerivAt)).add
        ((hsd.hasFDerivAt.pow 2).mul hod.hasFDerivAt))
  have hrhs_eq : rhs =
      (fun x ↦ z x ^ 2) * quad + z * s * cross +
        (fun x ↦ s x ^ 2) * opposite := by
    funext x
    simp only [rhs, Pi.add_apply, Pi.mul_apply]
  have hrhsZero : fderiv ℝ rhs x = 0 := by
    rw [hrhs_eq, hrhsFD.fderiv]
    simp [hz0, hs0]
  exact ⟨by rw [hx]; simp [rhs, hz0, hs0], by rw [hdx, hrhsZero]⟩

end

end ProofProject
