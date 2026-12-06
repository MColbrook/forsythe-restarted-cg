module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnConstructor

@[expose] public section


/-!
# Transport of analytic pair squares through a local chart

An analytic square decomposition proved after an analytic coordinate change
can be transported back through any analytic local right inverse. This is the
coordinate-theoretic part of the promotion and is independent of the
special four-line complete intersection.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull an analytic pair-square decomposition back from chart coordinates
through an analytic local right inverse. -/
theorem AnalyticPairSquareMembershipAt.of_analyticLocalRightInverse
    {phi : E → F} {psi : F → E} {x : E} {y : F}
    {f z s : F → ℝ}
    (hpsi : AnalyticAt ℝ psi y)
    (hpsi_y : psi y = x)
    (hright : ∀ᶠ p in nhds y, phi (psi p) = p)
    (hf : AnalyticAt ℝ f y)
    (hz : AnalyticAt ℝ z y)
    (hs : AnalyticAt ℝ s y)
    (hmem : AnalyticPairSquareMembershipAt
      (f ∘ phi) (z ∘ phi) (s ∘ phi) x) :
    AnalyticPairSquareMembershipAt f z s y := by
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
    hmem.toAnalyticData
  let quad' : F → ℝ := quad ∘ psi
  let cross' : F → ℝ := cross ∘ psi
  let opposite' : F → ℝ := opposite ∘ psi
  have hquadAt : AnalyticAt ℝ quad (psi y) := by
    simpa only [hpsi_y] using hquad
  have hcrossAt : AnalyticAt ℝ cross (psi y) := by
    simpa only [hpsi_y] using hcross
  have hoppositeAt : AnalyticAt ℝ opposite (psi y) := by
    simpa only [hpsi_y] using hopposite
  have hquad' : AnalyticAt ℝ quad' y := hquadAt.comp hpsi
  have hcross' : AnalyticAt ℝ cross' y := hcrossAt.comp hpsi
  have hopposite' : AnalyticAt ℝ opposite' y := hoppositeAt.comp hpsi
  have hpsiT : Tendsto psi (nhds y) (nhds x) := by
    simpa only [hpsi_y] using hpsi.continuousAt.tendsto
  have hpull := hpsiT.eventually hdecomp
  have hdecomp' : ∀ᶠ p in nhds y,
      f p = z p ^ 2 * quad' p + z p * s p * cross' p +
        s p ^ 2 * opposite' p := by
    filter_upwards [hpull, hright] with p hp hrightp
    simpa only [Function.comp_apply, quad', cross', opposite', hrightp]
      using hp
  refine ⟨hf, hz, hs, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun y quad' hquad',
    analyticGermOfFun y cross' hcross',
    analyticGermOfFun y opposite' hopposite', ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hdecomp'] with p hp
  simpa only [analyticGermOfFun_coe, Filter.Germ.coe_pow,
    Filter.Germ.coe_mul, Filter.Germ.coe_add, Function.comp_apply] using hp

end

end ProofProject
