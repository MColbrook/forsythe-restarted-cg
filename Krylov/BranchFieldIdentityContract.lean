module
public import RestartedCG.QuarticExampleLocalLeadingIdentityStatement
public import Krylov.QuarticBranchChartsContract

@[expose] public section
noncomputable section
open ForsytheCG ProofProject Set Filter
open scoped Topology

namespace KrylovTheorems

local notation "E" => (Fin 7 → ℝ)

/-- On the full closed quartic branch, the same analytic coefficient germs
from the intrinsic two-restart expansion give the scalar equations (S.3.12).
The exact return determines those equations in an analytic chart, which
intertwines the vector fields and their Jacobians and preserves the first coordinate. -/
def QuarticScalarConjugacy : Prop :=
  let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
  ∃ (hd : IsRestartFourAlgebraicHopfCertificate d) (β : ℝ × ℝ → ℝ) (b : ℝ × ℝ → Fin 3 → ℝ),
    (∀ q ∈ restartFourQInterval, AnalyticAt ℝ β (q,d.alpha q) ∧
      AnalyticAt ℝ b (q,d.alpha q)) ∧
    (∀ᶠ y in 𝓝 (d.qStar,d.alpha d.qStar),
      β y = restartFourCurrentActualBeta d hd y ∧ b y = restartFourCurrentActualQTwo d hd y) ∧
    ∀ q ∈ restartFourQInterval,
      let z := restartFourLeadingEquilibrium d q
      let w := prescribedWeightedCenter d q
      let K := prescribedScalarToWeightChartAtZero d q
      let S := fun x ↦ restartFourLeadingFamilyWithQuadratic d β b (q,x)
      let W := fun y ↦ prescribedLeadingWeightField d (q,y)
      let L := fderiv ℝ K z
      ∃ e : OpenPartialHomeomorph E E,
        (⇑e : E → E) = K ∧ z ∈ e.source ∧ e z = w ∧ w ∈ e.target ∧ e.symm w = z ∧
        AnalyticAt ℝ (⇑e) z ∧ AnalyticAt ℝ (⇑e.symm) w ∧ Function.Bijective L ∧
        (∀ᶠ x in 𝓝 z, HasDerivAt
          (fun t : ℝ ↦ e.symm (prescribedWeightReturnExtended d q (t,K x))) (S x) 0
          ∧ W (K x) = fderiv ℝ K x (S x)) ∧
        S z = 0 ∧ W w = 0 ∧ AnalyticAt ℝ S z ∧
        (fderiv ℝ W w).comp L = L.comp (fderiv ℝ S z) ∧
        (ContinuousLinearMap.proj 0 : E →L[ℝ] ℝ).comp L = ContinuousLinearMap.proj 0

end KrylovTheorems
