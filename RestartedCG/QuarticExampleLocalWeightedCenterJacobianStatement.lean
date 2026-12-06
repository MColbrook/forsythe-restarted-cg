module

public import RestartedCG.QuarticExampleLocalLeadingIdentityStatement

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The exact prescribed center and real state Jacobians, with the
scalar logarithmic amplitudes converted by the explicit differential. -/
def PrescribedLocalWeightedCenterJacobian : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    d.alpha d.qStar ∈ Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint →
    ‖prescribedWeightedCenter d d.qStar‖ < prescribedTimeMagnitude →
    PrescribedScalarToWeightChartRegularGerm hd →
    ∀ᶠ q in 𝓝 d.qStar,
      let L := prescribedRealWeightDifferential d q
      let Jw := fderiv ℝ (fun w ↦ prescribedLeadingWeightField d (q,w)) (prescribedWeightedCenter d q)
      let Js := fderiv ℝ (fun w ↦ prescribedScalarLeadingField hd (q,w)) (restartFourLeadingEquilibrium d q)
      let p : (Fin 7 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      prescribedLeadingWeightField d (q,prescribedWeightedCenter d q) = 0 ∧
      Jw.comp L = L.comp Js ∧ p.comp L = p

end ForsytheCG
