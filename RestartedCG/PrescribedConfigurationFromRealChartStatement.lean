module

public import RestartedCG.PrescribedConfigurationFromWeightedBranchStatement
public import RestartedCG.PrescribedWeightedBranchSpectralDataStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The prescribed eight-dimensional example from real conjugacy at zero scale and the Euclidean
estimate for the additive chart differential. -/
def PrescribedConfigurationFromRealChart : Prop :=
  ∀ hb : RestartFourCriticalAlphaBounds,
    let d := restartFourBranchSelectedData hb
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    let E := Fin 7 → ℝ
    let L := prescribedRealWeightDifferential d
    let M := prescribedAdditiveWeightDifferential (L d.qStar) (d.amplitude d.qStar)
    let e := prescribedStateEquiv
    let z := prescribedWeightedCenter d
    let J := fun q ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (q,x)) (z q)
    let p : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    AnalyticAt ℝ L d.qStar →
    Function.Injective (L d.qStar) →
    (∀ x : EuclideanSpace ℝ (Fin 7), ‖e (M (e.symm x))‖ ≤ (2:ℝ)^5000*‖x‖) →
    (∀ᶠ q in 𝓝 d.qStar,
      prescribedLeadingWeightField d (q,z q) = 0 ∧
      J q*(L q) = (L q)*fderiv ℝ (fun w ↦ prescribedScalarLeadingField hd (q,w))
        (restartFourLeadingEquilibrium d q) ∧ p.comp (L q) = p) →
    CertifiedCanonicalExactRestartFourConfiguration d

end ForsytheCG
