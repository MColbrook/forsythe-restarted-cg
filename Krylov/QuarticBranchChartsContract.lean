module

public import RestartedCG.QuarticExampleConcreteWeightDifferential
public import RestartedCG.QuarticExampleLeadingFieldJetStatement
public import RestartedCG.QuarticExampleLogReturnExtensionStatement
public import ProofProject.RestartFourCriticalNumericalPackage

@[expose] public section

namespace KrylovTheorems

open ProofProject ForsytheCG
open scoped Topology
local notation "E" => (Fin 7 → ℝ)

def QuarticAnalyticCharts : Prop :=
  ∀ q ∈ restartFourQInterval,
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    let z := restartFourLeadingEquilibrium d q
    let w := prescribedWeightedCenter d q
    ∃ e : OpenPartialHomeomorph E E, (⇑e : E → E) = prescribedScalarToWeightChartAtZero d q ∧
      z ∈ e.source ∧ e z = w ∧ w ∈ e.target ∧ e.symm w = z ∧
      AnalyticAt ℝ (⇑e) z ∧ AnalyticAt ℝ (⇑e.symm) w ∧
      Function.Bijective (fderiv ℝ (⇑e) z)

def QuarticEquilibria : Prop :=
  ∀ q ∈ restartFourQInterval,
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    prescribedLeadingWeightField d (q,prescribedWeightedCenter d q) = 0

def QuarticCoordinateFields : Prop :=
  let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
  let C := prescribedScalarToWeightChartAtZero d
  let W := prescribedLeadingWeightField d
  let P := fun x : ℝ × E ↦ Ring.inverse (fderiv ℝ (C x.1) x.2) (W (x.1,C x.1 x.2))
  (∀ q ∈ restartFourQInterval, ∀ z : E, z 0 ∈ restartFourAlphaInterval →
    AnalyticAt ℝ (Function.uncurry C) (q,z) ∧
    Function.Bijective (fderiv ℝ (C q) z) ∧
    W (q,C q z) = fderiv ℝ (C q) z (P (q,z)) ∧
    (|z 0 - d.alpha q| ≤ supplementDyadic (-24) → AnalyticAt ℝ P (q,z))) ∧
  ∃ hd : IsRestartFourAlgebraicHopfCertificate d,
    P =ᶠ[𝓝 (d.qStar,restartFourLeadingEquilibrium d d.qStar)] prescribedScalarLeadingField hd

end KrylovTheorems
