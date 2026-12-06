module

public import RestartedCG.QuarticExampleConcreteWeightDifferential

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- At scale zero the rescaled chart agrees near the critical scalar state with the K lift and the
change from logarithmic to additive masses. -/
def PrescribedActualChartAtZero : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    d.alpha d.qStar ∈ Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint →
    let b := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
    ∃ C : PrescribedScalarTimePoint → Fin 7 → ℝ,
      AnalyticAt ℝ C (b,0) ∧
      (∀ᶠ pt in 𝓝 (b,(0 : ℝ)), ∀ (n : ℕ), 1 ≤ n → pt.2 = (n : ℝ)⁻¹ →
        C pt = prescribedLogToScaledWeight hd pt.1.1 n pt.1.2) ∧
      ∀ᶠ x in 𝓝 b, C (x,0) = prescribedScalarToWeightChartAtZero d x.1 x.2

end ForsytheCG
