module

public import RestartedCG.QuarticExampleScalarToWeightChartFaceStatement
public import RestartedCG.QuarticExampleLiteralCoreJetStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

noncomputable def prescribedLogCoordinateMass (d : RestartFourAlgebraicData)
    (x : ℝ × (Fin 7 → ℝ)) (g : Fin 2) : ℝ :=
  d.amplitude x.1 g * Real.exp (x.2 (prescribedChartExterior g))

/-- The actual scalar-to-affine chart has an analytic rescaled extension.
Its zero-scale normal rows are the time derivatives of the physical
affine chart, and its exterior rows are additive masses. -/
def PrescribedScalarToWeightChartExtension : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    let b := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
    ∃ C : PrescribedScalarTimePoint → Fin 7 → ℝ,
      AnalyticAt ℝ C (b,0) ∧
      (∀ᶠ pt in 𝓝 (b,(0 : ℝ)), ∀ (n : ℕ), 1 ≤ n → pt.2 = (n : ℝ)⁻¹ →
        C pt = prescribedLogToScaledWeight hd pt.1.1 n pt.1.2) ∧
      ∀ᶠ x in 𝓝 b, C (x,0) 0 = x.2 0 ∧
        (∀ i : Fin 4, C (x,0) (prescribedCoreNormalChartIndex i) =
          deriv (fun t : ℝ ↦ prescribedUnscaledAffineWeightChart hd (x,t)
            (prescribedCoreNormalChartIndex i)) 0) ∧
        ∀ g : Fin 2, C (x,0) (prescribedChartExterior g) = prescribedLogCoordinateMass d x g

end ForsytheCG
