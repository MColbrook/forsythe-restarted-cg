module

public import RestartedCG.QuarticExampleLogReturnExtensionStatement
public import RestartedCG.QuarticExampleDiscreteWeightCovarianceStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The exact physical weights along the real logarithmic time ray. -/
noncomputable def prescribedScalarToWeightChartWeights {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (pt : PrescribedScalarTimePoint) : ℝ × (Fin 8 → ℝ) :=
  let y := restartFourCurrentRescaledPhysicalPoint d pt
  (y.1, restartFourCurrentIntrinsicScalarChartToWeight hd y.1 y.2)

/-- Unscaled affine coordinates along the rescaled chart ray. -/
noncomputable def prescribedUnscaledAffineWeightChart {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (pt : PrescribedScalarTimePoint) : Fin 7 → ℝ :=
  (prescribedJointChart d (prescribedScalarToWeightChartWeights hd pt)).2

/-- Before dividing its weighted rows, the true scalar-to-affine change
is analytic at zero scale and agrees with the discrete chart on 1/n. -/
def PrescribedScalarToWeightChartWeights : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    let x₀ := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
    AnalyticAt ℝ (prescribedScalarToWeightChartWeights hd) (x₀,0) ∧
    AnalyticAt ℝ (prescribedUnscaledAffineWeightChart hd) (x₀,0) ∧
    (∀ q : ℝ, ∀ z : Fin 7 → ℝ, ∀ n : ℕ, 1 ≤ n →
      prescribedScalarToWeightChartWeights hd ((q,z),(n : ℝ)⁻¹) =
        (q, restartFourCurrentIntrinsicLogChartToWeight hd q (restartFourLogChartScale d q n z))) ∧
    ∀ q : ℝ, ∀ z : Fin 7 → ℝ, ∀ n : ℕ, 1 ≤ n →
      prescribedWeightScale n (prescribedUnscaledAffineWeightChart hd ((q,z),(n : ℝ)⁻¹)) =
        prescribedLogToScaledWeight hd q n z

end ForsytheCG
