module

public import RestartedCG.QuarticExampleLiteralScalingStatement
public import RestartedCG.QuarticExampleRawCanonicalCovarianceStatement
public import ProofProject.RestartFourCurrentExactChartRegularTube

@[expose] public section


open Filter

namespace ForsytheCG

open ProofProject

/-- The exact affine weight chart of the logarithmic input at discrete scale `1/n` (external
masses are additive in this chart). -/
noncomputable def prescribedLogToScaledWeight {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (q : ℝ) (n : ℕ)
    (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  prescribedWeightScale n
    (prescribedRawChart d q (restartFourCurrentIntrinsicLogChartToWeight hd q
      (restartFourLogChartScale d q n z)))

/-- The `t=1/n` instance of (S.5.10), close to the critical logarithmic state. The stated
regularity hypotheses concern the input and intermediate weights of the physical restart. -/
def PrescribedDiscreteWeightCovariance : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ (hd : IsRestartFourAlgebraicHopfCertificate d),
    ∀ᶠ pt in nhds ((d.qStar, restartFourLeadingEquilibrium d d.qStar), (0 : ℝ)),
      ∀ (n : ℕ), 1 ≤ n → pt.2 = (n : ℝ)⁻¹ →
      let q := pt.1.1
      let z := pt.1.2
      let w := restartFourCurrentIntrinsicLogChartToWeight hd q (restartFourLogChartScale d q n z)
      let w' := generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q) w
      q ∈ restartFourQInterval → (∑ i, w i) = 1 →
      PrescribedRawCanonicalRegular d q w →
      PrescribedRawCanonicalRegular d q w' →
      prescribedWeightRescaledReturn d (n : ℝ)⁻¹ q (prescribedLogToScaledWeight hd q n z) =
        prescribedLogToScaledWeight hd q (n + 1)
          (restartFourCurrentExactLogRescaledReturn d hd q n z)

end ForsytheCG
