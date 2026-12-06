module

public import RestartedCG.QuarticExampleActualChartAtZeroStatement
public import RestartedCG.QuarticExampleExactWeightTimeDerivativeStatement

@[expose] public section


open Filter Set
open scoped Topology BigOperators

namespace ForsytheCG

open ProofProject

/-- Exact two-phase regularity of the input weights in the discrete chart tube. -/
def PrescribedScalarToWeightChartRegularGerm
    {d : RestartFourAlgebraicData} (hd : IsRestartFourAlgebraicHopfCertificate d) : Prop :=
  ∀ᶠ pt in 𝓝 ((d.qStar,restartFourLeadingEquilibrium d d.qStar),(0 : ℝ)),
    ∀ n : ℕ, 1 ≤ n → pt.2 = (n : ℝ)⁻¹ →
    let q := pt.1.1
    let w := restartFourCurrentIntrinsicLogChartToWeight hd q (restartFourLogChartScale d q n pt.1.2)
    let w' := generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q) w
    q ∈ restartFourQInterval ∧ (∑ i, w i) = 1 ∧
      PrescribedRawCanonicalRegular d q w ∧ PrescribedRawCanonicalRegular d q w'

/-- Equation (S.5.10a) for the affine leading field on a neighborhood of the critical scalar
state, in real maximum norms. -/
def PrescribedLocalLeadingWeightIdentity : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    d.alpha d.qStar ∈ Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint →
    ‖prescribedWeightedCenter d d.qStar‖ < prescribedTimeMagnitude →
    PrescribedScalarToWeightChartRegularGerm hd →
    let b := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
    ∀ᶠ x in 𝓝 b,
      prescribedLeadingWeightField d (x.1,prescribedScalarToWeightChartAtZero d x.1 x.2) =
        (fderiv ℝ (prescribedScalarToWeightChartAtZero d x.1) x.2) (prescribedScalarLeadingField hd x)

end ForsytheCG
