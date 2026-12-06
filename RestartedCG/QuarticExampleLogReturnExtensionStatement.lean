module

public import ProofProject.RestartFourCurrentRescaledRemainderUniformExact
public import ProofProject.RestartFourCurrentWeightedTaylorRealization
public import ProofProject.RestartFourActualLeadingHopfFamily

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

abbrev PrescribedScalarTimePoint := (ℝ × (Fin 7 → ℝ)) × ℝ

noncomputable def prescribedScalarLeadingField {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (x : ℝ × (Fin 7 → ℝ)) : Fin 7 → ℝ :=
  restartFourLeadingFamilyWithQuadratic d
    (restartFourCurrentActualBeta d hd) (restartFourCurrentActualQTwo d hd) x

/-- The logarithmic return extends analytically in real time near the critical point. Its first
time derivative is the scalar leading field. -/
def PrescribedLogReturnExtension : Prop :=
  ∀ (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d),
    d.alpha d.qStar ∈ Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint →
    let b : ℝ × (Fin 7 → ℝ) := (d.qStar, restartFourLeadingEquilibrium d d.qStar)
    ∃ S : PrescribedScalarTimePoint → Fin 7 → ℝ,
      AnalyticAt ℝ S (b,0) ∧
      (∀ᶠ x in 𝓝 b, S (x,0) = x.2 ∧
        HasDerivAt (fun t : ℝ ↦ S (x,t)) (prescribedScalarLeadingField hd x) 0) ∧
      ∀ᶠ pt in 𝓝 (b, (0 : ℝ)), ∀ (n : ℕ), 1 ≤ n → pt.2 = (n : ℝ)⁻¹ →
        S pt = restartFourCurrentExactLogRescaledReturn d hd pt.1.1 n pt.1.2

end ForsytheCG
