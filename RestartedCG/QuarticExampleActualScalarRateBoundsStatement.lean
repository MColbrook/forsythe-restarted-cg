module

public import ProofProject.RestartFourCertificateAssembly

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- Rational bounds for the actual equilibrium masses and the exact
external tangent-rate matrix on the selected critical branch. -/
def PrescribedActualScalarRateBounds : Prop :=
  ∀ (hb : RestartFourCriticalAlphaBounds) (q : ℝ), q ∈ restartFourQInterval →
    let d := restartFourBranchSelectedData hb
    (∀ g : Fin 2, 0 < d.amplitude q g ∧ d.amplitude q g < 1) ∧
    ∀ h g : Fin 2,
      |restartFourTangentRate d q (d.alpha q) h g| ≤ (2 : ℝ) ^ 18 ∧
      |deriv (fun a ↦ restartFourTangentRate d q a h g) (d.alpha q)| ≤ (2 : ℝ) ^ 19

end ForsytheCG
