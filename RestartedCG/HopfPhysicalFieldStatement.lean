module

public import RestartedCG.HopfPeriodicOrbitStatement
public import ProofProject.SpectralLeadingUniformTaylorTube

@[expose] public section


namespace RestartedCG

open ProofProject
open scoped BigOperators

/-- The leading field in physical coordinates follows from the field in logarithmic coordinates by
multiplying its last two components by their respective masses. -/
def hopfPhysicalFieldStatement : Prop :=
  ∀ (s : ℕ) (source : SpectralElevatableHopfConfiguration s) (q : ℝ) (z : Fin (s + 3) → ℝ),
    let a := scalarHopfStateA z
    let u := scalarHopfStateU z
    let B := scalarHopfStateB z
    let e := hopfPeriodicMass source q z
    let F := spectralLeadingJoint source (q, z)
    scalarHopfStateA F = 2 * (scalarHopfDelta source.germ.coreRoot q).eval a / source.C0 * u ∧
    scalarHopfStateU F = u + source.germ.beta (q, a) * u ^ 2 +
      (∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g * e g) ∧
    (∀ j, scalarHopfStateB F j = B j + source.germ.qTwo (q, a) j * u ^ 2 +
      ∑ g : Fin 2, source.germ.tangent q a g j * e g) ∧
    (∀ h, e h * scalarHopfStatePhi F h = e h * (2 +
      scalarHopfEll source.germ.coreRoot source.germ.externalRoot source.C0 q a h * u +
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot source.germ.externalRoot source.C0 q h B))

end RestartedCG
