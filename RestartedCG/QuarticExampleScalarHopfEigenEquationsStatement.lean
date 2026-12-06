module

public import RestartedCG.QuarticExampleWeightedSpectralBasisStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

/-- The three inhomogeneous scalar coefficients in (S.5.11). -/
noncomputable def prescribedHopfQLinear (d : RestartFourAlgebraicData) (q : ℝ) (j : Fin 3) : ℝ :=
  ∑ g : Fin 2, d.amplitude q g * deriv (fun a ↦ d.tangent q a g j) (d.alpha q)

/-- The second-order two-mass block before conversion to additive masses. -/
noncomputable def prescribedHopfMassMatrix (d : RestartFourAlgebraicData) (q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun h g ↦ d.amplitude q g * restartFourTangentRate d q (d.alpha q) h g

/-- Rows of the scalar Jacobian in the exact order (a,u,B_C,B_0,B_1,φ_-,φ_+), with the visible
component normalized to one. -/
def PrescribedScalarHopfEigenEquations : Prop :=
  ∀ (d : RestartFourAlgebraicData) (q : ℝ) (lam : ℂ) (x : PrescribedComplexState),
    let u := x.ofLp 1
    let B (j : Fin 3) := x.ofLp (Fin.castAdd 2 (Fin.natAdd 2 j))
    let φ (g : Fin 2) := x.ofLp (Fin.natAdd 5 g)
    let a := d.alpha q
    let X := restartFourExternalRoot d q
    let Δ := restartFourDelta d q
    x.ofLp 0 = 1 → prescribedScalarJacobian d q x = lam • x →
    (restartFourKappa d q a : ℂ) * u = lam ∧
    (∀ j, (lam - 1) * B j = (prescribedHopfQLinear d q j : ℂ) +
      ∑ g : Fin 2, ((d.amplitude q g * d.tangent q a g j : ℝ) : ℂ) * φ g) ∧
    (∀ h, lam * φ h = (restartFourEll d q a h : ℂ) * u +
      ((-2 / restartFourC : ℝ) : ℂ) *
        (((Δ.eval (X h) : ℝ) : ℂ) * (B 2 * (X h : ℂ) + B 1) + 2 * B 0)) ∧
    ((lam * (lam - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (prescribedHopfMassMatrix d q).map Complex.ofRealHom).mulVec φ =
      fun h ↦ (lam - 1) * (restartFourEll d q a h : ℂ) * u +
        ((-2 / restartFourC : ℝ) : ℂ) *
          (((Δ.eval (X h) : ℝ) : ℂ) *
            ((prescribedHopfQLinear d q 2 : ℂ) * (X h : ℂ) + (prescribedHopfQLinear d q 1 : ℂ)) +
            2 * (prescribedHopfQLinear d q 0 : ℂ))

end ForsytheCG
