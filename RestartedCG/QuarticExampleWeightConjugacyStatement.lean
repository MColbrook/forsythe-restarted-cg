module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

/-- Differentiating the exact rescaled return-map conjugacy (S.5.10)
gives the leading-field equality (S.5.10a). The scale update is exactly
`t/(1+t)` and the state component of the first weight-map jet is the identity. -/
def PrescribedWeightConjugacyFirstJet : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (C : ℝ → X → Y) (S : ℝ → X → X) (F : ℝ → Y → Y)
      (Gsc : X → X) (Gwt : Y → Y) (z : X)
      (D : (ℝ × X) →L[ℝ] Y),
    let Φ := (ContinuousLinearMap.fst ℝ ℝ Y).smulRight (Gwt (C 0 z)) +
      ContinuousLinearMap.snd ℝ ℝ Y
    S 0 z = z →
    HasDerivAt (fun t ↦ S t z) (Gsc z) 0 →
    HasFDerivAt (fun p : ℝ × X ↦ C p.1 p.2) D (0, z) →
    HasFDerivAt (fun p : ℝ × Y ↦ F p.1 p.2) Φ (0, C 0 z) →
    (∀ᶠ t in 𝓝 (0 : ℝ), F t (C t z) = C (t / (1 + t)) (S t z)) →
    Gwt (C 0 z) = D (0, Gsc z) ∧
      HasFDerivAt (C 0) (D.comp (ContinuousLinearMap.inr ℝ ℝ X)) z

/-- The differential of the leading-field conjugacy at an equilibrium
intertwines the Jacobians. If the chart preserves the visible coordinate,
its differential preserves that coordinate as well. -/
def PrescribedWeightJacobianConjugacy : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (C : X → Y) (D : X → X →L[ℝ] Y) (Gsc : X → X) (Gwt : Y → Y)
      (aSc : X →L[ℝ] ℝ) (aWt : Y →L[ℝ] ℝ)
      (z : X) (Jsc : X →L[ℝ] X) (Jwt : Y →L[ℝ] Y)
      (D' : X →L[ℝ] (X →L[ℝ] Y)),
    Gsc z = 0 →
    HasFDerivAt C (D z) z → HasFDerivAt D D' z →
    HasFDerivAt Gsc Jsc z → HasFDerivAt Gwt Jwt (C z) →
    (∀ᶠ x in 𝓝 z, Gwt (C x) = (D x) (Gsc x)) →
    (∀ᶠ x in 𝓝 z, aWt (C x) = aSc x) →
    Jwt.comp (D z) = (D z).comp Jsc ∧ aWt.comp (D z) = aSc

end ForsytheCG
