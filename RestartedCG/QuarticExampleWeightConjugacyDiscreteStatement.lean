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

/-- The leading-field conjugacy follows from the exact return-map
identity on scales `1/n`; differentiability at zero is sufficient. -/
def PrescribedWeightConjugacyDiscreteFirstJet : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (C : ℝ → X → Y) (S : ℝ → X → X) (F : ℝ → Y → Y)
      (Gsc : X → X) (Gwt : Y → Y) (z : X)
      (D : (ℝ × X) →L[ℝ] Y),
    let Φ := (ContinuousLinearMap.fst ℝ ℝ Y).smulRight (Gwt (C 0 z)) +
      ContinuousLinearMap.snd ℝ ℝ Y
    S 0 z = z → F 0 (C 0 z) = C 0 z →
    HasDerivAt (fun t ↦ S t z) (Gsc z) 0 →
    HasFDerivAt (fun p : ℝ × X ↦ C p.1 p.2) D (0, z) →
    HasFDerivAt (fun p : ℝ × Y ↦ F p.1 p.2) Φ (0, C 0 z) →
    (∀ᶠ n : ℕ in atTop,
      let t := (n : ℝ)⁻¹
      F t (C t z) = C (t / (1 + t)) (S t z)) →
    Gwt (C 0 z) = D (0, Gsc z) ∧
      HasFDerivAt (C 0) (D.comp (ContinuousLinearMap.inr ℝ ℝ X)) z

end ForsytheCG
