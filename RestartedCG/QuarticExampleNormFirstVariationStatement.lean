module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


open Filter
open scoped Topology BigOperators

namespace ForsytheCG

/-- The next squared norm of the monic polynomial under one weighted restart. -/
noncomputable def prescribedNextCoreNorm (w A B : Fin 6 → ℝ) (h : ℝ) : ℝ :=
  (∑ j, w j * (A j * B j) ^ 2) / h

/-- At the fixed phase the first variation of the next squared norm equals
that of the current squared norm. Both polynomials are evaluated on the
same nodes, and the moment equation is the cross-product identity. -/
def PrescribedNextCoreNormFirstVariation : Prop :=
  ∀ (w A B : ℝ → Fin 6 → ℝ) (h : ℝ → ℝ) (dh : ℝ),
    h 0 ≠ 0 → HasDerivAt h dh 0 →
    (∀ j, DifferentiableAt ℝ (fun t ↦ w t j) 0) →
    (∀ j, DifferentiableAt ℝ (fun t ↦ A t j) 0) →
    (∀ j, DifferentiableAt ℝ (fun t ↦ B t j) 0) →
    (∀ j, A 0 j * B 0 j = h 0) →
    (∀ᶠ t in 𝓝 (0 : ℝ), (∑ j, w t j) = 1 ∧ (∑ j, w t j * (A t j * B t j)) = h t) →
    HasDerivAt (fun t ↦ prescribedNextCoreNorm (w t) (A t) (B t) (h t)) dh 0

end ForsytheCG
