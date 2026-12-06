module

public import RestartedCG.QuarticExampleSobolevStatement
public import RestartedCG.SupplementDyadicStatement
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The pointwise bound on W and on s ε W in the nonlinear estimate following
(S.6.12). The eigenvector majorant is the bound (S.5.2). -/
def PrescribedFourierProfileBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (coeff : ℤ → E) (v vConj : E),
    Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖coeff k‖ ^ 2) →
    Real.sqrt ((2 * Real.pi) * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) * ‖coeff k‖ ^ 2) ≤
      supplementDyadic (-350000000) →
    ‖vConj‖ = ‖v‖ → ‖v‖ < supplementDyadic 30000 →
    ∀ τ ε s : ℝ, |ε| ≤ supplementDyadic (-500000000) → 0 ≤ s → s ≤ 1 →
      let z := (τ : ℂ) * Complex.I
      let W := Complex.exp z • v + Complex.exp (-z) • vConj +
        ∑' k : ℤ, Complex.exp ((k : ℂ) * z) • coeff k
      ‖W‖ < supplementDyadic 30002 ∧
      ‖((s * ε : ℝ) : ℂ) • W‖ < supplementDyadic (-24)

end ForsytheCG