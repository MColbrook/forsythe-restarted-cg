module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

/-- Extracting the half second derivative from an exact quadratic remainder. -/
def PureCoreQuadraticJet : Prop :=
  ∀ (f R : ℝ → ℝ) (b d : ℝ),
    AnalyticAt ℝ R 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ), f t = b + d*t + t^2*R t) →
    HasDerivAt (deriv f) (2*R 0) 0

end RestartedCG
