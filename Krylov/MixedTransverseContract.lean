module

public import Krylov.MixedZeroContract

@[expose] public section

namespace KrylovAnalysis.MixedContract
open Quartic Filter
open scoped Topology

/-- The equilibrium equation has an actual analytic branch through the
certified zero. The derivative of the crossing function along this branch
is in (-5,-3). The ordered real roots vary analytically with q. -/
def TransverseBranch : Prop :=
  ∃ av qv : ℝ, |av-aCenter| ≤ radius ∧ |qv-qCenter| ≤ radius ∧
  ∃ (a : ℝ → ℝ) (u v : ℝ → Fin 8 → ℝ) (d : ℝ),
    a qv = av ∧ AnalyticAt ℝ a qv ∧
    (∀ i, AnalyticAt ℝ (fun q => u q i) qv ∧ AnalyticAt ℝ (fun q => v q i) qv) ∧
    (∀ᶠ q in 𝓝 qv, StrictMono (u q) ∧ StrictMono (v q) ∧
      (∀ i, phaseProduct (u q i) q = 1) ∧ (∀ i, phaseProduct (v q i) q = -1) ∧
      force.eval (source (a q) q (u q) (v q)) = 0) ∧
    hopf.eval (source av qv (u qv) (v qv)) = 0 ∧
    HasDerivAt (fun q => hopf.eval (source (a q) q (u q) (v q))) d qv ∧
    -5 < d ∧ d < -3

end KrylovAnalysis.MixedContract
