module

public import Krylov.MixedContract

@[expose] public section

namespace KrylovAnalysis.MixedContract
open Quartic

/-- A common real zero of the equilibrium and crossing equations for the
specified quartics. Both root families are ordered actual roots. -/
def CommonZero : Prop :=
  ∃ z : ℝ × ℝ, |z.1-aCenter| ≤ radius ∧ |z.2-qCenter| ≤ radius ∧
    ∃ u v : Fin 8 → ℝ, StrictMono u ∧ StrictMono v ∧
      (∀ i, phaseProduct (u i) z.2 = 1) ∧ (∀ i, phaseProduct (v i) z.2 = -1) ∧
      let ins := source z.1 z.2 u v
      force.eval ins = 0 ∧ hopf.eval ins = 0 ∧
      107/100000 < (c 0).eval ins ∧ (c 0).eval ins < 108/100000 ∧
      -124/100 < (c 1).eval ins ∧ (c 1).eval ins < -123/100 ∧
      -2762/100 < disc.eval ins ∧ disc.eval ins < -2760/100

end KrylovAnalysis.MixedContract
