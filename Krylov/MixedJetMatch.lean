module

public import Krylov.MixedMatch
public import Krylov.MixedDerivatives

import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic

theorem derivativeMatch : checkFormula certRow branchSlope 1996 = true := by decide +kernel
theorem driftMatches : ∀ i : Fin 2, checkFormula certRow (centerDrift i.val) driftNodes[i.val]! = true := by
  decide +kernel
theorem defectsMatch : ∀ i : Fin 2,
    checkFormula certRow (rowDefect i.val 0) defectNodes[i.val]!.1 = true ∧
    checkFormula certRow (rowDefect i.val 1) defectNodes[i.val]!.2 = true := by
  decide +kernel

end KrylovAnalysis.Mixed
