module

public import ProofProject.SixNodeCubicGcdMorseRoots
public import ProofProject.SixNodeLinearGcdTransverseProducts

@[expose] public section


/-!
# A cubic-GCD root family as a linear-split allocation

The six analytic Morse branches at a self-dual cubic-GCD point can be
relabeled so that the even branches form the `left` cubic and the odd
branches form the `right` cubic in the existing linear-GCD allocation
interface.  The interface itself does not require the two residual
quadratic factors to be coprime at the base point; it only requires the
six roots to split away from zero.  Consequently it applies verbatim at
the cubic-GCD corner.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

/-- Relabel `[0,1,2,3,4,5]` as `[0,1,2,4,3,5]`.  Under the linear-split
convention this makes the left indices `[0,2,3]` the three even cubic-GCD
branches and the right indices `[1,4,5]` the three odd branches. -/
def sixNodeCubicGcdToLinearSplitIndex (i : Fin 6) : Fin 6 :=
  ![0, 1, 2, 4, 3, 5] i

theorem sixNodeCubicGcdToLinearSplitIndex_injective :
    Function.Injective sixNodeCubicGcdToLinearSplitIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [sixNodeCubicGcdToLinearSplitIndex] at hij ⊢

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The cubic-GCD six-root family, relabeled as a linear-split family.

At zero both displayed cubics are the same cubic with roots
`r₀,r₁,r₂`; away from zero the original cubic-GCD injectivity field
is exactly the punctured splitting required by the linear interface. -/
def toLinearSplitRootData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    SixNodeLinearGcdSplitRootData D C₀ r₀ r₁ r₂ r₁ r₂ where
  root := fun q i ↦ d.root q (sixNodeCubicGcdToLinearSplitIndex i)
  root_analyticAt := fun i ↦ d.root_analyticAt _
  root_zero := by
    funext i
    fin_cases i <;>
      simp [sixNodeCubicGcdToLinearSplitIndex, d.root_zero]
  eventually_injective_of_ne := by
    filter_upwards [d.eventually_injective_of_ne] with q hq
    intro hqzero i j hij
    apply sixNodeCubicGcdToLinearSplitIndex_injective
    exact hq hqzero hij
  eventually_fixedProduct := by
    filter_upwards [d.eventually_fixedProduct] with q hq
    rw [hq]
    have hbij : Function.Bijective sixNodeCubicGcdToLinearSplitIndex :=
      ⟨sixNodeCubicGcdToLinearSplitIndex_injective,
        (Finite.injective_iff_surjective).mp
          sixNodeCubicGcdToLinearSplitIndex_injective⟩
    exact (hbij.prod_comp
      (fun i : Fin 6 ↦ X - C (d.root q i))).symm

@[simp]
theorem toLinearSplitRootData_left_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    sixNodeLinearGcdLeft (d.toLinearSplitRootData.root 0) =
      d.positiveCubic 0 := by
  simp [toLinearSplitRootData, sixNodeLinearGcdLeft, positiveCubic,
    sixNodeCubicGcdToLinearSplitIndex]

@[simp]
theorem toLinearSplitRootData_right_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    sixNodeLinearGcdRight (d.toLinearSplitRootData.root 0) =
      d.positiveCubic 0 := by
  simp [toLinearSplitRootData, sixNodeLinearGcdRight, positiveCubic,
    sixNodeCubicGcdToLinearSplitIndex, d.root_zero]

end SixNodeCubicGcdSplitRootData

end

end ProofProject
