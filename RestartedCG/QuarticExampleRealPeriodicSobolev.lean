module

public import RestartedCG.QuarticExampleRealPeriodicSobolevStatement
public import RestartedCG.QuarticExamplePeriodicParseval

@[expose] public section


open MeasureTheory
open scoped BigOperators

namespace ForsytheCG

theorem prescribedRealPeriodicSobolev : PrescribedRealPeriodicSobolev := by
  intro n a ha hsum
  choose f hf using fun j : Fin n ↦ (prescribedPeriodicSobolevRealization (a j) (hsum j)).exists
  refine ⟨f, ?_, fun j ↦ (hf j).1, fun j ↦ (hf j).2.1, ?_⟩
  · intro j
    constructor
    · apply (prescribedPeriodicFourierReality (f j).1).2
      intro k
      rw [(hf j).1, (hf j).1, ha]
    · apply (prescribedPeriodicFourierReality (f j).2).2
      intro k
      rw [(hf j).2.1, (hf j).2.1, ha]
      simp [Int.cast_neg, star_mul, Complex.conj_I]
      ring
  · have hS (S : Finset (Fin n)) :
        HasSum (fun k : ℤ ↦ ∑ j ∈ S, (2 * Real.pi) * ((1 + (k : ℝ) ^ 2) * ‖a j k‖ ^ 2))
          (∑ j ∈ S, (prescribedScalarSquaredL2 (f j).1 + prescribedScalarSquaredL2 (f j).2)) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj hS =>
        simpa only [Finset.sum_insert hj] using ((hf j).2.2).add hS
    convert hS Finset.univ using 1
    funext k
    simp only [Finset.mul_sum]

end ForsytheCG

#print axioms ForsytheCG.prescribedRealPeriodicSobolev
