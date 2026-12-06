module
public import Krylov.FurtherContract
public import Krylov.OnePhysical
public import Krylov.AlternatingMR
public import Krylov.RectangularExample
public import Krylov.MetricCycles
@[expose] public section
namespace ForsytheKrylov.FurtherResult
theorem extremalPair : FurtherContract.extremalPair := by
  intro E _ _ _ _ A hA hu r p hn hr
  exact OnePhysical.one A hA hu r p hr hn
theorem alternatingMinimum : FurtherContract.AlternatingMinimum := by
  intro E _ _ _ _ A hA r s p q u best hq
  exact AlternatingMR.two_cycles A hA r s p q hq
theorem rectangularWitness : FurtherContract.RectangularWitness := KrylovAnalysis.RectangularExample.counterexample
theorem metricMinima : FurtherContract.MetricMinima := by
  intro n s A M hM b x v S D
  exact ⟨MetricCycles.weighted A M hM b x v s,
    fun hA sol h mr => MetricCycles.split A M hA hM b sol x v s h mr⟩
end ForsytheKrylov.FurtherResult
