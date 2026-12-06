module
public import Krylov.ApplicationsContract
public import Krylov.CyclicThreshold
public import Krylov.Richardson
public import Krylov.FixedMetric
public import Krylov.DirectionMap

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace KrylovAnalysis
open KrylovTheorems

private theorem tensor_iff {d n s : ℕ} [NeZero d] (B : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ → ZMod d → RSpace n) : tensorRun d s B r ↔ CyclicThreshold.blockRun B d s r := by
  simp only [tensorRun,CyclicThreshold.blockRun,least,Cyclic.isMinimum,Cyclic.attainable_iff,krylov,
    Set.mem_setOf_eq]; rfl

theorem cyclicThreshold : KrylovTheorems.CyclicThreshold := by
  intro d _ s
  constructor
  · intro hs n B hB u r h0 hr
    exact CyclicThreshold.small B hB s hs u r (funext h0) ((tensor_iff B r).mp hr)
  · intro hs m
    obtain ⟨B,u,r,hB,h0,hr,hn,hdiv⟩ := CyclicThreshold.large (d:=d) s hs
    exact ⟨B,u,r,hB,congrFun h0,(tensor_iff B r).mpr hr,hn,hdiv⟩

theorem richardsonEndpoints : RichardsonEndpoints := by
  intro E _ _ A s _ r u h0 M K hr hu
  apply Richardson.endpoint_orbits A s r u h0 hr
  intro k
  simpa only [Cyclic.isMinimum,Cyclic.attainable_iff,least,krylov,Set.mem_setOf_eq] using hu k

theorem fixedMetrics : FixedMetrics := by
  intro n A W hW S E weight
  exact ⟨ForsytheKrylov.FixedMetric.weighted_conjugacy A W hW,
         ForsytheKrylov.FixedMetric.split A W hW⟩

theorem directionEquivalence : DirectionEquivalence := by
  intro E F _ _ _ _ T r h
  exact DirectionMap.iff_convergence T r h

end KrylovAnalysis
