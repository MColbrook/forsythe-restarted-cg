module
public import Krylov.AuxContract
public import Krylov.Cyclic
public import Krylov.ReturnShadow
public import Krylov.PhaseDrift
@[expose] public section
namespace KrylovAnalysis
open KrylovTheorems

theorem checkedReturnMaps : ReturnMaps := fun _ _ _ _ ↦ returnShadowing
theorem checkedDrift : Drift := powerStepPhaseDrift

theorem checkedCyclic : CyclicReduction := by
  intro d _ s E _ _ R A u r hA h0 hm
  have he : A = Cyclic.shift R := by
    apply LinearMap.ext
    intro v
    funext j
    exact hA v j
  subst A
  have eqK {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →ₗ[ℝ] X) (v : X) (m : ℕ) :
      krylov B v m = Cyclic.attainable B v m :=
    Set.ext fun y ↦ (Cyclic.attainable_iff B v y m).symm
  simp_rw [eqK] at hm ⊢
  have hinit : r 0 = Cyclic.singleBlock 0 u := funext h0
  obtain ⟨hs, hmin, hstat⟩ := Cyclic.run R u s r hinit hm
  exact ⟨fun k j ↦ congrFun (hs k) j, hmin, fun h k ↦ (hstat h k).trans hinit.symm⟩
end KrylovAnalysis
