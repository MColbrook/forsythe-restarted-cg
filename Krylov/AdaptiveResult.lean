module
public import Krylov.Adaptive
public import Krylov.AdaptiveContract
@[expose] public section
namespace KrylovAnalysis.Adaptive

theorem adaptiveWeights : KrylovTheorems.AdaptiveWeights := by
  intro s _ x hx hx0 α hα r p h0 h
  have hr : Run x α r p := by simpa [Run, energy, powerWeight] using h
  intro L u norm y
  have hf := exactFormula x hx hx0 α r p h0 hr
  refine ⟨fun k i ↦ ⟨(hf k).1 i, (hf k).2 i⟩, fun k i j ↦
    logDifference x hx hx0 α hα r p h0 hr i j k, ?_, ?_, ?_⟩
  · rintro rfl
    exact unweightedPeriod x hx hx0 r p h0 hr
  · intro hp b
    have he : ∃ j, ∀ i, if b.val=0 then u 0 i ≤ u 0 j else u 0 j ≤ u 0 i := by
      by_cases hb : b.val=0
      · obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (u 0) Finset.univ_nonempty
        exact ⟨j, fun i ↦ by simpa [hb] using hj i (Finset.mem_univ i)⟩
      · obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (u 0) Finset.univ_nonempty
        exact ⟨j, fun i ↦ by simpa [hb] using hj i (Finset.mem_univ i)⟩
    obtain ⟨j,hj⟩ := he
    exact ⟨j,hj,parityLimit x hx hx0 α hp r p h0 hr b.val (by omega) j hj⟩
  · rintro hp ⟨i,j,hij⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact vanishingRatio x hx hx0 α hp r p h0 hr i j h
    · exact vanishingRatio x hx hx0 α hp r p h0 hr j i h
end KrylovAnalysis.Adaptive
