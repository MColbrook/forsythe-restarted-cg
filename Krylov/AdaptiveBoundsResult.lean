module
public import Krylov.AdaptiveExtrema
public import Krylov.AdaptiveBoundsContract
@[expose] public section
namespace KrylovAnalysis.Adaptive
theorem adaptiveBounds : KrylovTheorems.AdaptiveBounds := by
  intro s _ x hx hx0 L D opt
  refine ⟨fun w v hw hv => candidate_proportional L w v (cardinal_ne_zero x hx hx0) hw hv,?_⟩
  intro α hα r p h0 hr u
  have run : Run x α r p := by simpa only [Run,Fintype.card_fin,powerWeight,energy] using hr
  have F := exactFormula x hx hx0 α r p h0 run
  refine ⟨fun k j b hb => denominator_lower L (r k) α (cardinal_ne_zero x hx hx0) (F k).1 j b hb,?_⟩
  rintro ⟨i,j,hij⟩
  rcases lt_or_gt_of_ne hij with h|h
  · exact extrema x hx hx0 α hα r p h0 run i j h
  · exact extrema x hx hx0 α hα r p h0 run j i h
end KrylovAnalysis.Adaptive
