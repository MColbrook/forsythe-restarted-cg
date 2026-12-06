module
public import Mathlib
@[expose] public section
noncomputable section
namespace KrylovAnalysis.FlowComparison
open Set Filter Function
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth localization about a compact part of an orbit. -/
theorem smooth_cutoff {K U : Set E} (kc : IsCompact K) (uo : IsOpen U) (sub : K⊆U)
    (G : E → E) (hd : ContDiffOn ℝ 3 G U) :
    ∃ W : Set E, IsOpen W ∧ K⊆W ∧ W⊆U ∧ ∃ f : E → E,ContDiff ℝ 2 f ∧ EqOn f G W := by
  obtain ⟨V,vo,kv,vu⟩ := kc.exists_isOpen_closure_subset (uo.mem_nhdsSet.mpr sub)
  obtain ⟨W,wo,kw,wv⟩ := kc.exists_isOpen_closure_subset (vo.mem_nhdsSet.mpr kv)
  obtain ⟨b,bd,_,sb,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=2) vo isClosed_closure wv
  refine ⟨W,wo,kw,(subset_closure.trans wv).trans (subset_closure.trans vu),
    fun x => b x • G x,?_,fun x hx => by simpa only [(one x).mp (subset_closure hx),one_smul]⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x∈U
  · exact bd.contDiffAt.smul (((hd.of_le (by norm_num)).contDiffAt (uo.mem_nhds hx)))
  · have outside : x∈(closure V)ᶜ := fun h => hx (vu h)
    apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with y hy
    have ny : y∉support b := fun h => hy (subset_closure (sb ▸ h))
    simp [(notMem_support.mp ny)]

end KrylovAnalysis.FlowComparison
