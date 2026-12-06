module
public import Krylov.ShadowLiftedFlow
public import Krylov.ShadowLiftedTube

/-! A compact family of exact variational curves in the local flow chart. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KrylovAnalysis.FlowComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem smoothTube {U : Set E} {G : E → E} {Φ : ℝ → E → E} {K : Set E}
    {H : ℝ} {V : Set (ℝ × E)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U) (hK : IsCompact K) (_hH : 0 ≤ H)
    (hV : IsOpen V) (hKV : Icc 0 H ×ˢ K ⊆ V)
    (hDom : ∀ v ∈ V,Φ v.1 v.2 ∈ U) (flow : ContDiffOn ℝ 2 (Function.uncurry Φ) V)
    (ode : ∀ v ∈ V,HasDerivAt (fun t => Φ t v.2) (G (Φ v.1 v.2)) v.1)
    (initial : ∀ x ∈ K,Φ 0 =ᶠ[𝓝 x] id) :
    ∃ r M, 0<r ∧ 1≤M ∧ Tube U G Φ K H r M := by
  apply compactTube U G Φ K H hU hG hK
    (fun x hx t ht => hDom (t,x) (hKV ⟨ht,hx⟩)) ((lift_continuous hV flow).mono hKV)
  · intro x hx t ht
    exact lift_deriv hV flow
      (fun y hy => (hG.contDiffAt (hU.mem_nhds (hDom y hy))).differentiableAt (by norm_num))
      ode t x (hKV ⟨ht,hx⟩)
  · exact fun x hx => lift_initial (initial x hx)

end KrylovAnalysis.FlowComparison
