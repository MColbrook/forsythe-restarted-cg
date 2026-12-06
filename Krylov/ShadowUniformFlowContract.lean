module
public import RestartedCG.TimeIndexedOrbitStatement
@[expose] public section
namespace KrylovTheorems
open Set Filter
open scoped Topology
/-- The nonlinear flow and a single fixed initial ball are obtained from the ODE.
The same radius, flow, error constant, and initial index apply to every phase and every sufficiently late block. -/
def UniformOrbitFlowBlocks : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (G : E → E) (γ : ℝ → E) (F : ℕ → E → E) (T α : ℝ),
    IsOpen U → ContDiffOn ℝ 3 G U → 0<T → 0<α → Function.Periodic γ T →
    (∀ t,γ t∈U ∧ HasDerivAt γ (G (γ t)) t) →
    (∃ C : ℝ,0≤C ∧ ∃ n₀ : ℕ,1≤n₀ ∧ ∀ n≥n₀,
      ContDiffOn ℝ 1 (F n) U ∧ ∀ x∈U,
      ‖F n x-(x+(n:ℝ)⁻¹ • G x)‖≤C/(n:ℝ)^(1+α) ∧
      ‖fderiv ℝ (F n) x-(1+(n:ℝ)⁻¹ • fderiv ℝ G x)‖≤C/(n:ℝ)^(1+α)) →
    ∃ r>0, ∃ (V : Set (ℝ×E)) (Φ : ℝ → E → E), IsOpen V ∧
      (∀ φ : ℝ,Icc 0 (T+1) ×ˢ Metric.closedBall (γ φ) r ⊆ V) ∧ ContDiffOn ℝ 2 (Function.uncurry Φ) V ∧
      (∀ v∈V,Φ v.1 v.2∈U ∧ HasDerivAt (fun t => Φ t v.2) (G (Φ v.1 v.2)) v.1) ∧
      (∀ x,Φ 0 x=x) ∧ (∀ φ t,Φ t (γ φ)=γ (φ+t)) ∧
      ∃ C>0, ∃ N₀ : ℕ,1≤N₀ ∧ ∀ N≥N₀,∀ j : ℕ,
        let b := fun i : ℕ => ⌊(N:ℝ)*Real.exp ((i:ℝ)*T)⌋₊
        let m := b j
        let B := ForsytheCG.indexedComposition F m (b (j+1)-m)
        ∀ φ : ℝ,∀ x∈Metric.closedBall (γ φ) r,DifferentiableAt ℝ B x ∧
          ‖B x-Φ T x‖≤C*((m:ℝ)⁻¹)^(min α 1) ∧
          ‖fderiv ℝ B x-fderiv ℝ (Φ T) x‖≤C*((m:ℝ)⁻¹)^(min α 1)
end KrylovTheorems
