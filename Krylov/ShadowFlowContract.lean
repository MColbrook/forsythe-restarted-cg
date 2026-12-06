module
public import RestartedCG.TimeIndexedOrbitStatement
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KrylovTheorems

/-- The fixed-ball comparison with a specified smooth local flow.
The initial ball and the time interval through T+1 lie in its domain.
All constants in the conclusion are uniform across that ball and all
rounded harmonic blocks. -/
def FlowBlocks : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (G : E → E) (F : ℕ → E → E) (p : E) (r T α : ℝ)
    (V : Set (ℝ × E)) (Φ : ℝ → E → E),
    IsOpen U → ContDiffOn ℝ 3 G U → 0<r → 0<T → 0<α →
    IsOpen V → Icc 0 (T+1) ×ˢ Metric.closedBall p r ⊆ V →
    (∀ v∈V,Φ v.1 v.2∈U) → ContDiffOn ℝ 2 (Function.uncurry Φ) V →
    (∀ v∈V,HasDerivAt (fun t ↦ Φ t v.2) (G (Φ v.1 v.2)) v.1) →
    (∀ x∈Metric.closedBall p r,Φ 0 =ᶠ[𝓝 x] id) →
    (∃ C : ℝ, 0≤C ∧ ∃ n₀ : ℕ, 1≤n₀ ∧ ∀ n≥n₀,
      ContDiffOn ℝ 1 (F n) U ∧ ∀ x∈U,
      ‖F n x-(x+(n:ℝ)⁻¹ • G x)‖ ≤ C/(n:ℝ)^(1+α) ∧
      ‖fderiv ℝ (F n) x-(1+(n:ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ C/(n:ℝ)^(1+α)) →
    ∃ (C : ℝ) (N₀ : ℕ), 0<C ∧ 1≤N₀ ∧ ∀ N≥N₀,∀ j : ℕ,
      let b := fun i : ℕ ↦ ⌊(N : ℝ)*Real.exp ((i : ℝ)*T)⌋₊
      let m := b j
      let B := ForsytheCG.indexedComposition F m (b (j+1)-m)
      ∀ x∈Metric.closedBall p r, DifferentiableAt ℝ B x ∧
        ‖B x-Φ T x‖ ≤ C*((m:ℝ)⁻¹)^(min α 1) ∧
        ‖fderiv ℝ B x-fderiv ℝ (Φ T) x‖ ≤ C*((m:ℝ)⁻¹)^(min α 1)

end KrylovTheorems
