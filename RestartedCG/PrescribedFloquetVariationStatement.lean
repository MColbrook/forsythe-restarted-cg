module

public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open Set

namespace ForsytheCG

/-- The fixed point's frequency correction places the comparison
multipliers in their prescribed Floquet disks. -/
def PrescribedFloquetFrequency : Prop :=
  ∀ (ω ν Ω T : ℝ), Ω = ω+ν → 0 < Ω → T = 2*Real.pi/Ω → T < 2 →
    |ν| ≤ supplementDyadic (-359999999) → |T*ω-2*Real.pi| ≤ 1/2048

/-- The variational coefficient stays in the prescribed perturbation
tube, using the derivative separately along the equilibrium branch
and in the state variables at the corrected parameter. -/
def PrescribedFloquetVariation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (G₁ : ℝ → E → E →L[ℝ] E) (z γ : ℝ → E)
      (J₁ : ℝ → E →L[ℝ] E) (q μ : ℝ),
      let J := fun q ↦ G₁ q (z q)
      let qₚ := q+μ
      let radius := supplementDyadic (-359999999)
      let amax := supplementDyadic (-499969998)
      let D := supplementDyadic 3000000
      |μ| ≤ radius →
      (∀ r ∈ Icc (q-radius) (q+radius), HasDerivAt J (J₁ r) r ∧ ‖J₁ r‖ ≤ supplementDyadic 24200001) →
      (∀ t, ‖γ t-z qₚ‖ ≤ amax) →
      (∀ v, ‖v‖ ≤ amax → ‖G₁ qₚ (z qₚ+v)-J qₚ‖ ≤ D*‖v‖) →
      ∀ t, ‖G₁ qₚ (γ t)-J q‖ < supplementDyadic (-300000000)

end ForsytheCG
