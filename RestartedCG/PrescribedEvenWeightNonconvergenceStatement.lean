module

public import RestartedCG.QuarticExamplePhaseStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

/-- The visible first Fourier coefficient gives nonconvergence of the
actual even weight trajectory through the fixed first core weight. -/
def PrescribedEvenWeightNonconvergence : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (a : E →L[ℝ] ℝ) (γ : ℝ → E) (z : ℕ → E) (W : ℕ → Fin 8 → ℝ)
    (i : Fin 8) (T q ξ Δ' : ℝ),
    0 < T → Continuous γ → Function.Periodic γ T →
    (2*Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2*Real.pi),
      a (γ (T*θ/(2*Real.pi))) * Real.cos θ) = prescribedAmplitude →
    (ProofProject.restartFourFminus q).eval ξ = 0 → Δ' ≠ 0 →
    Tendsto (fun k ↦ z k-γ (prescribedHarmonicTime k)) atTop (𝓝 0) →
    (∀ k, 0 < W k i) →
    (∀ k, W k i = prescribedCoreWeight q ξ Δ' (a (z k))) →
    ¬ ∃ limit, Tendsto W atTop (𝓝 limit)

end ForsytheCG
