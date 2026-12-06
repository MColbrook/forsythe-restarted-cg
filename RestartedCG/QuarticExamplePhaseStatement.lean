module

public import RestartedCG.QuarticExampleContractionsStatement
public import RestartedCG.HarmonicPhaseStatement
public import ProofProject.Definitions

@[expose] public section


open Polynomial Filter
open scoped Topology

namespace ForsytheCG

/-- The sampled harmonic time at the prescribed starting index. -/
noncomputable def prescribedHarmonicTime (j : ℕ) : ℝ :=
  ProofProject.harmonicMeshTime (prescribedStart - 1) j

/-- The affine core weight in (S.8) at the selected core node. The
denominator is the value of the derivative of the six-node nodal polynomial. -/
noncomputable def prescribedCoreWeight (q ξ Δ' a : ℝ) : ℝ :=
  (ξ - a) * (ProofProject.restartFourQ q).eval ξ / Δ'

/-- The actual Fourier-amplitude condition and the shadow error imply
distinct subsequential limits of a squared residual coordinate. The
coordinate sequence y refers to the even restarts, indexed by j. -/
def PrescribedPhaseVisibleNonconvergence : Prop :=
  ∀ (a : ℝ → ℝ) (aObs y error : ℕ → ℝ) (T q ξ Δ' : ℝ),
    0 < T → Continuous a → Function.Periodic a T →
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), a (T * θ / (2 * Real.pi)) * Real.cos θ) =
        prescribedAmplitude →
    (ProofProject.restartFourFminus q).eval ξ = 0 → Δ' ≠ 0 →
    Tendsto (fun j ↦ aObs j - a (prescribedHarmonicTime j)) atTop (𝓝 0) →
    Tendsto error atTop (𝓝 0) →
    (∀ j, (y j) ^ 2 = prescribedCoreWeight q ξ Δ' (aObs j) + error j) →
    ∃ ℓ₁ ℓ₂ : ℝ, ℓ₁ ≠ ℓ₂ ∧ ∃ j₁ j₂ : ℕ → ℕ,
      Tendsto j₁ atTop atTop ∧ Tendsto j₂ atTop atTop ∧
      Tendsto (fun n ↦ (y (j₁ n)) ^ 2) atTop (𝓝 ℓ₁) ∧
      Tendsto (fun n ↦ (y (j₂ n)) ^ 2) atTop (𝓝 ℓ₂)

end ForsytheCG