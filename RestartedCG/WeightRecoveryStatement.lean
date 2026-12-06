module

public import Mathlib

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

/-- Recovery of the parity limits of the weights from the limiting primal and dual polynomials at
the spectral nodes. -/
def WeightRecoveryFromDualLimits : Prop :=
  ∀ (ι : Type) [Fintype ι],
    ∀ (w p K : ℕ → ι → ℝ) (H : ℕ → ℝ) (c pe po KL : ι → ℝ) (h : ℝ),
      0 < h → (∀ x, c x ≠ 0) →
      (∀ x, pe x * po x = h) →
      (∀ n x, p n x ≠ 0) →
      (∀ n x, w n x * p n x = H n * (c x * K n x)) →
      Tendsto H atTop (𝓝 h) →
      (∀ x, Tendsto (fun n ↦ p (2 * n) x) atTop (𝓝 (pe x))) →
      (∀ x, Tendsto (fun n ↦ p (2 * n + 1) x) atTop (𝓝 (po x))) →
      (∀ x, Tendsto (fun n ↦ K n x) atTop (𝓝 (KL x))) →
      Tendsto (fun n ↦ w (2 * n)) atTop (𝓝 (fun x ↦ h * (c x * KL x) / pe x)) ∧
      Tendsto (fun n ↦ w (2 * n + 1)) atTop (𝓝 (fun x ↦ h * (c x * KL x) / po x))

end ForsytheCG
