module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

/-- Logarithmic interpolation data for the five-node recurrence. -/
noncomputable def fiveNodeXi (h H₁ : ℝ) (q Q b₀ b₁ : ℝ → ℝ) : ℝ → ℝ :=
  (fun z ↦ Real.log (q z / Q z)) + (fun _ ↦ Real.log (h / H₁)) + b₀ - b₁

/-- The potential, with `I` the interpolant followed by evaluation at `g`. -/
noncomputable def fiveNodePotential (I : (ℝ → ℝ) → ℝ) (H : ℝ) (b : ℝ → ℝ) (g : ℝ) : ℝ :=
  Real.log H + b g + I b

/-- The two terms in the increment whose first-order contributions cancel. -/
noncomputable def fiveNodePotentialResidual
    (I : (ℝ → ℝ) → ℝ) (h g : ℝ) (q Q : ℝ → ℝ) : ℝ :=
  Real.log (|q g| / h) + I (fun z ↦ Real.log (q z / Q z))

/-- Linearity, preservation of constants, and the logarithmic transport law
give the one-step lower bound for the potential. -/
def fiveNodePotentialIncrementStatement : Prop :=
  ∀ (I : (ℝ → ℝ) → ℝ) (h H₀ H₁ g : ℝ) (q Q b₀ b₁ : ℝ → ℝ),
    0 < h → 0 < H₀ → 0 < H₁ → q g ≠ 0 →
    I (fiveNodeXi h H₁ q Q b₀ b₁) =
      I (fun z ↦ Real.log (q z / Q z)) + Real.log (h / H₁) + I b₀ - I b₁ →
    I (fiveNodeXi h H₁ q Q b₀ b₁) ≤ 0 →
    b₁ g - b₀ g = Real.log (|q g| / H₁) →
    Real.log (h ^ 2 / (H₀ * H₁)) + fiveNodePotentialResidual I h g q Q ≤
      fiveNodePotential I H₁ b₁ g - fiveNodePotential I H₀ b₀ g

/-- A quadratic bound on the cancellation error and convergence of the
norms to `h` imply eventual monotonicity of the potential. -/
def fiveNodePotentialMonotoneStatement : Prop :=
  ∀ (I : (ℝ → ℝ) → ℝ) (h g M : ℝ) (Q : ℝ → ℝ)
    (H : ℕ → ℝ) (q b : ℕ → ℝ → ℝ),
    0 < h → 0 ≤ M → Tendsto H atTop (𝓝 h) →
    (∀ᶠ k in atTop, 0 < H k ∧ H k ≤ h ∧ 0 < H (k + 1) ∧ H (k + 1) ≤ h ∧ q k g ≠ 0) →
    (∀ᶠ k in atTop, I (fiveNodeXi h (H (k + 1)) (q k) Q (b k) (b (k + 1))) =
        I (fun z ↦ Real.log (q k z / Q z)) + Real.log (h / H (k + 1)) + I (b k) - I (b (k + 1)) ∧
      I (fiveNodeXi h (H (k + 1)) (q k) Q (b k) (b (k + 1))) ≤ 0 ∧
      b (k + 1) g - b k g = Real.log (|q k g| / H (k + 1))) →
    (∀ᶠ k in atTop, |fiveNodePotentialResidual I h g (q k) Q| ≤ M * (h - H k) ^ 2) →
    ∀ᶠ k in atTop, fiveNodePotential I (H k) (b k) g ≤
      fiveNodePotential I (H (k + 1)) (b (k + 1)) g

/-- The eventually nondecreasing potential cannot tend to minus infinity
through its exterior logarithm on a subsequence with the other terms
bounded above. -/
def fiveNodePotentialContradictionStatement : Prop :=
  ∀ (I : (ℝ → ℝ) → ℝ) (g M : ℝ) (H : ℕ → ℝ) (b : ℕ → ℝ → ℝ) (φ : ℕ → ℕ),
    StrictMono φ →
    (∀ᶠ k in atTop, fiveNodePotential I (H k) (b k) g ≤
      fiveNodePotential I (H (k + 1)) (b (k + 1)) g) →
    Tendsto (fun n ↦ b (φ n) g) atTop atBot →
    (∀ᶠ n in atTop, Real.log (H (φ n)) + I (b (φ n)) ≤ M) → False

end RestartedCG
