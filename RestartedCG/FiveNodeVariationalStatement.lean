module

public import RestartedCG.RayleighStatement

@[expose] public section


open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheCG

set_option linter.unusedVariables false

/-- Normalize the dual polynomial to take the value one at the trial point. -/
noncomputable def normalizedDualAt (K : ℝ[X]) (z : ℝ) : ℝ[X] :=
  C ((K.eval z)⁻¹) * K

/-- The quadratic form used in the five-node case. -/
noncomputable def fiveNodeEnergy (X : Finset ℝ) (ν : ℝ → ℝ) (z : ℝ) (f : ℝ[X]) : ℝ :=
  ∑ x ∈ X, ν x * (f.eval x) ^ 2 / (z - x)

/-- The normalized dual polynomial minimizes the quadratic form on the
degree-constrained polynomials with value one at the trial point. -/
def FiveNodeEnergyMinimum : Prop :=
  ∀
    (X S : Finset ℝ) (ν : ℝ → ℝ) (K : ℝ[X]) (z : ℝ)
    (hν : ∀ x ∈ X, 0 ≤ ν x) (hS : S.Nonempty) (hK : K.Monic)
    (hdeg : K.natDegree = S.card) (hroot : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ p : ℝ[X], p.natDegree < S.card → finiteMoment X ν (K * p) = 0)
    (hzX : z ∉ X) (hzK : K.eval z ≠ 0) (hz : ∀ ξ ∈ S, ξ ≤ z),
    (normalizedDualAt K z).natDegree ≤ S.card ∧
    (normalizedDualAt K z).eval z = 1 ∧
    (∀ f : ℝ[X], f.natDegree ≤ S.card → f.eval z = 1 →
      fiveNodeEnergy X ν z (normalizedDualAt K z) ≤ fiveNodeEnergy X ν z f)

/-- Orthogonality reduces the quadratic form at its minimizer to a Cauchy sum. -/
def FiveNodeEnergyCauchy : Prop :=
  ∀
    (X : Finset ℝ) (ν : ℝ → ℝ) (K : ℝ[X]) (z : ℝ)
    (hdeg : 0 < K.natDegree)
    (hortho : ∀ p : ℝ[X], p.natDegree < K.natDegree → finiteMoment X ν (K * p) = 0)
    (hzX : z ∉ X) (hzK : K.eval z ≠ 0),
    fiveNodeEnergy X ν z (normalizedDualAt K z) =
      ∑ x ∈ X, ν x * (normalizedDualAt K z).eval x / (z - x)

/-- The minimum expressed by the first barycentric interpolation formula for the primal
polynomial. -/
def FiveNodeEnergyNodal : Prop :=
  ∀
    (X : Finset ℝ) (ν : ℝ → ℝ) (K P : ℝ[X]) (z H : ℝ)
    (hdeg : 0 < K.natDegree) (hP : P.degree < X.card)
    (hortho : ∀ p : ℝ[X], p.natDegree < K.natDegree → finiteMoment X ν (K * p) = 0)
    (hzX : z ∉ X) (hzK : K.eval z ≠ 0) (hH : H ≠ 0)
    (hdual : ∀ x ∈ X, ν x * K.eval x =
      P.eval x / (H * (Lagrange.nodal X id).derivative.eval x)),
    fiveNodeEnergy X ν z (normalizedDualAt K z) =
      P.eval z / (H * (Lagrange.nodal X id).eval z * K.eval z)

/-- The two-step dual transport evaluates the intermediate trial polynomial. -/
def FiveNodeEnergyTransport : Prop :=
  ∀
    (X : Finset ℝ) (ν₀ ν₂ : ℝ → ℝ) (K₀ K₁ : ℝ[X]) (z H₀ H₁ : ℝ)
    (hK₀ : K₀.eval z ≠ 0) (hK₁ : K₁.eval z ≠ 0) (hH₁ : H₁ ≠ 0)
    (htransport : ∀ x ∈ X,
      ν₂ x * (K₁.eval x) ^ 2 = (H₀ / H₁) * (ν₀ x * (K₀.eval x) ^ 2)),
    fiveNodeEnergy X ν₂ z (normalizedDualAt K₁ z) =
      (H₀ * (K₀.eval z) ^ 2 / (H₁ * (K₁.eval z) ^ 2)) *
        fiveNodeEnergy X ν₀ z (normalizedDualAt K₀ z)

/-- The normalized minimum ratios agree with the adjacent ratios of the
products of two consecutive primal evaluations. -/
def FiveNodeRatioIdentity : Prop :=
  ∀
    (P₀ P₁ P₂ K₀ K₁ K₂ H₀ H₁ H₂ D : ℝ)
    (hP₀ : P₀ ≠ 0) (hP₁ : P₁ ≠ 0)
    (hK₀ : K₀ ≠ 0) (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0)
    (hH₀ : H₀ ≠ 0) (hH₁ : H₁ ≠ 0) (hH₂ : H₂ ≠ 0) (hD : D ≠ 0),
    (P₁ * P₂ * K₁ / (H₂ * K₂)) / (P₀ * P₁ * K₀ / (H₁ * K₁)) =
      (P₂ / (H₂ * D * K₂)) /
        ((H₀ * K₀ ^ 2 / (H₁ * K₁ ^ 2)) * (P₀ / (H₀ * D * K₀)))

/-- The sign of the first of two successive minima determines the direction of the variational
inequality. -/
def FiveNodeRatioMonotone : Prop :=
  ∀
    (R₀ R₁ m₀ m₂ C : ℝ) (hR₀ : 0 < R₀) (hC : 0 < C)
    (hmin : m₂ ≤ C * m₀) (hr : R₁ / R₀ = m₂ / (C * m₀)),
    (m₀ < 0 → R₀ ≤ R₁) ∧ (0 < m₀ → R₁ ≤ R₀)

/-- The limiting value and eventual monotonicity of the positive ratios give the logarithmic sign
inequality. -/
def FiveNodeLogLimit : Prop :=
  ∀
    (R : ℕ → ℝ) (h Q D : ℝ) (hh : 0 < h) (hQ : 0 < Q) (hD : D ≠ 0)
    (hR : ∀ᶠ k in atTop, 0 < R k)
    (hmon : ∀ᶠ k in atTop, (0 < D → R k ≤ R (k + 1)) ∧ (D < 0 → R (k + 1) ≤ R k))
    (hlim : Tendsto R atTop (𝓝 (Q / h))),
    ∀ᶠ k in atTop, Real.log (h * R k / Q) / D ≤ 0

end ForsytheCG
