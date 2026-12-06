module

public import Mathlib

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- On the left and right outer gaps, exactly the listed cardinal
coefficients for the six ordered nodes are negative. Indices start at zero. -/
def SixNodeOuterLagrangeSigns : Prop :=
  ∀ (e : Fin 6 → ℝ) (g : ℝ), StrictMono e →
    let D := Lagrange.nodal Finset.univ e
    let L := fun i ↦ D.eval g / ((g - e i) * D.derivative.eval (e i))
    D.eval g < 0 →
    ((e 0 < g ∧ g < e 1) → ∀ i, L i < 0 ↔ i = 2 ∨ i = 4) ∧
    ((e 4 < g ∧ g < e 5) → ∀ i, L i < 0 ↔ i = 1 ∨ i = 3)

/-- For a bounded-below product with a vanishing external factor,
some core coordinate with negative exponent vanishes in the limit. -/
def VanishingWeightWithNegativeExponent.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (a W : ι → ℝ) (w : ℕ → ι → ℝ) (g : ℕ → ℝ) (c : ℝ),
    0 < c → (∀ n i, 0 < w n i ∧ w n i ≤ 1) →
    (∀ i, Tendsto (fun n ↦ w n i) atTop (𝓝 (W i))) →
    Tendsto g atTop (𝓝 0) →
    (∀ᶠ n in atTop, c ≤ g n * ∏ i, (w n i) ^ (a i)) →
    (∀ n i, 0 ≤ a i → (w n i) ^ (a i) ≤ 1) ∧
      (∃ i, a i < 0 ∧ W i = 0)

/-- Combining the cardinal signs and the lower bound on the weight
product gives the two alternatives in the six-node argument. -/
def SixNodeOuterWeightVanishing : Prop :=
  ∀ (e : Fin 6 → ℝ) (g : ℝ), StrictMono e →
    let D := Lagrange.nodal Finset.univ e
    let L := fun i ↦ D.eval g / ((g - e i) * D.derivative.eval (e i))
    D.eval g < 0 →
    ∀ (w : ℕ → Fin 6 → ℝ) (W : Fin 6 → ℝ) (externalWeight : ℕ → ℝ) (c : ℝ),
      0 < c → (∀ n i, 0 < w n i ∧ w n i ≤ 1) →
      (∀ i, Tendsto (fun n ↦ w n i) atTop (𝓝 (W i))) →
      Tendsto externalWeight atTop (𝓝 0) →
      (∀ᶠ n in atTop, c ≤ externalWeight n * ∏ i, (w n i) ^ (L i)) →
      ((e 0 < g ∧ g < e 1) → W 2 = 0 ∨ W 4 = 0) ∧
      ((e 4 < g ∧ g < e 5) → W 1 = 0 ∨ W 3 = 0)

end RestartedCG
