module

public import RestartedCG.LogCancellationStatement
public import RestartedCG.SixNodeOuterLagrangeStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- The six Lagrange coefficients in the logarithmic comparison are
the values of the cardinal polynomials at the exterior node. -/
def SixNodeCardinalReproduction : Prop :=
  ∀ (e : Fin 6 → ℝ) (g : ℝ) (P : ℝ[X]), StrictMono e →
    (∀ i, g ≠ e i) → P.natDegree < 6 →
    let D := Lagrange.nodal Finset.univ e
    (∑ i, (D.eval g / ((g - e i) * D.derivative.eval (e i))) * P.eval (e i)) = P.eval g

/-- Applying the logarithmic comparison directly on the six core
nodes and one exterior node forces the indicated endpoint losses. -/
def SixNodeOuterLogCancellation : Prop :=
  ∀ (e : Fin 6 → ℝ) (g : ℝ) (w : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (q : ℕ → ℝ[X]) (Q : ℝ[X]) (H : ℕ → ℝ) (h C : ℝ)
    (φ : ℕ → ℕ) (p : ℕ),
    let D := Lagrange.nodal Finset.univ e
    let L := fun i ↦ D.eval g / ((g - e i) * D.derivative.eval (e i))
    let B := fun k ↦ Real.log (w k g) + ∑ i, L i * Real.log (w k (e i))
    StrictMono e → (∀ i, g ≠ e i) → D.eval g < 0 → 0 < h → 0 ≤ C →
    (∀ i, Q.eval (e i) = h) → Q.eval g = -h →
    (∀ n, 0 < H n ∧ H n ≤ h) → Tendsto H atTop (𝓝 h) →
    (∀ n x, (x = g ∨ x ∈ Set.range e) → 0 < w n x ∧ w n x ≤ 1) →
    (∀ n x, (x = g ∨ x ∈ Set.range e) →
      w (n + 2) x = w n x * ((q n).eval x / √(H n * H (n + 1))) ^ 2) →
    (∀ n, (q n - Q).natDegree < 6) →
    (∀ n x, (x = g ∨ x ∈ Set.range e) → |(q n - Q).eval x| ≤ C * (h - H n)) →
    StrictMono φ → (∀ i, Tendsto (fun n ↦ w (2 * φ n + p) (e i)) atTop (𝓝 (W (e i)))) →
    Tendsto (fun n ↦ w n g) atTop (𝓝 0) →
    (∃ N, ∀ n ≥ N, B n ≤ B (n + 2)) ∧
    ((e 0 < g ∧ g < e 1) → W (e 2) = 0 ∨ W (e 4) = 0) ∧
    ((e 4 < g ∧ g < e 5) → W (e 1) = 0 ∨ W (e 3) = 0)

end RestartedCG
