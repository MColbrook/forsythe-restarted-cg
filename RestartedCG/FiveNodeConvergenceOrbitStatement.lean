module

public import RestartedCG.AffineReflectionDualOrbitStatement
public import RestartedCG.FiveNodeTestIntervalStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- The five-node spectral orbit after restriction, with the scalar
and coefficient limits from the energy argument. -/
structure FiveNodeSpectralOrbit
    (e : Fin 5 → ℝ) (A : Finset ℝ) (w ν : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (α h C M : ℝ) : Prop where
  ordered : StrictMono e
  disjoint : Disjoint (Finset.univ.image e) A
  energy_pos : 0 < h
  eval_error_const : 0 ≤ C
  coeff_error_const : 0 ≤ M
  product_identity : Pe * Po - Polynomial.C h =
    Lagrange.nodal (Finset.univ.image e) id * (X - Polynomial.C α)
  exterior_value : ∀ g ∈ A, (Pe * Po).eval g = -h
  energy_bounds : ∀ n, 0 < H n ∧ H n ≤ h
  energy_limit : Tendsto H atTop (𝓝 h)
  degree_primal : ∀ n, (P n).natDegree ≤ 3
  degree_even : IsMonicOfDegree Pe 3
  degree_odd : IsMonicOfDegree Po 3
  degree_dual : ∀ n, IsMonicOfDegree (K n) (A.card + 1)
  primal_weights : ∀ n x, x ∈ Finset.univ.image e ∪ A → 0 < w n x ∧ w n x ≤ 1
  dual_weights : ∀ n x, x ∈ Finset.univ.image e ∪ A → 0 < ν n x
  primal_orthogonal : ∀ n (q : ℝ[X]), q.natDegree < 3 →
    (∑ x ∈ Finset.univ.image e ∪ A, w n x * (P n * q).eval x) = 0
  dual_equations : FinitePrimalDualEquations (Finset.univ.image e ∪ A) (A.card + 1) w ν P K H
  even_primal : tendstoPolynomialCoefficients (fun n ↦ P (2 * n)) Pe
  odd_primal : tendstoPolynomialCoefficients (fun n ↦ P (2 * n + 1)) Po
  product_limit : tendstoPolynomialCoefficients (fun n ↦ P n * P (n + 1)) (Pe * Po)
  degree_error : ∀ n, (P n * P (n + 1) - Pe * Po).natDegree < 6
  eval_error : ∀ n x, x ∈ Finset.univ.image e ∪ A →
    |(P n * P (n + 1) - Pe * Po).eval x| ≤ C * (h - H n)
  coeff_error : ∀ᶠ n in atTop,
    (P n * P (n + 1) - Pe * Po).natDegree ≤ 5 ∧
      ∀ j, |(P n * P (n + 1) - Pe * Po).coeff j| ≤ M * (h - H n)
  exterior_decay : ∀ g ∈ A, Tendsto (fun n ↦ w n g) atTop (𝓝 0)

def FiveNodeConvergenceOrbit : Prop :=
  ∀ (e : Fin 5 → ℝ) (A : Finset ℝ) (w ν : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (α h C M : ℝ),
    FiveNodeSpectralOrbit e A w ν P K Pe Po H α h C M →
    ∃ we wo : ℝ → ℝ, ∀ x ∈ Finset.univ.image e ∪ A,
      Tendsto (fun n ↦ w (2 * n) x) atTop (𝓝 (we x)) ∧
        Tendsto (fun n ↦ w (2 * n + 1) x) atTop (𝓝 (wo x))

end RestartedCG
