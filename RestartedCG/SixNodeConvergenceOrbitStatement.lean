module

public import RestartedCG.SixNodeDualRootFromOrbitStatement
public import RestartedCG.SixNodeOuterLogCancellationStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- The restricted six-node primal and dual orbits. -/
structure SixNodeSpectralOrbit
    (e : Fin 6 → ℝ) (A : Finset ℝ) (w ν : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h C : ℝ) : Prop where
  ordered : StrictMono e
  disjoint : Disjoint (Finset.univ.image e) A
  energy_pos : 0 < h
  error_const : 0 ≤ C
  product_identity : Pe * Po - Polynomial.C h = Lagrange.nodal (Finset.univ.image e) id
  external_value : ∀ g ∈ A, (Lagrange.nodal (Finset.univ.image e) id).eval g = -2 * h
  limiting_cubics : ∀ p : ℝ[X], p = Pe ∨ p = Po → IsMonicOfDegree p 3 ∧
    ∃ (T : Finset ℝ) (u : ℝ → ℝ), T ⊆ Finset.univ.image e ∧ 3 < T.card ∧
      (∀ x ∈ T, 0 < u x) ∧
      (∀ q : ℝ[X], q.natDegree < 3 → (∑ x ∈ T, u x * (p * q).eval x) = 0)
  energy_bounds : ∀ n, 0 < H n ∧ H n ≤ h
  degree_dual : ∀ n, IsMonicOfDegree (K n) (A.card + 2)
  primal_weights : ∀ n x, x ∈ Finset.univ.image e ∪ A → 0 < w n x ∧ w n x ≤ 1
  dual_weights : ∀ n x, x ∈ Finset.univ.image e ∪ A → 0 < ν n x
  dual_orthogonal : ∀ n (q : ℝ[X]), q.natDegree < A.card + 2 →
    (∑ x ∈ Finset.univ.image e ∪ A, ν n x * (K n * q).eval x) = 0
  nodal_recovery : ∀ n x, x ∈ Finset.univ.image e ∪ A →
    w n x * (P n).eval x = H n * (K n).eval x /
      (Lagrange.nodal (Finset.univ.image e ∪ A) id).derivative.eval x
  primal_update : ∀ n x, x ∈ Finset.univ.image e ∪ A →
    w (n + 1) x = w n x * (P n).eval x ^ 2 / H n
  dual_update : ∀ n x, x ∈ Finset.univ.image e ∪ A →
    (K (n + 1)).eval x = (P n * P (n + 1)).eval x * (K n).eval x / H (n + 1)
  weight_transport : ∀ n x, x ∈ Finset.univ.image e ∪ A →
    ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 =
      H n / H (n + 1) * (ν n x * ((K n).eval x) ^ 2)
  degree_error : ∀ n, (P n * P (n + 1) - Pe * Po).natDegree < 6
  eval_error : ∀ n x, x ∈ Finset.univ.image e ∪ A →
    |(P n * P (n + 1) - Pe * Po).eval x| ≤ C * (h - H n)
  energy_limit : Tendsto H atTop (𝓝 h)
  even_primal : ∀ x ∈ Finset.univ.image e ∪ A,
    Tendsto (fun n ↦ (P (2 * n)).eval x) atTop (𝓝 (Pe.eval x))
  odd_primal : ∀ x ∈ Finset.univ.image e ∪ A,
    Tendsto (fun n ↦ (P (2 * n + 1)).eval x) atTop (𝓝 (Po.eval x))
  external_decay : ∀ g ∈ A, Tendsto (fun n ↦ w n g) atTop (𝓝 0)

/-- An outer exterior node forces one of the two corresponding
gap endpoints at every joint subsequential root limit. -/
def SixNodeSpectralClusterAlternatives : Prop :=
  ∀ (e : Fin 6 → ℝ) (A : Finset ℝ) (w ν : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h C : ℝ),
    SixNodeSpectralOrbit e A w ν P K Pe Po H h C →
    ∀ (N : ℕ) (ρ σ : ℕ → ℝ),
      (∀ n, ρ n ∈ Set.Icc (e 1) (e 2) ∧ σ n ∈ Set.Icc (e 3) (e 4)) →
      (∀ n, (K (N + n)).IsRoot (ρ n) ∧ (K (N + n)).IsRoot (σ n)) →
      ∀ (u : ℝ × ℝ) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun n ↦ (ρ (φ n), σ (φ n))) atTop (𝓝 u) →
      ((∃ g ∈ A, g ∈ Set.Ioo (e 0) (e 1)) → u.1 = e 2 ∨ u.2 = e 4) ∧
      ((∃ g ∈ A, g ∈ Set.Ioo (e 4) (e 5)) → u.1 = e 1 ∨ u.2 = e 3)

def SixNodeConvergenceOrbit : Prop :=
  ∀ (e : Fin 6 → ℝ) (A : Finset ℝ) (w ν : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h C : ℝ),
    SixNodeSpectralOrbit e A w ν P K Pe Po H h C →
    ∃ (ρ σ : ℝ) (we wo : ℝ → ℝ),
      ρ ∈ Set.Icc (e 1) (e 2) ∧ σ ∈ Set.Icc (e 3) (e 4) ∧
      (∃ (N : ℕ) (ρs σs : ℕ → ℝ),
        (∀ n, ρs n ∈ Set.Ioo (e 1) (e 2) ∧ σs n ∈ Set.Ioo (e 3) (e 4) ∧
          (K (N + n)).IsRoot (ρs n) ∧ (K (N + n)).IsRoot (σs n)) ∧
        Tendsto ρs atTop (𝓝 ρ) ∧ Tendsto σs atTop (𝓝 σ)) ∧
      (∀ z, Tendsto (fun n ↦ (K n).eval z) atTop
        (𝓝 ((Lagrange.nodal A id * (X - Polynomial.C ρ) * (X - Polynomial.C σ)).eval z))) ∧
      (∀ x ∈ Finset.univ.image e ∪ A,
        Tendsto (fun n ↦ w (2 * n) x) atTop (𝓝 (we x)) ∧
        Tendsto (fun n ↦ w (2 * n + 1) x) atTop (𝓝 (wo x))) ∧
      (∀ i : Fin 6,
        we (e i) = h * ((e i - ρ) * (e i - σ)) /
          ((Lagrange.nodal Finset.univ e).derivative.eval (e i) * Pe.eval (e i)) ∧
        wo (e i) = h * ((e i - ρ) * (e i - σ)) /
          ((Lagrange.nodal Finset.univ e).derivative.eval (e i) * Po.eval (e i))) ∧
      (∀ g ∈ A, we g = 0 ∧ wo g = 0)

end RestartedCG
