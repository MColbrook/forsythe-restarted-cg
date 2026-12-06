module

public import Mathlib

@[expose] public section


namespace RestartedCG

open scoped BigOperators Topology
open Filter Polynomial

universe u

/-- The sum of weighted logarithms on the persistent nodes used in the
cancellation argument. -/
noncomputable def logWeightSum {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (w : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ S, a i * Real.log (w k i)

/-- Logarithmic cancellation for the finite spectral measure. -/
def CancellationByInterpolation : Prop :=
  ∀ {ι : Type u} [DecidableEq ι]
    (U V J : Finset ι) (nodes a W : ι → ℝ) (w : ℕ → ι → ℝ)
    (q : ℕ → ℝ[X]) (Q : ℝ[X]) (H : ℕ → ℝ) (h K : ℝ) (s : ℕ)
    (_hs : 0 < s) (_hK : 0 ≤ K) (_hh : 0 < h) (_hdisj : Disjoint U V)
    (_hQpos : ∀ i ∈ U, Q.eval (nodes i) = h)
    (_hQneg : ∀ i ∈ V, Q.eval (nodes i) = -h)
    (_hHpos : ∀ k, 0 < H k) (_hHle : ∀ k, H k ≤ h)
    (_hHlim : Tendsto H atTop (𝓝 h))
    (_hwpos : ∀ k i, i ∈ U ∪ V → 0 < w k i)
    (_hwone : ∀ k i, i ∈ U ∪ V → w k i ≤ 1)
    (_hupdate : ∀ k i, i ∈ U ∪ V →
      w (k + 2) i = w k i * ((q k).eval (nodes i) / √(H k * H (k + 1))) ^ 2)
    (_hdeg : ∀ k, (q k - Q).natDegree < 2 * s)
    (_herr : ∀ k i, i ∈ U ∪ V →
      |(q k - Q).eval (nodes i)| ≤ K * (h - H k))
    (_hmoment : ∀ p : ℝ[X], p.natDegree < 2 * s →
      (∑ i ∈ U, a i * p.eval (nodes i)) = ∑ i ∈ V, a i * p.eval (nodes i))
    (_hB : 0 < ∑ i ∈ V, a i)
    (φ : ℕ → ℕ) (p : ℕ) (_hφ : StrictMono φ)
    (_hsub : ∀ i ∈ U ∪ V,
      Tendsto (fun m ↦ w (2 * φ m + p) i) atTop (𝓝 (W i)))
    (_hJpos : ∀ i ∈ J, 0 < W i) (_hVvan : ∀ i ∈ V, W i = 0),
    (∃ k₀, ∀ k ≥ k₀,
      logWeightSum (U ∪ V) a w k ≤ logWeightSum (U ∪ V) a w (k + 2)) ∧
    (∃ i ∈ U ∪ V, i ∉ J ∧ a i < 0)

/-- Convex-hull condition for persistent nodes with negative limiting multiplier. -/
def SpectralLocationOfPersistentNegativeNodes : Prop :=
  ∀ {ι : Type u} [DecidableEq ι]
    (U V J : Finset ι) (nodes W : ι → ℝ) (w : ℕ → ι → ℝ)
    (q : ℕ → ℝ[X]) (Q : ℝ[X]) (H : ℕ → ℝ) (h K : ℝ) (s : ℕ)
    (_hs : 0 < s) (_hK : 0 ≤ K) (_hh : 0 < h) (_hdisj : Disjoint U V)
    (_hQpos : ∀ i ∈ U, Q.eval (nodes i) = h)
    (_hQneg : ∀ i ∈ V, Q.eval (nodes i) = -h)
    (_hHpos : ∀ k, 0 < H k) (_hHle : ∀ k, H k ≤ h)
    (_hHlim : Tendsto H atTop (𝓝 h))
    (_hwpos : ∀ k i, i ∈ U ∪ V → 0 < w k i)
    (_hwone : ∀ k i, i ∈ U ∪ V → w k i ≤ 1)
    (_hupdate : ∀ k i, i ∈ U ∪ V →
      w (k + 2) i = w k i * ((q k).eval (nodes i) / √(H k * H (k + 1))) ^ 2)
    (_hdeg : ∀ k, (q k - Q).natDegree < 2 * s)
    (_herr : ∀ k i, i ∈ U ∪ V →
      |(q k - Q).eval (nodes i)| ≤ K * (h - H k))
    (φ : ℕ → ℕ) (p : ℕ) (_hφ : StrictMono φ)
    (_hsub : ∀ i ∈ U ∪ V,
      Tendsto (fun m ↦ w (2 * φ m + p) i) atTop (𝓝 (W i)))
    (_hJpos : ∀ i ∈ J, 0 < W i) (_hVvan : ∀ i ∈ V, W i = 0),
    Set.InjOn nodes J → J ⊆ U → J.card ≤ 2 * s →
    (J.card = 2 * s → V = ∅) ∧
      (J.card < 2 * s → V.Nonempty →
        (0 : Fin (2 * s - J.card) → ℝ) ∉ convexHull ℝ
          ((fun i (j : Fin (2 * s - J.card)) ↦
            (Lagrange.nodal J nodes).eval (nodes i) * nodes i ^ (j : ℕ)) '' (V : Set ι)))

end RestartedCG
