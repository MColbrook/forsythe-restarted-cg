module
public import Krylov.HermitianMinimal
public import Krylov.HermitianDual

/-! # Recovery of the signed residuals from the reciprocal dual polynomial -/
@[expose] public section
noncomputable section
open Polynomial Filter ProofProject
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι]

/-- Compactness on the unit sphere makes a coordinate tend to zero if
it vanishes at each cluster point. -/
theorem zero_coordinate {y : ℕ → ι → ℝ} (hu : ∀ k, ∑ i, y k i^2 = 1) (i : ι)
    (hz : ∀ (u : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (y ∘ φ) atTop (𝓝 u) → u i = 0) :
    Tendsto (fun k ↦ y k i) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_contra! he
  have hf : ∃ᶠ k in atTop, ε ≤ dist (y k i) 0 :=
    frequently_atTop.mpr (fun n ↦ he n)
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨u,ψ,hψ,hy⟩ := unitSequence_has_convergent_subsequence (fun k ↦ hu (φ k))
  have heq := hz u (φ ∘ ψ) (hφ.comp hψ) hy
  have hi := tendsto_pi_nhds.mp hy i
  rw [heq] at hi
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hi ε hε
  exact (not_lt_of_ge (hbad (ψ N))) (hN N le_rfl)

/-- A convergent vector of squared coordinates on a parity fixes all
cluster points up to independent signs. The vanishing increments then
give convergence of the signed vectors on that parity. -/
theorem signed_of_squared {y : ℕ → ι → ℝ} (hu : ∀ k, ∑ i, y k i^2 = 1)
    (hreg : Tendsto (fun k ↦ dist (y (k+1)) (y k)) atTop (𝓝 0))
    (w : ι → ℝ) (hw : ∀ i, Tendsto (fun k ↦ y k i^2) atTop (𝓝 (w i))) :
    ∃ u, Tendsto y atTop (𝓝 u) := by
  classical
  apply unitSequence_tendsto_of_finite_clusterSet hu hreg
  let F (sgn : ι → Bool) (i : ι) := if sgn i then Real.sqrt (w i) else -Real.sqrt (w i)
  apply (Set.finite_range F).subset
  rintro u ⟨φ,hφ,hφu⟩
  refine ⟨fun i ↦ decide (0 ≤ u i),funext fun i ↦ ?_⟩
  have hs : u i^2 = w i := tendsto_nhds_unique ((tendsto_pi_nhds.mp hφu i).pow 2)
    ((hw i).comp hφ.tendsto_atTop)
  by_cases hi : 0 ≤ u i
  · simp [F,hi,←hs]
  · simp [F,hi,←hs,Real.sqrt_sq_eq_abs,abs_of_neg (lt_of_not_ge hi)]

/-- On any phase, dual-value convergence recovers the squared weights at
all nodes of the limiting level set. Every other coordinate tends to zero. -/
theorem weight_recovery_phase {y : ℕ → ι → ℝ} (hu : ∀ k, ∑ i, y k i^2 = 1)
    (H : ℕ → ℝ) (P K : ℕ → ι → ℝ) (c Pe Q : ι → ℝ) {h : ℝ}
    (hrel : ∀ k i, y k i^2 * P k i = H k * c i * K k i)
    (hH : Tendsto H atTop (𝓝 h)) (hp : ∀ i, Tendsto (fun k ↦ P k i) atTop (𝓝 (Pe i)))
    (hn : ∀ i, Q i = h → Pe i ≠ 0)
    (hz : ∀ (u : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 u) →
      ∀ i, u i ≠ 0 → Q i = h)
    (hK : ∀ i, ∃ L, Tendsto (fun k ↦ K k i) atTop (𝓝 L)) :
    ∃ w : ι → ℝ, ∀ i, Tendsto (fun k ↦ y k i^2) atTop (𝓝 (w i)) := by
  classical
  suffices hc : ∀ i, ∃ a : ℝ, Tendsto (fun k ↦ y k i^2) atTop (𝓝 a) by
    choose w hw using hc
    exact ⟨w,hw⟩
  intro i
  by_cases hi : Q i = h
  · obtain ⟨L,hL⟩ := hK i
    refine ⟨h*c i*L/Pe i,?_⟩
    have hP := (hp i).eventually_ne (hn i hi)
    apply (((hH.mul_const _).mul hL).div (hp i) (hn i hi)).congr'
    filter_upwards [hP] with k hk
    exact (div_eq_iff hk).mpr (hrel k i).symm
  · refine ⟨0,?_⟩
    have ht := zero_coordinate hu i fun u φ hφ hφu ↦
      by_contra fun hnul ↦ hi (hz u φ hφ hφu i hnul)
    simpa using ht.pow 2

end ForsytheKrylov.Hermitian
