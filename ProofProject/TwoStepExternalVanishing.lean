module

public import ProofProject.TwoStepResonance

@[expose] public section


/-!
# Vanishing of nonresonant restart-two coordinates
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem unitSequence_coord_tendsto_zero_of_cluster_zero
    {z : ℕ → ι → ℝ} (hunit : ∀ n, ∑ i, z n i ^ 2 = 1) (i : ι)
    (hcluster : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {zStar : ι → ℝ},
      Tendsto (fun n ↦ z (φ n)) atTop (𝓝 zStar) → zStar i = 0) :
    Tendsto (fun n ↦ z n i) atTop (𝓝 0) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hchoose (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ ε ≤ dist (z n i) 0 := by
    obtain ⟨n, hn, hfar⟩ := hbad N
    exact ⟨n, hn, hfar⟩
  choose next hnext hfar using hchoose
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ m ↦ next (m + 1))
  have hφstep (n : ℕ) : φ n < φ (n + 1) := by
    change φ n < next (φ n + 1)
    exact (Nat.lt_succ_self _).trans_le (hnext (φ n + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ hφstep
  have hfarφ (n : ℕ) : ε ≤ dist (z (φ n) i) 0 := by
    cases n with
    | zero => exact hfar 0
    | succ n => exact hfar (φ n + 1)
  have hsubunit (n : ℕ) : ∑ j, z (φ n) j ^ 2 = 1 := hunit (φ n)
  obtain ⟨zStar, θ, hθ, hzStar⟩ :=
    unitSequence_has_convergent_subsequence hsubunit
  let ψ : ℕ → ℕ := fun n ↦ φ (θ n)
  have hψ : StrictMono ψ := hφ.comp hθ
  have hzStar' : Tendsto (fun n ↦ z (ψ n)) atTop (𝓝 zStar) := hzStar
  have hzero : zStar i = 0 := hcluster hψ hzStar'
  have hcoord := tendsto_pi_nhds.1 hzStar' i
  rw [hzero] at hcoord
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcoord) ε hε
  exact (not_lt_of_ge (hfarφ (θ N))) (hN N (le_refl N))

theorem twoStepOrbit_even_nonresonant_coord_tendsto_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE aO bO h : ℝ}
    (hq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
        (spectralWeight (y (k + 1))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)))
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h))
    (i : ι)
    (hi : lam i ∉ twoStepResonantValues lam aE bE aO bO h) :
    Tendsto (fun n ↦ y (2 * n) i) atTop (𝓝 0) := by
  apply unitSequence_coord_tendsto_zero_of_cluster_zero
    (fun n ↦ (hblock (2 * n)).1) i
  intro φ hφ yStar hyStar
  by_contra hnonzero
  have hmem : lam i ∈ activeSpectralValues lam yStar := by
    rw [activeSpectralValues, Finset.mem_image]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonzero⟩, rfl⟩
  exact hi (twoStepOrbit_evenCluster_active_resonant hblock hq hH hφ hyStar hmem)

theorem twoStepOrbit_odd_nonresonant_coord_tendsto_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE aO bO h : ℝ}
    (hq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
        (spectralWeight (y (k + 1))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)))
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h))
    (i : ι)
    (hi : lam i ∉ twoStepResonantValues lam aE bE aO bO h) :
    Tendsto (fun n ↦ y (2 * n + 1) i) atTop (𝓝 0) := by
  let z : ℕ → ι → ℝ := fun k ↦ y (k + 1)
  have hzblock : ∀ k, IsTwoStepSpectralBlock lam (z k) (z (k + 1)) := by
    intro k
    simpa [z, Nat.add_assoc] using hblock (k + 1)
  have hzq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (z k))
        (spectralWeight (z (k + 1))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)) := by
    intro t
    convert (hq t).comp (tendsto_add_atTop_nat 1) using 1
    ext k
    simp [z, Nat.add_assoc]
  have hzH : Tendsto (twoStepOrbitEnergy lam z) atTop (𝓝 h) := by
    convert hH.comp (tendsto_add_atTop_nat 1) using 1
    ext k
    simp [twoStepOrbitEnergy, z]
  simpa [z, Nat.add_assoc] using
    twoStepOrbit_even_nonresonant_coord_tendsto_zero hzblock hzq hzH i hi

theorem twoStepOrbit_nonresonant_weight_tendsto_zero_by_parity
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE aO bO h : ℝ}
    (hq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
        (spectralWeight (y (k + 1))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)))
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h))
    (i : ι)
    (hi : lam i ∉ twoStepResonantValues lam aE bE aO bO h) :
    Tendsto (fun n ↦ spectralWeight (y (2 * n)) i) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ spectralWeight (y (2 * n + 1)) i) atTop (𝓝 0) := by
  constructor
  · have ht := (twoStepOrbit_even_nonresonant_coord_tendsto_zero hblock hq hH i hi).pow 2
    simpa [spectralWeight] using ht
  · have ht := (twoStepOrbit_odd_nonresonant_coord_tendsto_zero hblock hq hH i hi).pow 2
    simpa [spectralWeight] using ht

end

end ProofProject
