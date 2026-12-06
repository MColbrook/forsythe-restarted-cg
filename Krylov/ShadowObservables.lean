module

public import RestartedCG.LogarithmicPhase

@[expose] public section

namespace KrylovAnalysis

open Filter Set
open scoped Topology

/-- The clock seen from the start of a tail, indexed by its offset. -/
noncomputable def logClock (N k : ℕ) : ℝ := Real.log (((N + k : ℕ) : ℝ) / N)

/-- Subsequences use strictly increasing indices. -/
def limitSet {X : Type*} [TopologicalSpace X] (u : ℕ → X) : Set X :=
  {x | ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (u ∘ i) atTop (𝓝 x)}

/-- Compactness and phase selection for any metric-valued periodic profile. -/
theorem logProfile {E : Type*} [MetricSpace E] {γ : ℝ → E} {T φ : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 < T) (hγ : Continuous γ)
    (hper : Function.Periodic γ T) (t : ℝ) :
    ∃ i : ℕ → ℕ, StrictMono i ∧
      Tendsto (fun k ↦ γ (logClock N (i k) + φ)) atTop (𝓝 (γ t)) := by
  let p : ℝ → ℝ := fun v ↦ dist (γ (v + φ)) (γ t)
  have hp : Continuous p := (hγ.comp (continuous_id.add continuous_const)).dist continuous_const
  have hperiod : Function.Periodic p T := by
    intro v
    dsimp [p]
    rw [show v + T + φ = v + φ + T by ring, hper]
  obtain ⟨i, hi, hc⟩ := RestartedCG.logarithmicPhaseAccumulation N (fun k ↦ p (logClock N k))
    p T hN hT hp hperiod (by simp [logClock]) (t - φ)
  obtain ⟨j, hj, hij⟩ := strictMono_subseq_of_tendsto_atTop hi
  refine ⟨i ∘ j, hij, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  simpa [Function.comp_def, p] using hc.comp hj.tendsto_atTop

/-- Uniformly convergent moving observations of a shadowing sequence have exactly the
values of the limiting observation on the periodic orbit as subsequential limits.
The observation and its limit need only be defined and controlled on the neighbourhood. -/
theorem observableLimits {E Y : Type*} [MetricSpace E] [MetricSpace Y]
    {U : Set E} {γ : ℝ → E} {T φ : ℝ} {N : ℕ} {z : ℕ → E}
    {Ψ : E → Y} {Ψn : ℕ → E → Y}
    (hN : 1 ≤ N) (hT : 0 < T) (hγ : Continuous γ) (hper : Function.Periodic γ T)
    (hU : ∀ t, γ t ∈ U) (hzU : ∀ᶠ k in atTop, z k ∈ U)
    (hz : Tendsto (fun k ↦ dist (γ (logClock N k + φ)) (z k)) atTop (𝓝 0))
    (hΨ : ContinuousOn Ψ U) (hu : TendstoUniformlyOn Ψn Ψ atTop U) :
    limitSet (fun k ↦ Ψn k (z k)) = Ψ '' (γ '' Icc 0 T) ∧
    ((∃ y, Tendsto (fun k ↦ Ψn k (z k)) atTop (𝓝 y)) ↔
      ∀ s t : ℝ, Ψ (γ s) = Ψ (γ t)) := by
  have hobs : Tendsto (fun k ↦ dist (Ψ (z k)) (Ψn k (z k))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε, hzU] with k hk hzk
    simpa [Real.dist_eq] using hk (z k) hzk
  have transfer {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {x : E} (hx : x ∈ U)
      (hc : Tendsto (fun k ↦ γ (logClock N (i k) + φ)) atTop (𝓝 x)) :
      Tendsto (fun k ↦ Ψn (i k) (z (i k))) atTop (𝓝 (Ψ x)) := by
    have hzi : Tendsto (z ∘ i) atTop (𝓝 x) := hc.congr_dist (hz.comp hi)
    exact ((hΨ x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hzi, hi.eventually hzU⟩)).congr_dist (hobs.comp hi)
  have refineSubseq (i : ℕ → ℕ) (hi : Tendsto i atTop atTop) :
      ∃ (t : ℝ) (j : ℕ → ℕ), StrictMono j ∧
        Tendsto (fun k ↦ Ψn (i (j k)) (z (i (j k)))) atTop (𝓝 (Ψ (γ t))) := by
    obtain ⟨_, ⟨t, rfl⟩, j, hj, hsj⟩ := (hper.compact_of_continuous hT.ne' hγ).tendsto_subseq
      (fun k ↦ mem_range_self (logClock N (i k) + φ))
    exact ⟨t, j, hj, transfer (hi.comp hj.tendsto_atTop) (hU t) hsj⟩
  have realised (t : ℝ) : Ψ (γ t) ∈ limitSet (fun k ↦ Ψn k (z k)) := by
    obtain ⟨i, hi, hc⟩ := logProfile (φ := φ) hN hT hγ hper t
    exact ⟨i, hi, transfer hi.tendsto_atTop (hU t) hc⟩
  have hI : γ '' Icc 0 T = range γ := by
    simpa [Set.uIcc_of_le hT.le] using hper.image_uIcc hT.ne' 0
  rw [hI]
  constructor
  · ext y
    constructor
    · rintro ⟨i, hi, hy⟩
      obtain ⟨t, j, hj, hsj⟩ := refineSubseq i hi.tendsto_atTop
      exact ⟨γ t, mem_range_self t, tendsto_nhds_unique hsj (hy.comp hj.tendsto_atTop)⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact realised t
  · constructor
    · rintro ⟨y, hy⟩
      have uniqueValue (t : ℝ) : Ψ (γ t) = y := by
        obtain ⟨i, hi, ht⟩ := realised t
        exact tendsto_nhds_unique ht (hy.comp hi.tendsto_atTop)
      exact fun s t ↦ (uniqueValue s).trans (uniqueValue t).symm
    · intro hconstant
      refine ⟨Ψ (γ 0), tendsto_of_subseq_tendsto fun i hi ↦ ?_⟩
      obtain ⟨t, j, _, hsj⟩ := refineSubseq i hi
      exact ⟨j, hconstant t 0 ▸ hsj⟩

/-- The distance between consecutive points tends to zero for any sequence
shadowing a Lipschitz periodic solution on the logarithmic clock. -/
theorem logShadowIncrements {E : Type*} [MetricSpace E] (γ : ℝ → E) {K : NNReal}
    (hγ : LipschitzWith K γ) {N : ℕ} (hN : 1 ≤ N) (φ : ℝ) (z : ℕ → E)
    (hz : Tendsto (fun k ↦ dist (γ (logClock N k + φ)) (z k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (z (k + 1)) (z k)) atTop (𝓝 0) := by
  let g (k : ℕ) := γ (logClock N k + φ)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNat : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hclock : Tendsto (fun k ↦ logClock N (k+1) - logClock N k) atTop (𝓝 0) := by
    apply (Real.tendsto_log_nat_add_one_sub_log.comp hNat).congr'
    exact .of_forall fun k ↦ by
      have hnk : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
      have hnks : (0 : ℝ) < ((N + (k+1) : ℕ) : ℝ) := by positivity
      dsimp only [Function.comp_apply, logClock]
      rw [Real.log_div hnks.ne' hNr.ne', Real.log_div hnk.ne' hNr.ne', ← Nat.add_assoc]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
  have hdist : Tendsto (fun k ↦ dist (g (k+1)) (g k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) (by
      simpa using (hclock.abs.const_mul (K : ℝ)))
    simpa [g, Real.dist_eq] using hγ.dist_le_mul (logClock N (k+1) + φ) (logClock N k + φ)
  have hnext : Tendsto (fun k ↦ dist (g (k+1)) (z (k+1))) atTop (𝓝 0) :=
    hz.comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) (by simpa using (hnext.add hdist).add hz)
  calc
    _ ≤ dist (z (k+1)) (g (k+1)) + dist (g (k+1)) (g k) + dist (g k) (z k) :=
      (dist_triangle (z (k+1)) (g k) (z k)).trans
        (add_le_add_left (dist_triangle (z (k+1)) (g (k+1)) (g k)) _)
    _ = _ := by rw [dist_comm (z (k+1))]

end KrylovAnalysis
