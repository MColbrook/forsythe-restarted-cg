module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section


/-!
# Eventual increments of analytic coefficients

An analytic scalar coefficient is locally Lipschitz. Consequently, along a
convergent parameter sequence, any eventual bound for the parameter increment
at a prescribed nonnegative scale gives the same kind of bound for the
coefficient increment. This isolates the analytic mean-value step used in the
selected-source construction.
-/

namespace ProofProject

noncomputable section

open Filter

/-- A real-analytic scalar coefficient preserves an eventual scaled increment
bound along every sequence converging to its base point. -/
theorem AnalyticAt.exists_eventually_abs_comp_succ_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀)
    {z : ℕ → E} (hz : Tendsto z atTop (nhds x₀))
    {S : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (_hS : ∀ n, 0 ≤ S n)
    (hstep : ∀ᶠ n in atTop, ‖z (n + 1) - z n‖ ≤ C * S n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      |f (z (n + 1)) - f (z n)| ≤ D * S n := by
  obtain ⟨K, t, ht, hLip⟩ :=
    (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hz_mem : ∀ᶠ n in atTop, z n ∈ t := hz.eventually ht
  have hz_succ_mem : ∀ᶠ n in atTop, z (n + 1) ∈ t := by
    have hshift := (hz.comp (tendsto_add_atTop_nat 1)).eventually ht
    change ∀ᶠ n in atTop, t (z (n + 1))
    simpa [Nat.add_comm] using hshift
  let D : ℝ := K * C
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [hz_mem, hz_succ_mem, hstep] with n hn hn_succ hn_step
  have hLip_n := hLip.dist_le_mul (z (n + 1)) hn_succ (z n) hn
  have hLip_n' :
      |f (z (n + 1)) - f (z n)| ≤ (K : ℝ) * ‖z (n + 1) - z n‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip_n
  calc
    |f (z (n + 1)) - f (z n)|
        ≤ (K : ℝ) * ‖z (n + 1) - z n‖ := hLip_n'
    _ ≤ (K : ℝ) * (C * S n) :=
      mul_le_mul_of_nonneg_left hn_step K.coe_nonneg
    _ = D * S n := by simp [D, mul_assoc]

/-- Finite-coordinate form of the analytic increment lemma.

It is enough to control every coordinate by the same nonnegative scale.
The finite Pi-space carries the sup norm, so passing to the ambient norm
does not introduce a dimension-dependent constant. -/
theorem AnalyticAt.exists_eventually_abs_comp_pi_succ_sub_le
    {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hf : AnalyticAt ℝ f x₀)
    {z : ℕ → ι → ℝ} (hz : Tendsto z atTop (nhds x₀))
    {S : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hS : ∀ n, 0 ≤ S n)
    (hstep : ∀ᶠ n in atTop, ∀ i,
      |z (n + 1) i - z n i| ≤ C * S n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      |f (z (n + 1)) - f (z n)| ≤ D * S n := by
  apply AnalyticAt.exists_eventually_abs_comp_succ_sub_le hf hz hC hS
  filter_upwards [hstep] with n hn
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (hS n))).2
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hn i

end

end ProofProject
