module

public import RestartedCG.CanonicalMultiplierLimitsStatement

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

private theorem boundedDegree_eval_tendsto {s : ℕ} (p : ℕ → ℝ[X]) (q : ℝ[X])
    (hp : ∀ k, (p k).natDegree ≤ s) (hq : q.natDegree ≤ s)
    (h : ∀ j, Tendsto (fun k ↦ (p k).coeff j) atTop (𝓝 (q.coeff j)))
    (t : ℝ) : Tendsto (fun k ↦ (p k).eval t) atTop (𝓝 (q.eval t)) := by
  have ep (k : ℕ) := (p k).eval_eq_sum_range' (Nat.lt_succ_of_le (hp k)) t
  have eq := q.eval_eq_sum_range' (Nat.lt_succ_of_le hq) t
  rw [eq]
  simp only [ep]
  apply tendsto_finsetSum
  intro j hj
  exact (h j).mul_const (t ^ j)

theorem canonicalMultiplierLimits.{u} : CanonicalMultiplierLimits.{u} := by
  intro ι _ s lam w Pe Po h T H P a hh hde hdo hOrb hH hCe hCo
  constructor
  · intro n i
    have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hidx, hOrb (2*n+1), hOrb (2*n)]
    change T (T (w (2 * n))) i = w (2 * n) i * a n i
    have hT (v : ι → ℝ) (i : ι) : T v i = v i * (P v).eval (lam i) ^ 2 / H v := rfl
    have hOdd : T (w (2 * n)) = w (2 * n + 1) := (hOrb (2 * n)).symm
    rw [hT (T (w (2 * n))), hT (w (2 * n)), div_mul_eq_mul_div, div_div, hOdd]
    dsimp only [a]
    rw [mul_pow]
    simp only [div_eq_mul_inv]
    ring
  · intro i
    have hdeg (v : ι → ℝ) : (P v).natDegree ≤ s :=
      generalMonicPolynomial_natDegree_le s (generalMonicCoefficients s lam v)
    have he := boundedDegree_eval_tendsto (fun n ↦ P (w (2 * n))) Pe (fun _ ↦ hdeg _) hde hCe (lam i)
    have ho := boundedDegree_eval_tendsto (fun n ↦ P (w (2 * n + 1))) Po (fun _ ↦ hdeg _) hdo hCo (lam i)
    have hφe : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
    have hφo : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
    have hh₀ := hH.comp hφe
    have hh₁ := hH.comp hφo
    have hq := (he.mul ho).pow 2
    have hProd := hq.div (hh₀.mul hh₁) (mul_ne_zero hh.ne' hh.ne')
    change Tendsto (fun n ↦ a n i) atTop (𝓝 (((Pe.eval (lam i) * Po.eval (lam i)) ^ 2) / (h * h)))
    exact hProd

end RestartedCG
