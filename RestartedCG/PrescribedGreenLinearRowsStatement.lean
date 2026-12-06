module

public import RestartedCG.QuarticExampleConvolutionStatement

@[expose] public section


namespace ForsytheCG

/-- The scalar row bounds give absolute convergence and the operator norm
estimate on the actual vector-valued Green sums. -/
def PrescribedGreenLinearRows : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (N : ℕ) (K D : ℝ) (st cu : ℕ → ℕ → E →L[ℝ] E) (g : ℕ → E),
    0 < N → 0 ≤ K → 0 ≤ D →
    (∀ n i, i < n → ‖st (N + n) (N + i + 1)‖ ≤
      K * (((N + i + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (3/4 : ℝ)) →
    (∀ n i, ‖cu (N + n) (N + (n + i) + 1)‖ ≤
      K * (((N + (n + i) + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) →
    (∀ i, ‖g i‖ ≤ D / (((N + i : ℕ) : ℝ) ^ 2)) →
    ∀ n,
      Summable (fun i : ℕ ↦ cu (N + n) (N + (n + i) + 1) (g (n + i))) ∧
      ‖(Real.sqrt ((N + n : ℕ) : ℝ)) •
        ((∑ i ∈ Finset.range n, st (N + n) (N + i + 1) (g i)) -
          ∑' i : ℕ, cu (N + n) (N + (n + i) + 1) (g (n + i)))‖ ≤
      (44 * K / 3) * D / Real.sqrt N

end ForsytheCG
