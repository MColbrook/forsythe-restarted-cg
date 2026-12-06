module

public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


namespace ForsytheCG

open Filter
open scoped Topology

/-- Variation of constants on the shifted indices `k = n - N`. The stable
kernel maps into the stable bundle. The backward kernel maps into its
complement and is the inverse evolution there. -/
def PrescribedGreenEvolution : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (A : ℕ → E →L[ℝ] E) (st cu : ℕ → ℕ → E →L[ℝ] E)
    (S U : E →L[ℝ] E) (f : ℕ → E → E) (x : ℕ → E),
    (∀ y, S y + U y = y) →
    (∀ k y, S (A k y) = A k (S y)) →
    (∀ n k y, S (st n k y) = st n k y) →
    (∀ n k y, S (cu n k y) = 0) →
    (∀ k y, st k k y = S y) →
    (∀ k y, cu k k y = U y) →
    (∀ n k, k ≤ n → ∀ y, st (n + 1) k y = A n (st n k y)) →
    (∀ n k, n < k → ∀ y, A n (cu n k y) = cu (n + 1) k y) →
    (∀ n k, n ≤ k → ∀ y, cu n (k + 1) (A k y) = cu n k y) →
    (∀ n, Summable (fun j : ℕ ↦ cu n (n + j + 1) (f (n + j) (x (n + j))))) →
    (∀ n, Tendsto (fun j : ℕ ↦ cu n (n + j) (x (n + j))) atTop (𝓝 0)) →
    ((∀ n, x n =
        (∑ k ∈ Finset.range n, st n (k + 1) (f k (x k))) -
          ∑' j : ℕ, cu n (n + j + 1) (f (n + j) (x (n + j)))) ↔
      ((∀ n, x (n + 1) = A n (x n) + f n (x n)) ∧ S (x 0) = 0))

/-- The complementary endpoint term tends to zero in the source's weighted
ball by the quarter-power backward product estimate in (S.7.7). -/
def PrescribedGreenBoundaryDecay : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (N : ℕ) (K : ℝ) (cu : ℕ → ℕ → E →L[ℝ] E) (x : ℕ → E),
    0 < N →
    (∀ n j, ‖cu n (n + j)‖ ≤
      K * (((N + (n + j) : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) →
    (∀ n, ‖x n‖ ≤ (Real.sqrt ((N + n : ℕ) : ℝ))⁻¹) →
    ∀ n, Tendsto (fun j : ℕ ↦ cu n (n + j) (x (n + j))) atTop (𝓝 0)

end ForsytheCG
