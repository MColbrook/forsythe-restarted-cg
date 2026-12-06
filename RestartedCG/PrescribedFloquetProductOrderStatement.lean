module

public import RestartedCG.QuarticExampleFloquetProductsStatement

@[expose] public section


namespace ForsytheCG

/-- The two end-factor identities for the actual chronological Euler
products, with the identity on the diagonal. -/
def PrescribedFloquetProductOrder : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℝ R],
  ∀ (B : R),
    (∀ n, prescribedFloquetForward B n n = 1) ∧
    (∀ m n, m ≤ n → prescribedFloquetForward B m (n + 1) =
      (1 + (n : ℝ)⁻¹ • B) * prescribedFloquetForward B m n) ∧
    (∀ m n, m < n → prescribedFloquetForward B m n =
      prescribedFloquetForward B (m + 1) n * (1 + (m : ℝ)⁻¹ • B))

/-- Algebraic identities for the stable and complementary kernels from the
same Euler products and their two-sided inverse. -/
def PrescribedFloquetKernelEvolution : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℝ R],
  ∀ (B S U : R) (W : ℕ → ℕ → R) (N : ℕ),
    let V := prescribedFloquetForward B
    let A (k : ℕ) := (1 : R) + (k : ℝ)⁻¹ • B
    let st (n k : ℕ) := V k n * S
    let cu (n k : ℕ) := W n k * U
    Commute B S →
    Commute B U →
    S * S = S →
    S * U = 0 →
    (∀ n k, N ≤ n → n ≤ k → V n k * W n k = 1 ∧ W n k * V n k = 1) →
    (∀ n k, ¬(N ≤ n ∧ n ≤ k) → W n k = 1) →
    (∀ k, S * A k = A k * S) ∧
    (∀ n k, S * st n k = st n k) ∧
    (∀ n k, S * cu n k = 0) ∧
    (∀ k, st k k = S) ∧
    (∀ k, N ≤ k → cu k k = U) ∧
    (∀ n k, k ≤ n → st (n + 1) k = A n * st n k) ∧
    (∀ n k, N ≤ n → n < k → A n * cu n k = cu (n + 1) k) ∧
    (∀ n k, N ≤ n → n ≤ k → cu n (k + 1) * A k = cu n k)

end ForsytheCG
