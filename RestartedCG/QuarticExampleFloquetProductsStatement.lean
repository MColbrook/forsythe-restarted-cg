module

public import RestartedCG.EulerProductEnvelopeStatement
public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


namespace ForsytheCG

/-- The Euler factors in chronological composition order. -/
noncomputable def prescribedFloquetForward {A : Type} [Ring A] [Algebra ℝ A]
    (B : A) (m n : ℕ) : A :=
  (((Finset.Ico m n).sort (· ≤ ·)).reverse.map fun j : ℕ ↦ (1 : A) + (j : ℝ)⁻¹ • B).prod

/-- The exact power bounds (S.7.7) at the prescribed starting index,
from the exponential rates and the norm of the Floquet generator. -/
def PrescribedFloquetProducts : Prop :=
  ∀ (A : Type) [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A],
    ∀ (B Pst Pcu : A),
      ‖B‖ ≤ supplementDyadic 18200000 →
      (∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • B) * Pst‖ ≤
        supplementDyadic 20000000 * Real.exp (-(7*s/8))) →
      (∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp ((-s) • B) * Pcu‖ ≤
        supplementDyadic 20000000 * Real.exp (s/8)) →
      ∀ m n : ℕ, prescribedStart ≤ m → m ≤ n →
        let V := prescribedFloquetForward B m n
        ∃ W : A, V * W = 1 ∧ W * V = 1 ∧
          ‖V * Pst‖ ≤ supplementDyadic 100000000 * ((m : ℝ) / n) ^ (3/4 : ℝ) ∧
          ‖W * Pcu‖ ≤ supplementDyadic 100000000 * ((n : ℝ) / m) ^ (1/4 : ℝ)

end ForsytheCG
