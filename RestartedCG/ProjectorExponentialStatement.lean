module

public import RestartedCG.QuarticExampleFourierStatement
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section


open Set

namespace ForsytheCG

/-- Exponentiation of a finite spectral decomposition. -/
def ProjectorExponential : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ∀ (ι : Type) [Fintype ι], ∀ (J : A) (P : ι → A) (eig : ι → ℂ),
      (∑ i, P i) = 1 → (∀ i, J * P i = eig i • P i) →
      ∀ t : ℂ, NormedSpace.exp (t • J) = ∑ i, Complex.exp (t * eig i) • P i

/-- Bounds for the constant comparison equation in S.7, including
the one-period bound used in the monodromy perturbation estimate. -/
def PrescribedComparisonGrowth : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ∀ (J : A) (P : Fin 7 → A) (ω : ℝ),
      (∑ i, P i) = 1 → (∀ i, J * P i = fourierSpectrumValue ω i • P i) →
      (∀ i j, P i * P j = if i = j then P i else 0) →
      (∀ i, ‖P i‖ ≤ supplementDyadic 18100000) →
      (∀ t : ℝ, t ∈ Icc (0 : ℝ) 2 → ‖NormedSpace.exp ((t : ℂ) • J)‖ ≤ supplementDyadic 18100009) ∧
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • J) * P 0‖ ≤
        supplementDyadic 18100003 * Real.exp (-t)) ∧
      (∀ t : ℝ, t ≤ 0 → ‖NormedSpace.exp ((t : ℂ) • J) * (1 - P 0)‖ ≤
        supplementDyadic 18100003)

end ForsytheCG
