module

public import RestartedCG.GenericCoreDivisionStatement
public import ProofProject.TwoRestartNonlinearFactorChart

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- Polynomial form of the reproducing kernel in the external insertion
calculation. The quotient gives the continued divided difference at
the two interpolation points. -/
noncomputable def externalCoreKernel (Δ P : ℝ[X]) (a g c : ℝ) : ℝ[X] :=
  let f (x : ℝ) := Δ.eval x / P.eval x
  let L := C (f a) + (X - C a) * C ((f g - f a) / (g - a))
  let D := (X - C a) * (X - C g)
  C (P.eval g / c) * ((Δ - P * (L + D)) /ₘ D)

def GenericExternalKernelFormula : Prop :=
  ∀ (s : ℕ) (ξ w : Fin (s + 2) → ℝ) (P : ℝ[X]) (a g c : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let K := externalCoreKernel Δ P a g c
    let f (x : ℝ) := Δ.eval x / P.eval x
    let d := (f g - f a) / (g - a)
    0 < s → Function.Injective ξ → IsMonicOfDegree P s →
    (∀ i, ξ i ≠ a) → (∀ i, ξ i ≠ g) → g ≠ a →
    P.eval a ≠ 0 → P.eval g ≠ 0 → c ≠ 0 →
    (∀ i, w i * P.eval (ξ i) = c * (ξ i - a) / Δ.derivative.eval (ξ i)) →
    K.natDegree < s ∧
    (∀ t, (t - a) * (t - g) * K.eval t =
      P.eval g / c * (Δ.eval t - P.eval t * (f a + (t - a) * d + (t - a) * (t - g)))) ∧
    (∀ v : ℝ[X], v.natDegree < s → ∑ i, w i * K.eval (ξ i) * v.eval (ξ i) = v.eval g)

end RestartedCG
