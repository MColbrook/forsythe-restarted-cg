module

public import RestartedCG.HopfReductionStatement

@[expose] public section


namespace RestartedCG

open Matrix
open scoped BigOperators

abbrev ReducedForceIndex := Fin 1 ⊕ Fin 2
abbrev ReducedForceState := ReducedForceIndex → ℝ

/-- A weighted expression with two external amplitudes in logarithmic coordinates. -/
noncomputable def reducedWeightedLogSum (F : Fin 2 → ℝ → ℝ) (z : ReducedForceState) : ℝ :=
  ∑ j : Fin 2, F j (z (Sum.inl 0)) * Real.exp (z (Sum.inr j))

/-- The reduced force (κ A e, (T + ell A)e − 2), expressed in the
coordinates (a, log e₀, log e₁). -/
noncomputable def reducedForce (κ : ℝ → ℝ) (A ell : Fin 2 → ℝ → ℝ)
    (T : Fin 2 → Fin 2 → ℝ → ℝ) (z : ReducedForceState) : ReducedForceState :=
  Sum.elim
    (fun _ ↦ κ (z (Sum.inl 0)) * reducedWeightedLogSum A z)
    (fun i ↦ reducedWeightedLogSum (T i) z +
      ell i (z (Sum.inl 0)) * reducedWeightedLogSum A z - 2)

/-- At a critical equilibrium, the force vanishes and its Fréchet derivative
is exactly the block matrix used in the similarity identity. The derivative
inputs are the ordinary derivatives with respect to the recovery variable. -/
def hopfForceFDerivStatement : Prop :=
  ∀ (κ : ℝ → ℝ) (A ell : Fin 2 → ℝ → ℝ)
    (T : Fin 2 → Fin 2 → ℝ → ℝ) (z : ReducedForceState) (a : ℝ) (c : Fin 2 → ℝ)
    (dκ : ℝ) (dA dEll : Fin 2 → ℝ) (dT : Fin 2 → Fin 2 → ℝ),
    z (Sum.inl 0) = a → κ a ≠ 0 →
    (∀ j, Real.exp (z (Sum.inr j)) = c j) →
    (∑ j : Fin 2, A j a * c j) = 0 →
    (∀ i, (∑ j : Fin 2, T i j a * c j) = 2) →
    HasDerivAt κ dκ a →
    (∀ j, HasDerivAt (A j) (dA j) a) →
    (∀ i, HasDerivAt (ell i) (dEll i) a) →
    (∀ i j, HasDerivAt (T i j) (dT i j) a) →
    let p : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ∑ j : Fin 2, c j * dA j
    let b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ A j a * c j
    let g : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ∑ j : Fin 2, c j * dT i j
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ell i a
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ T i j a * c j
    reducedForce κ A ell T z = 0 ∧
    HasFDerivAt (reducedForce κ A ell T)
      ((hopfForceDerivative (κ a) p b g L S).toLin').toContinuousLinearMap z

end RestartedCG
