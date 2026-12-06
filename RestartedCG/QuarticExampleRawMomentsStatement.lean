module

public import ProofProject.GeneralCoefficientStep
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

/-- The entries of the matrix and right side of (S.2.3) are signed
moments of the independent weight vector at the fixed nodes. -/
noncomputable def prescribedMoment (nodes : Fin 8 → ℝ) (r : ℕ) :
    (Fin 8 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 8, (nodes i) ^ r • ContinuousLinearMap.proj i

noncomputable def prescribedRawGram (nodes w : Fin 8 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  finiteMomentGram 4 nodes (fun i ↦ w i * nodes i)

noncomputable def prescribedRawMomentRhs (nodes w : Fin 8 → ℝ) (r : Fin 4) : ℝ :=
  prescribedMoment nodes r w

/-- The exact moment derivatives used for the fixed-node part of the
weight-map bounds in S.4. The row sum represents the maximum operator norm. -/
def PrescribedRawMomentBounds : Prop :=
  ∀ nodes : Fin 8 → ℝ, (∀ i, nodes i ∈ Set.Ioo 1 10) →
    (∀ w : Fin 8 → ℝ, ∀ r s : Fin 4,
      HasFDerivAt (fun x ↦ prescribedRawGram nodes x r s)
        (prescribedMoment nodes (1 + (r : ℕ) + (s : ℕ))) w) ∧
    (∀ w : Fin 8 → ℝ, ∀ r : Fin 4,
      HasFDerivAt (fun x ↦ prescribedRawMomentRhs nodes x r) (prescribedMoment nodes r) w ∧
      ‖prescribedMoment nodes r‖ < supplementDyadic 13) ∧
    (∀ w : Fin 8 → ℝ, (∀ i, |w i| ≤ 2) → ∀ r : Fin 4,
      |prescribedRawMomentRhs nodes w r| < supplementDyadic 14) ∧
    (∀ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ r : Fin 4, prescribedRawGram nodes w r r) < supplementDyadic 26) ∧
    (∀ h : Fin 8 → ℝ, ∀ r : Fin 4,
      (∑ s : Fin 4, |prescribedRawGram nodes h r s|) ≤ 11110000 * ∑ i : Fin 8, |h i|) ∧
    (∀ h : Fin 8 → ℝ, ∀ r : Fin 4,
      (∑ s : Fin 4, |prescribedRawGram nodes h r s|) ≤ 88880000 * ‖h‖) ∧
    (∀ w w' : Fin 8 → ℝ, (∑ i, |w i - w' i|) ≤ 8 * supplementDyadic (-1000000) →
      ∀ r : Fin 4,
      (∑ s : Fin 4, |prescribedRawGram nodes w r s - prescribedRawGram nodes w' r s|) <
        supplementDyadic (-999972))

end ForsytheCG