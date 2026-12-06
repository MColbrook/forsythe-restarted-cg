module

public import Mathlib

@[expose] public section


/-! Polynomial lifts of restarted residuals through Chebyshev fibres. -/

namespace RestartedCG

open scoped BigOperators Polynomial
open Polynomial Set

/-- The linear copying map on coordinates in a fibre of size `d`. -/
noncomputable def duplicateCoordinates {ι : Type*} (d : ℕ) (v : ι → ℝ) : ι × Fin d → ℝ :=
  fun ia ↦ v ia.1 / Real.sqrt d

/-- The rescaled Chebyshev polynomial defining the fibres. -/
noncomputable def chebyshevMap (d : ℕ) : ℝ[X] :=
  C 16 * (1 - C ((-1 : ℝ) ^ d) * (Chebyshev.T ℝ (d : ℤ)).comp (X - 1))

/-- Polynomial composition transfers all monomial moments. -/
def polyMomentTransferStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (m d : ℕ) (p φ : ℝ[X])
    (nodes w : ι → ℝ) (x : ι → Fin d → ℝ) (moment : ℕ → ℝ[X])
    (_hp : p.natDegree = m) (_hφ : φ.natDegree = d)
    (_hp0 : p.eval 0 = 1) (_hφ0 : φ.eval 0 = 0)
    (_hfibre : ∀ i a, φ.eval (x i a) = nodes i)
    (_hmoment : ∀ j < m * d, ∀ i,
      (moment j).eval (nodes i) = (∑ a : Fin d, x i a ^ j) / d)
    (_hdegree : ∀ j < m * d, (moment j).natDegree ≤ j / d)
    (_horth : ∀ q : ℝ[X], q.natDegree < m →
      ∑ i, w i * p.eval (nodes i) * q.eval (nodes i) = 0),
    (p.comp φ).natDegree = m * d ∧ (p.comp φ).eval 0 = 1 ∧
      ∀ j < m * d, ∑ ia : ι × Fin d,
        (w ia.1 / d) * (p.comp φ).eval (x ia.1 ia.2) * x ia.1 ia.2 ^ j = 0

/-- Coordinate duplication preserves the Euclidean distance. -/
def duplicateDistanceStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (d : ℕ) (_hd : 0 < d) (u v : ι → ℝ),
    Real.sqrt (∑ ia : ι × Fin d,
        (duplicateCoordinates d u ia - duplicateCoordinates d v ia) ^ 2) =
      Real.sqrt (∑ i : ι, (u i - v i) ^ 2)

/-- The signed multiplication step commutes with duplication. -/
def duplicateIntertwiningStatement : Prop :=
  ∀ {ι : Type*} (d : ℕ) (p φ : ℝ[X])
    (nodes : ι → ℝ) (x : ι → Fin d → ℝ) (_hfibre : ∀ i a, φ.eval (x i a) = nodes i)
    (v : ι → ℝ) (c : ℝ),
    (fun ia : ι × Fin d ↦ (p.comp φ).eval (x ia.1 ia.2) *
      duplicateCoordinates d v ia / c) =
    duplicateCoordinates d (fun i ↦ p.eval (nodes i) * v i / c)

/-- The Chebyshev map sends zero to zero. -/
def chebyshevZeroStatement : Prop :=
  ∀ (d : ℕ),
    (chebyshevMap d).eval 0 = 0

/-- For positive d the Chebyshev map has degree d. -/
def chebyshevDegreeStatement : Prop :=
  ∀ (d : ℕ) (_hd : 0 < d),
    (chebyshevMap d).natDegree = d

/-- Each spectral value strictly between one and ten has d distinct preimages in (0,2). -/
def chebyshevFibreStatement : Prop :=
  ∀ (d : ℕ) (_hd : 0 < d) (y : ℝ)
    (_hy : y ∈ Ioo (1 : ℝ) 10),
    ∃ x : Fin d → ℝ, Function.Injective x ∧
      (∀ a, x a ∈ Ioo (0 : ℝ) 2) ∧ (∀ a, (chebyshevMap d).eval (x a) = y)

/-- The Newton sums for an affine constant term have the stated degree bound. -/
def affineFibreMomentsStatement : Prop :=
  ∀ {ι : Type*} (d : ℕ) (_hd : 0 < d)
    (y : ι → ℝ) (x : ι → Fin d → ℝ) (f : ℝ[X]) (c : ℝ)
    (_hfactor : ∀ i, ∏ a : Fin d, (X - C (x i a)) = f - C (c * y i)),
    ∀ j, ∃ moment : ℝ[X], moment.natDegree ≤ j / d ∧
      ∀ i, moment.eval (y i) = (∑ a : Fin d, x i a ^ j) / d

/-- The Chebyshev lift has distinct positive nodes and the full lifted orthogonality relation. -/
def chebyshevLiftMomentsStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (m d : ℕ) (_hd : 0 < d)
    (p : ℝ[X]) (nodes w : ι → ℝ) (_hnodes : Function.Injective nodes)
    (_hinterval : ∀ i, nodes i ∈ Set.Ioo (1 : ℝ) 10)
    (_hp : p.natDegree = m) (_hp0 : p.eval 0 = 1)
    (_horth : ∀ q : ℝ[X], q.natDegree < m →
      ∑ i, w i * p.eval (nodes i) * q.eval (nodes i) = 0),
    ∃ x : ι → Fin d → ℝ,
      Function.Injective (fun ia : ι × Fin d ↦ x ia.1 ia.2) ∧
      (∀ i a, x i a ∈ Set.Ioo (0 : ℝ) 2) ∧
      (∀ i a, (chebyshevMap d).eval (x i a) = nodes i) ∧
      (p.comp (chebyshevMap d)).natDegree = m * d ∧
      (p.comp (chebyshevMap d)).eval 0 = 1 ∧
      (∀ j < m * d, ∑ ia : ι × Fin d,
        (w ia.1 / d) * (p.comp (chebyshevMap d)).eval (x ia.1 ia.2) * x ia.1 ia.2 ^ j = 0)

end RestartedCG
