module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


/-!
# Monotonicity along finitely many nonnegative coordinates

The external-mode arguments compare a zero external-mass vector with a
nonnegative finite vector.  It is enough to turn on the coordinates one at a
time: if every one-dimensional slice has the required derivative sign on the
coordinate box, no multivariable Taylor expansion is needed.
-/

namespace ProofProject

noncomputable section

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replace the coordinates in `S` by their target values. -/
def finiteCoordinatePath (x y : ι → ℝ) (S : Finset ι) : ι → ℝ :=
  fun i ↦ if i ∈ S then y i else x i

@[simp]
theorem finiteCoordinatePath_empty (x y : ι → ℝ) :
    finiteCoordinatePath x y ∅ = x := by
  funext i
  simp [finiteCoordinatePath]

@[simp]
theorem finiteCoordinatePath_univ (x y : ι → ℝ) :
    finiteCoordinatePath x y Finset.univ = y := by
  funext i
  simp [finiteCoordinatePath]

theorem finiteCoordinatePath_insert
    (x y : ι → ℝ) (S : Finset ι) {i : ι} (hi : i ∉ S) :
    finiteCoordinatePath x y (insert i S) =
      Function.update (finiteCoordinatePath x y S) i (y i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [finiteCoordinatePath, hi]
  · simp [finiteCoordinatePath, hji]

theorem finiteCoordinatePath_mem_box
    {x y : ι → ℝ} (hxy : ∀ i, x i ≤ y i) (S : Finset ι) :
    ∀ i, finiteCoordinatePath x y S i ∈ Icc (x i) (y i) := by
  intro i
  by_cases hi : i ∈ S
  · simp [finiteCoordinatePath, hi, hxy i]
  · simp [finiteCoordinatePath, hi, hxy i]

/-- Turning on finitely many coordinates one at a time compares the two
endpoints.  The hypothesis is stated only on the finitely many slices that
the proof actually uses. -/
theorem finiteCoordinate_le_of_path_monotoneOn
    {f : (ι → ℝ) → ℝ} {x y : ι → ℝ}
    (hxy : ∀ i, x i ≤ y i)
    (hmono : ∀ (S : Finset ι) (i : ι), i ∉ S →
      MonotoneOn
        (fun t ↦ f (Function.update (finiteCoordinatePath x y S) i t))
        (Icc (x i) (y i))) :
    f x ≤ f y := by
  have hpath : ∀ S : Finset ι, f x ≤ f (finiteCoordinatePath x y S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
        apply ih.trans
        have hstep := hmono S i hi
          (left_mem_Icc.mpr (hxy i))
          (right_mem_Icc.mpr (hxy i)) (hxy i)
        have hleft :
            Function.update (finiteCoordinatePath x y S) i (x i) =
              finiteCoordinatePath x y S := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [finiteCoordinatePath, hi]
          · simp [hji]
        change f (Function.update (finiteCoordinatePath x y S) i (x i)) ≤
          f (Function.update (finiteCoordinatePath x y S) i (y i)) at hstep
        rw [hleft, ← finiteCoordinatePath_insert x y S hi] at hstep
        exact hstep
  simpa using hpath Finset.univ

/-- Box-level form of `finiteCoordinate_le_of_path_monotoneOn`. -/
theorem finiteCoordinate_le_of_coordinatewise_monotoneOn
    {f : (ι → ℝ) → ℝ} {x y : ι → ℝ}
    (hxy : ∀ i, x i ≤ y i)
    (hmono : ∀ z : ι → ℝ,
      (∀ i, z i ∈ Icc (x i) (y i)) →
      ∀ i,
        MonotoneOn (fun t ↦ f (Function.update z i t))
          (Icc (x i) (y i))) :
    f x ≤ f y := by
  apply finiteCoordinate_le_of_path_monotoneOn hxy
  intro S i _hi
  exact hmono (finiteCoordinatePath x y S)
    (finiteCoordinatePath_mem_box hxy S) i

/-- Derivative-sign form.  Continuity is requested on the closed slice and
differentiability only on its interior, exactly as in the one-variable mean
value theorem. -/
theorem finiteCoordinate_le_of_coordinatewise_deriv_nonneg
    {f : (ι → ℝ) → ℝ} {x y : ι → ℝ}
    (hxy : ∀ i, x i ≤ y i)
    (hcontinuous : ∀ z : ι → ℝ,
      (∀ i, z i ∈ Icc (x i) (y i)) →
      ∀ i, ContinuousOn (fun t ↦ f (Function.update z i t))
        (Icc (x i) (y i)))
    (hdifferentiable : ∀ z : ι → ℝ,
      (∀ i, z i ∈ Icc (x i) (y i)) →
      ∀ i, DifferentiableOn ℝ (fun t ↦ f (Function.update z i t))
        (interior (Icc (x i) (y i))))
    (hderiv : ∀ z : ι → ℝ,
      (∀ i, z i ∈ Icc (x i) (y i)) →
      ∀ i t, t ∈ interior (Icc (x i) (y i)) →
        0 ≤ deriv (fun s ↦ f (Function.update z i s)) t) :
    f x ≤ f y := by
  apply finiteCoordinate_le_of_coordinatewise_monotoneOn hxy
  intro z hz i
  exact monotoneOn_of_deriv_nonneg (convex_Icc (x i) (y i))
    (hcontinuous z hz i) (hdifferentiable z hz i) (hderiv z hz i)

/-- A finite family of continuous functions that is strictly positive on a
compact set stays positive on one common metric tube around that set. -/
theorem IsCompact.exists_thickening_forall_pos
    {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsCompact K) {g : ι → E → ℝ}
    (hg : ∀ i, Continuous (g i))
    (hpos : ∀ x ∈ K, ∀ i, 0 < g i x) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ x ∈ Metric.thickening delta K, ∀ i, 0 < g i x := by
  let U : Set E := {x | ∀ i, 0 < g i x}
  have hUopen : IsOpen U := by
    rw [show U = ⋂ i, (g i) ⁻¹' Ioi 0 by
      ext x
      simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage (hg i)
  have hKU : K ⊆ U := by
    intro x hx
    exact hpos x hx
  obtain ⟨delta, hdelta, htube⟩ :=
    hK.exists_thickening_subset_open hUopen hKU
  exact ⟨delta, hdelta, fun x hx ↦ htube hx⟩

end

end ProofProject
