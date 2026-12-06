module

public import ProofProject.FiveNodeNormalReturnVariableBound
public import ProofProject.Perturbation

@[expose] public section


/-!
# Five-node pivot convergence under geometric return errors

This is the five-node analogue of the simplified four-node perturbed
orientation argument.  The exact return supplies a scalar normal multiplier
tending to one and a pivot drift with fixed sign.  Geometric errors in those
two scalar coordinates are then handled by the common perturbation theorem.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

/-- Exact pivot drift divided by the incoming reciprocal normal, extended by
zero on the fixed sheet. -/
def fiveNodeReturnPivotDriftCoefficient
    (lam w wplus : Fin 5 → ℝ) : ℝ :=
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  if A = 0 then 0 else
    (fiveNodePivot lam wplus - fiveNodePivot lam w) / A

theorem fiveNodeReturnPivotDriftCoefficient_mul_normal
    (lam w wplus : Fin 5 → ℝ)
    (hzero : fiveNodeMomentNormal lam w (fiveNodePivot lam w) = 0 →
      fiveNodePivot lam wplus = fiveNodePivot lam w) :
    fiveNodeReturnPivotDriftCoefficient lam w wplus *
        fiveNodeMomentNormal lam w (fiveNodePivot lam w) =
      fiveNodePivot lam wplus - fiveNodePivot lam w := by
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  by_cases hA : A = 0
  · simp [fiveNodeReturnPivotDriftCoefficient, A, hA, hzero hA]
  · simp [fiveNodeReturnPivotDriftCoefficient, A, hA]

/-- A geometrically perturbed positive five-node return has a convergent
reciprocal recovery pivot.  All local work is reduced to the two
coordinate-error bounds and the bounded signed exact drift coefficient. -/
theorem fiveNode_geometricPseudoOrbit_pivot_tendsto
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {w wplus : ℕ → Fin 5 → ℝ}
    {C theta : ℝ}
    (hC : 0 < C) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hw : ∀ n i, 0 < w n i) (hwplus : ∀ n i, 0 < wplus n i)
    (hsum : ∀ n, ∑ i : Fin 5, w n i = 1)
    (hgap : ∀ n i, lam i - fiveNodePivot lam (w n) ≠ 0)
    (hgapPlus : ∀ n i, lam i - fiveNodePivot lam (wplus n) ≠ 0)
    (hreturn : ∀ n i, wplus n i = w n i *
      (1 - fiveNodePivotDisplacement lam (w n) /
        (lam i - fiveNodePivot lam (w n))) ^ 2 /
      fiveNodeReturnNormalization lam (w n))
    (hsmall : ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop,
      ∀ i,
        |fiveNodePivotDisplacement lam (w n) /
          (lam i - fiveNodePivot lam (w n))| ≤ eps)
    (hnormalization : Tendsto
      (fun n ↦ fiveNodeReturnNormalization lam (w n))
      atTop (nhds 1))
    (hnormalZero : ∀ n,
      fiveNodeMomentNormal lam (w n) (fiveNodePivot lam (w n)) = 0 →
        fiveNodeMomentNormal lam (wplus n)
          (fiveNodePivot lam (wplus n)) = 0)
    (hpivotZero : ∀ n,
      fiveNodeMomentNormal lam (w n) (fiveNodePivot lam (w n)) = 0 →
        fiveNodePivot lam (wplus n) = fiveNodePivot lam (w n))
    (hcoeffBound : ∀ n,
      |fiveNodeReturnPivotDriftCoefficient lam (w n) (wplus n)| ≤ C)
    (hcoeffSign : ∀ n,
      0 ≤ fiveNodeReturnPivotDriftCoefficient lam (w n) (wplus n))
    (hcoordinateError : ∀ n,
      |fiveNodeMomentNormal lam (w (n + 1))
            (fiveNodePivot lam (w (n + 1))) -
          fiveNodeMomentNormal lam (wplus n)
            (fiveNodePivot lam (wplus n))| +
        |fiveNodePivot lam (w (n + 1)) -
          fiveNodePivot lam (wplus n)| ≤ C * theta ^ n) :
    ∃ pivotStar : ℝ,
      Tendsto (fun n ↦ fiveNodePivot lam (w n))
        atTop (nhds pivotStar) := by
  let alpha : ℕ → ℝ := fun n ↦ fiveNodePivot lam (w n)
  let c : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal lam (w n) (fiveNodePivot lam (w n))
  let M : ℕ → ℝ := fun n ↦
    fiveNodeNormalReturnMultiplier lam (w n) (wplus n)
  let A : ℕ → ℝ := fun n ↦
    fiveNodeReturnPivotDriftCoefficient lam (w n) (wplus n)
  let xi : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal lam (w (n + 1))
        (fiveNodePivot lam (w (n + 1))) -
      fiveNodeMomentNormal lam (wplus n) (fiveNodePivot lam (wplus n))
  let eta : ℕ → ℝ := fun n ↦
    fiveNodePivot lam (w (n + 1)) - fiveNodePivot lam (wplus n)
  have hc (n : ℕ) : c (n + 1) = M n * c n + xi n := by
    dsimp [c, M, xi]
    rw [fiveNodeNormalReturnMultiplier_mul_normal
      lam (w n) (wplus n) (hnormalZero n)]
    ring
  have hMlim : Tendsto M atTop (nhds 1) := by
    simpa [M] using tendsto_fiveNodeNormalReturnMultiplier_one
      hlam hw hwplus hgap hgapPlus hreturn hsmall hnormalization
  have halpha (n : ℕ) :
      alpha (n + 1) - alpha n = A n * c n + eta n := by
    dsimp [alpha, A, c, eta]
    rw [fiveNodeReturnPivotDriftCoefficient_mul_normal
      lam (w n) (wplus n) (hpivotZero n)]
    ring
  have herr (n : ℕ) : |xi n| + |eta n| ≤ C * theta ^ n := by
    simpa [xi, eta] using hcoordinateError n
  let nodeBound : ℝ := ∑ i : Fin 5, |lam i|
  have hnodeAbs (i : Fin 5) : |lam i| ≤ nodeBound := by
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j))
      (Finset.mem_univ i)
  have halphaBounds (n : ℕ) : alpha n ∈ Icc (-nodeBound) nodeBound := by
    dsimp [alpha]
    apply fiveNodePivot_mem_Icc hlam (hw n)
    · intro i
      exact (abs_le.mp (hnodeAbs i)).1
    · intro i
      exact (abs_le.mp (hnodeAbs i)).2
  have hbelow : BddBelow (Set.range alpha) := by
    refine ⟨-nodeBound, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (halphaBounds n).1
  have habove : BddAbove (Set.range alpha) := by
    refine ⟨nodeBound, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (halphaBounds n).2
  apply orientation_under_geometric_perturbations
    hC htheta0 htheta1 hbelow habove hc hMlim halpha herr
  · simpa [A] using hcoeffBound
  · exact Or.inl (by simpa [A] using hcoeffSign)

end

end ProofProject
