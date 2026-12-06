module

public import ProofProject.ThreeStepCompletionReindex

@[expose] public section


/-!
# Strict positivity of ordered completion retractions

At finite time every spectral weight on the completion face is positive when
the original orbit has no zero coordinate.  Normalizing by the face mass
therefore leaves every ordered completion coordinate strictly positive.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every coordinate of an ordered completion retraction is strictly
positive when the underlying spectral weights never vanish.  The result is
stated for an arbitrary ordered completion cardinality; in particular it
applies directly when the completion has cardinality six. -/
theorem ThreeStepCompletionData.ordered_retraction_pos_of_spectralWeight_ne_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {u : ℕ → ι → ℝ}
    (hnonzero : ∀ n i, spectralWeight (u n) i ≠ 0)
    (data : ThreeStepCompletionData lam u)
    {m : ℕ} (hcard : data.completion.card = m)
    (n : ℕ) (j : Fin m) :
    0 < orderedCompletionRetraction hlam data hcard n j := by
  let e : Fin m ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let w : ι → ℝ := spectralWeight (u (2 * n))
  have hj : (e j : ι) ∈ data.completion := (e j).property
  have hwNonneg : ∀ i, 0 ≤ w i := fun i ↦ by
    simp only [w, spectralWeight]
    exact sq_nonneg _
  have hwPos : 0 < w (e j) := by
    apply lt_of_le_of_ne (hwNonneg (e j))
    exact (hnonzero (2 * n) (e j)).symm
  have hmassPos : 0 < faceMass data.completion w := by
    have hle : w (e j) ≤ ∑ i ∈ data.completion, w i :=
      Finset.single_le_sum (fun i _ ↦ hwNonneg i) hj
    exact hwPos.trans_le hle
  change 0 < faceRetraction data.completion w (e j)
  rw [faceRetraction, if_pos hj]
  exact div_pos hwPos hmassPos

end

end ProofProject
