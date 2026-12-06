module

public import ProofProject.ThreeStepSpectralCompression
public import Mathlib.Data.Finset.Sort

@[expose] public section


/-!
# Increasing reindexing of a finite injective spectrum

The local root geometry is stated for `Fin n` nodes in increasing order,
whereas the global spectral reductions retain an arbitrary finite index
type.  This file supplies the canonical order-preserving bridge through the
image finset of spectral values.
-/

namespace ProofProject

noncomputable section

/-- An injective function identifies a finset of indices with its image
finset. -/
noncomputable def finsetImageEquivOfInjective
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : Function.Injective lam) (S : Finset ι) :
    {i // i ∈ S} ≃ {t // t ∈ S.image lam} :=
  Equiv.ofBijective
    (fun i ↦ ⟨lam i, Finset.mem_image.mpr ⟨i, i.property, rfl⟩⟩)
    ⟨by
      intro i j hij
      apply Subtype.ext
      exact hlam (congrArg Subtype.val hij), by
      intro t
      obtain ⟨i, hiS, hit⟩ := Finset.mem_image.mp t.property
      refine ⟨⟨i, hiS⟩, ?_⟩
      exact Subtype.ext hit⟩

@[simp]
theorem finsetImageEquivOfInjective_apply_val
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : Function.Injective lam) (S : Finset ι)
    (i : {i // i ∈ S}) :
    (finsetImageEquivOfInjective lam hlam S i : ℝ) = lam i := rfl

theorem finsetImageEquivOfInjective_symm_value
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : Function.Injective lam) (S : Finset ι)
    (t : {t // t ∈ S.image lam}) :
    lam ((finsetImageEquivOfInjective lam hlam S).symm t) = t := by
  have h := (finsetImageEquivOfInjective lam hlam S).apply_symm_apply t
  exact congrArg Subtype.val h

/-- The increasing equivalence from `Fin n` to a finite set of injectively
labelled spectral indices. -/
noncomputable def orderedSpectralIndexEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : Function.Injective lam)
    (S : Finset ι) {n : ℕ} (hcard : S.card = n) :
    Fin n ≃ {i // i ∈ S} := by
  let T := S.image lam
  have hTcard : T.card = n := by
    simpa [T, Finset.card_image_of_injective S hlam] using hcard
  exact (T.orderIsoOfFin hTcard).toEquiv.trans
    (finsetImageEquivOfInjective lam hlam S).symm

/-- Under `orderedSpectralIndexEquiv`, applying `lam` is exactly the sorted
order embedding of the image finset. -/
theorem orderedSpectralIndexEquiv_value
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : Function.Injective lam)
    (S : Finset ι) {n : ℕ} (hcard : S.card = n) (j : Fin n) :
    lam (orderedSpectralIndexEquiv lam hlam S hcard j) =
      (S.image lam).orderEmbOfFin
        (by simpa [Finset.card_image_of_injective S hlam] using hcard) j := by
  let T := S.image lam
  have hTcard : T.card = n := by
    simpa [T, Finset.card_image_of_injective S hlam] using hcard
  change lam
      ((finsetImageEquivOfInjective lam hlam S).symm
        (T.orderIsoOfFin hTcard j)) =
    T.orderEmbOfFin hTcard j
  rw [finsetImageEquivOfInjective_symm_value lam hlam S]
  exact Finset.coe_orderIsoOfFin_apply T hTcard j

/-- In particular the reindexed spectral values are strictly increasing. -/
theorem orderedSpectralIndexEquiv_strictMono
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : Function.Injective lam)
    (S : Finset ι) {n : ℕ} (hcard : S.card = n) :
    StrictMono (fun j : Fin n ↦
      lam (orderedSpectralIndexEquiv lam hlam S hcard j)) := by
  intro i j hij
  change lam (orderedSpectralIndexEquiv lam hlam S hcard i) <
    lam (orderedSpectralIndexEquiv lam hlam S hcard j)
  rw [orderedSpectralIndexEquiv_value lam hlam S hcard i,
    orderedSpectralIndexEquiv_value lam hlam S hcard j]
  exact ((S.image lam).orderEmbOfFin
    (by simpa [Finset.card_image_of_injective S hlam] using hcard)).strictMono hij

end

end ProofProject
