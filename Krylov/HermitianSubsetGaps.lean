module
public import RestartedCG.FiniteOrthogonalGapRoots

/-! This is the authors' ordered-gap argument from
`RestartedCG.FiniteOrthogonalGapRoots` applied to a larger list of
nonzero evaluation nodes containing the positive supporting measure. -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian

theorem subset_gap_roots (m d : ℕ) (e : Fin (m+1) → ℝ) (U : Finset ℝ)
    (w : ℝ → ℝ) (P : ℝ[X]) (he : StrictMono e) (hP : P.IsMonicOfDegree d)
    (hd : d<U.card) (hw : ∀ t∈U,0<w t)
    (hOrth : ∀ q : ℝ[X], q.natDegree<d → (∑ t∈U, w t*(P*q).eval t)=0) :
    let S := Finset.univ.image e
    U⊆S → (∀ t∈S, P.eval t≠0) →
    ∃ (r : Fin d → ℝ) (j : Fin d → Fin m), StrictMono r ∧ StrictMono j ∧
      (∀ i, P.IsRoot (r i)) ∧ (∀ i, r i ∈ Ioo (e (j i).castSucc) (e (j i).succ)) ∧
      P=∏ i, (X-C (r i)) := by
  classical
  intro S hUS hn
  obtain ⟨T,hCT,hF,hR,hHull,hSeparate⟩ := finiteOrthogonalSimpleRealRoots U w P d hP hd hw hOrth
  let r (i : Fin d) : ℝ := (T.orderIsoOfFin hCT i).val
  have hr (i : Fin d) : r i ∈ T := (T.orderIsoOfFin hCT i).property
  have hrm : StrictMono r := fun _ _ h ↦ (T.orderIsoOfFin hCT).strictMono h
  have hIsRoot (i : Fin d) : P.IsRoot (r i) := (hR _).mpr (hr i)
  have hNodeBetween (i : Fin d) : ∃ k : Fin m, r i ∈ Set.Ioo (e k.castSucc) (e k.succ) := by
    let B := Finset.univ.filter (fun k : Fin (m + 1) ↦ e k < r i)
    obtain ⟨a, ha, b, hb, hla, hrb⟩ := hHull _ (hr i)
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hUS ha)
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (hUS hb)
    have hB : B.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hla⟩⟩
    let k := B.max' hB
    have hk : k ∈ B := Finset.max'_mem B hB
    have hkLeft := (Finset.mem_filter.mp hk).2
    have hkq : k < q := he.lt_iff_lt.mp (hkLeft.trans hrb)
    let k' : Fin m := ⟨k.val, by have hq := q.isLt; change k.val < q.val at hkq; omega⟩
    have hleft : e k'.castSucc < r i := hkLeft
    have hright : r i < e k'.succ := by
      apply lt_of_le_of_ne
      · by_contra h
        have hB' : k'.succ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩
        have hle := (Finset.le_max' B k'.succ hB')
        change k.val + 1 ≤ k.val at hle
        omega
      · intro heq
        have hx : e k'.succ ∈ S := Finset.mem_image.mpr ⟨k'.succ, Finset.mem_univ _, rfl⟩
        exact hn _ hx (heq ▸ hIsRoot i)
    exact ⟨k', hleft, hright⟩
  choose j hj using hNodeBetween
  have hjm : StrictMono j := by
    intro a b hab
    have hRab := hrm hab
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have hOrder : e (j b).succ ≤ e (j a).castSucc := he.monotone (by
        change (j b).val + 1 ≤ (j a).val
        omega)
      exact (((hj b).2.trans_le hOrder).trans (hj a).1).not_gt hRab
    · obtain ⟨z, hz, hza, hzb⟩ := hSeparate _ (hr a) _ (hr b) hRab
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hUS hz)
      have hl : (j a).castSucc < k := he.lt_iff_lt.mp ((hj a).1.trans hza)
      have hU : k < (j a).succ := he.lt_iff_lt.mp (hzb.trans (by simpa only [h] using (hj b).2))
      change (j a).val < k.val at hl
      change k.val < (j a).val + 1 at hU
      omega
  refine ⟨r, j, hrm, hjm, hIsRoot, hj, ?_⟩
  have hT : T = Finset.univ.image r := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (T.orderIsoOfFin hCT).surjective ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
    · rintro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hr i
  rw [hF, hT, Finset.prod_image (fun _ _ _ _ he ↦ hrm.injective he)]

end ForsytheKrylov.Hermitian
