module

public import RestartedCG.FiniteOrthogonalSimpleRealRootsStatement
public import RestartedCG.DualRootIsolation

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

set_option maxHeartbeats 3000000 in
theorem finiteOrthogonalSimpleRealRoots : FiniteOrthogonalSimpleRealRoots := by
  classical
  intro S w K d hK hSm hw hOrth
  let T := S.filter (fun x ↦ K.eval x ≠ 0)
  have hT : T.Nonempty := by
    by_contra h
    have hz (x : ℝ) (hx : x ∈ S) : K.eval x = 0 := by
      by_contra hn
      exact h ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩⟩
    have hd : K.degree < (S.card : WithBot ℕ) := degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (by rwa [hK.natDegree_eq]))
    have he : K = Lagrange.interpolate S id 0 :=
      Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ h ↦ h) hd hz
    rw [map_zero] at he
    exact hK.monic.ne_zero he
  let m := T.card - 1
  have hm : T.card = m + 1 := by
    have h := hT.card_pos
    dsimp only [m]
    omega
  let x (i : Fin (m + 1)) : ℝ := (T.orderIsoOfFin hm i).val
  have hx : StrictMono x := fun _ _ hij ↦ (T.orderIsoOfFin hm).strictMono hij
  have hxT (i : Fin (m + 1)) : x i ∈ T := (T.orderIsoOfFin hm i).property
  have hxS (i : Fin (m + 1)) : x i ∈ S := (Finset.mem_filter.mp (hxT i)).1
  have hKne (i : Fin (m + 1)) : K.eval (x i) ≠ 0 := (Finset.mem_filter.mp (hxT i)).2
  have hGap (i : Fin m) : x i.castSucc < x i.succ := by
    apply hx
    change i.val < i.val + 1
    omega
  let M (i : Fin m) := (x i.castSucc + x i.succ) / 2
  have hmL (i : Fin m) : x i.castSucc < M i := by dsimp only [M]; linarith [hGap i]
  have hmR (i : Fin m) : M i < x i.succ := by dsimp only [M]; linarith [hGap i]
  let G := Finset.univ.filter (fun i : Fin m ↦ K.eval (x i.castSucc) * K.eval (x i.succ) < 0)
  let Q := ∏ i ∈ G, (X - C (M i))
  have hQeval (u : ℝ) : Q.eval u = ∏ j ∈ G, (u - M j) := by
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
  have hQne (i : Fin (m + 1)) : Q.eval (x i) ≠ 0 := by
    rw [hQeval]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply sub_ne_zero.mpr
    by_cases h : i.val ≤ j.val
    · exact ((hx.monotone h).trans_lt (hmL j)).ne
    · exact ((hmR j).trans_le (hx.monotone (show j.val + 1 ≤ i.val from by omega))).ne'
  have hQprod (i : Fin m) :
      Q.eval (x i.castSucc) * Q.eval (x i.succ) =
        ∏ j ∈ G, ((x i.castSucc - M j) * (x i.succ - M j)) := by
    rw [hQeval, hQeval, Finset.prod_mul_distrib]
  have hOther (i j : Fin m) (h : j ≠ i) :
      0 < (x i.castSucc - M j) * (x i.succ - M j) := by
    rcases lt_or_gt_of_ne h with hij | hji
    · have hLeft : M j < x i.castSucc :=
        (hmR j).trans_le (hx.monotone (show j.val + 1 ≤ i.val from by omega))
      exact mul_pos (sub_pos.mpr hLeft) (sub_pos.mpr (hLeft.trans (hGap i)))
    · have hRight : x i.succ < M j :=
        (hx.monotone (show i.val + 1 ≤ j.val from by omega)).trans_lt (hmL j)
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hGap i).trans hRight)) (sub_neg.mpr hRight)
  let f (u : ℝ) := K.eval u * Q.eval u
  have hStep (i : Fin m) : 0 < f (x i.castSucc) * f (x i.succ) := by
    have e : f (x i.castSucc) * f (x i.succ) =
        (K.eval (x i.castSucc) * K.eval (x i.succ)) *
          (Q.eval (x i.castSucc) * Q.eval (x i.succ)) := by dsimp only [f]; ring
    rw [e, hQprod]
    by_cases hi : i ∈ G
    · have hki := (Finset.mem_filter.mp hi).2
      apply mul_pos_of_neg_of_neg hki
      rw [← Finset.mul_prod_erase G _ hi]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr (hmL i)) (sub_pos.mpr (hmR i)))
        (Finset.prod_pos fun j hj ↦ hOther i j (Finset.mem_erase.mp hj).1)
    · have hki : 0 < K.eval (x i.castSucc) * K.eval (x i.succ) :=
        lt_of_le_of_ne (not_lt.mp (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
          (mul_ne_zero (hKne _) (hKne _)).symm
      exact mul_pos hki (Finset.prod_pos fun j hj ↦ hOther i j (fun he ↦ hi (he ▸ hj)))
  have hAnchor (j : ℕ) (hj : j < m + 1) : 0 < f (x ⟨j, hj⟩) * f (x 0) := by
    induction j with
    | zero =>
        change 0 < f (x 0) * f (x 0)
        simpa only [pow_two] using sq_pos_of_ne_zero (mul_ne_zero (hKne 0) (hQne 0))
    | succ j ih =>
        let i : Fin m := ⟨j, by omega⟩
        have hNext := hStep i
        have hPrev : 0 < f (x i.castSucc) * f (x 0) := ih (by omega)
        have hBoth := mul_pos hNext hPrev
        have he : (f (x i.castSucc) * f (x i.succ)) * (f (x i.castSucc) * f (x 0)) =
            (f (x i.succ) * f (x 0)) * (f (x i.castSucc)) ^ 2 := by ring
        rw [he] at hBoth
        change 0 < f (x i.succ) * f (x 0)
        by_contra! h
        exact hBoth.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  have hAnchorS (u : ℝ) (hu : u ∈ S) : 0 ≤ f u * f (x 0) := by
    by_cases huT : u ∈ T
    · obtain ⟨j, h⟩ := (T.orderIsoOfFin hm).surjective ⟨u, huT⟩
      have hj : x j = u := congrArg Subtype.val h
      rw [← hj]
      exact (hAnchor j.val j.isLt).le
    · have hz : K.eval u = 0 := by
        by_contra hn
        exact huT (Finset.mem_filter.mpr ⟨hu, hn⟩)
      simp only [f, hz, zero_mul, le_refl]
  have hdG : d ≤ G.card := by
    by_contra! h
    have hQdeg : Q.natDegree = G.card := by
      rw [show Q = Lagrange.nodal G M from rfl, Lagrange.natDegree_nodal]
    have hzero : (∑ u ∈ S, w u * f u) = 0 :=
      by simpa only [f, eval_mul] using hOrth Q (by rwa [hQdeg])
    have hSumPos : 0 < ∑ u ∈ S, w u * (f u * f (x 0)) := by
      have hStart : 0 < w (x 0) * (f (x 0) * f (x 0)) :=
        mul_pos (hw _ (hxS _)) (hAnchor 0 (by omega))
      exact hStart.trans_le (Finset.single_le_sum
        (fun u hu ↦ mul_nonneg (hw u hu).le (hAnchorS u hu)) (hxS 0))
    simp only [← mul_assoc, ← Finset.sum_mul, hzero, zero_mul, lt_self_iff_false] at hSumPos
  obtain ⟨I, hIG, hCard⟩ := Finset.exists_subset_card_eq hdG
  have hSep (i j : Fin m) (hij : i ≠ j) :
      Disjoint (Set.Ioo (x i.castSucc) (x i.succ)) (Set.Ioo (x j.castSucc) (x j.succ)) := by
    rw [Set.disjoint_left]
    intro u hu hv
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hu.2.trans_le (hx.monotone (show i.val + 1 ≤ j.val from by omega))).not_ge hv.1.le
    · exact (hv.2.trans_le (hx.monotone (show j.val + 1 ≤ i.val from by omega))).not_ge hu.1.le
  obtain ⟨a, ha, hFact, _⟩ := polynomialSignWindowIsolation I
    (fun i ↦ x i.castSucc) (fun i ↦ x i.succ) K
    (fun i _ ↦ hGap i) (fun i _ j _ hij ↦ hSep i j hij) (hCard.symm ▸ hK)
    (fun i hi ↦ (Finset.mem_filter.mp (hIG hi)).2)
  have hinj : Set.InjOn a (I : Set (Fin m)) := by
    intro i hi j hj h
    by_contra hij
    have h' := (ha j hj).1
    rw [← h] at h'
    exact Set.disjoint_left.mp (hSep i j hij) (ha i hi).1 h'
  let R := I.image a
  have hR : R.card = d := (Finset.card_image_of_injOn hinj).trans hCard
  have hRF : K = ∏ z ∈ R, (X - C z) := by
    rw [hFact]
    symm
    change (∏ z ∈ I.image a, (X - C z)) = _
    exact Finset.prod_image (fun _ hi _ hj h ↦ hinj hi hj h)
  refine ⟨R, hR, hRF, ?_, ?_, ?_⟩
  · intro z
    change K.eval z = 0 ↔ _
    simp only [hRF, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · exact fun hz ↦ ⟨z, hz, rfl⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨_, hxS i.castSucc, _, hxS i.succ, (ha i hi).1.1, (ha i hi).1.2⟩

  · intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hij : i < j := by
      by_contra! h
      rcases lt_or_eq_of_le h with hn | rfl
      · have hOrder : x j.succ ≤ x i.castSucc := hx.monotone (by
          change j.val + 1 ≤ i.val
          omega)
        exact ((ha j hj).1.2.trans_le hOrder |>.trans (ha i hi).1.1).not_gt huv
      · exact (lt_irrefl _ huv)
    have hOrder : x i.succ ≤ x j.castSucc := hx.monotone (by
      change i.val + 1 ≤ j.val
      omega)
    exact ⟨x i.succ, hxS _, (ha i hi).1.2, hOrder.trans_lt (ha j hj).1.1⟩

end RestartedCG
