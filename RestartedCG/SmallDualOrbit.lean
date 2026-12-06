module

public import RestartedCG.RayleighOrbit
public import RestartedCG.WeightRecovery
public import RestartedCG.SmallDualOrbitStatement

@[expose] public section


open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheCG

private theorem exists_root_between_of_mul_neg
    (p : ℝ[X]) (l r : ℝ) (hgap : l < r) (hprod : p.eval l * p.eval r < 0) :
    ∃ x, l < x ∧ x < r ∧ p.eval (x : ℝ) = 0 := by
  have hnonzeroL : p.eval l ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact (lt_irrefl 0) hprod
  have hnonzeroR : p.eval r ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    exact (lt_irrefl 0) hprod
  have hClosed : ∃ x ∈ Set.Icc l r, p.eval (x : ℝ) = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact (intermediate_value_Icc' hgap.le p.continuous.continuousOn)
        (show 0 ∈ Set.Icc (p.eval r) (p.eval l) from ⟨hr.le, hl.le⟩)
    · exact (intermediate_value_Icc hgap.le p.continuous.continuousOn)
        (show 0 ∈ Set.Icc (p.eval l) (p.eval r) from ⟨hl.le, hr.le⟩)
  obtain ⟨x, hx, hz⟩ := hClosed
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hz⟩
  · intro heq
    exact hnonzeroL (by rwa [heq])
  · intro heq
    exact hnonzeroR (by rwa [← heq])

/-- On an eventual tail with the d ordered, disjoint sign-changing gaps,
the d dual roots are pinned to fixed gaps. This argument includes d=0:
the chosen root set is empty and monicity forces Kₖ=1. -/
theorem factorInStableSignGaps (K : ℕ → ℝ[X]) (d : ℕ)
    (l r : Fin d → ℝ)
    (hlr : ∀ i, l i < r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = d)
    (hstart : ∀ i, (K 0).eval (l i) * (K 0).eval (r i) < 0)
    (hstable : ∀ n i,
      (0 < (K n).eval (l i) * (K 0).eval (l i)) ∧
      (0 < (K n).eval (r i) * (K 0).eval (r i))) :
    ∃ a : ℕ → Fin d → ℝ,
      (∀ n i, l i < a n i ∧ a n i < r i ∧ (K n).eval (a n i) = 0) ∧
      (∀ n, StrictMono (a n)) ∧
      (∀ n, K n = ∏ i : Fin d, (Polynomial.X - Polynomial.C (a n i))) := by
  classical
  have hsign (n : ℕ) (i : Fin d) : (K n).eval (l i) * (K n).eval (r i) < 0 := by
    have h := mul_pos (hstable n i).1 (hstable n i).2
    have hprod :
        ((K n).eval (l i) * (K 0).eval (l i)) *
          ((K n).eval (r i) * (K 0).eval (r i)) =
        ((K n).eval (l i) * (K n).eval (r i)) *
          ((K 0).eval (l i) * (K 0).eval (r i)) := by ring
    rw [hprod] at h
    by_contra! hnot
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos hnot (hstart i).le)
  choose a ha using fun n i ↦ exists_root_between_of_mul_neg (K n) (l i) (r i) (hlr i) (hsign n i)
  have hmono (n : ℕ) : StrictMono (a n) :=
    fun i j hij ↦ (ha n i).2.1.trans_le (hsep i j hij) |>.trans (ha n j).1
  refine ⟨a, ha, hmono, ?_⟩
  intro n
  let S := Finset.univ.image (a n)
  have hSCard : S.card = d := by
    simp only [S, Finset.card_image_of_injective _ (hmono n).injective, Finset.card_univ,
      Fintype.card_fin]
  have hSub : S.val ⊆ (K n).roots := by
    intro x hx
    change x ∈ S at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots (hmonic n).ne_zero).mpr (ha n i).2.2
  have hLe := Finset.val_le_iff_val_subset.mpr hSub
  have hEq : S.val = (K n).roots := by
    apply Multiset.eq_of_le_of_card_le hLe
    exact (Polynomial.card_roots' _).trans (by rw [hdeg n]; exact hSCard.symm.le)
  have hCard : (K n).roots.card = (K n).natDegree := by
    rw [← hEq, hdeg n]
    exact hSCard
  calc
    K n = ∏ x ∈ S, (Polynomial.X - Polynomial.C x) := by
      have hFact := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hmonic n) hCard
      rw [← hEq] at hFact
      exact hFact.symm
    _ = ∏ i : Fin d, (Polynomial.X - Polynomial.C (a n i)) := by
      exact Finset.prod_image (fun i _ j _ hij ↦ (hmono n).injective hij)

/-- For at most two fixed sign-changing gaps, every root is extreme.
The endpoint-ratio hypothesis is the E₊ property after dual transport. -/
theorem smallDualEvaluationLimits
    (X : Finset ℝ) (ν : ℕ → ℝ → ℝ) (K : ℕ → ℝ[X]) (C : ℕ → ℝ)
    (d : ℕ) (hd : d ≤ 2) (l r : Fin d → ℝ)
    (hlr : ∀ i, l i < r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (hgap : ∀ i, l i ∈ X ∧ r i ∈ X ∧ ∀ x ∈ X, x ≤ l i ∨ r i ≤ x)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = d)
    (hstart : ∀ i, (K 0).eval (l i) * (K 0).eval (r i) < 0)
    (hstable : ∀ n i,
      (0 < (K n).eval (l i) * (K 0).eval (l i)) ∧
      (0 < (K n).eval (r i) * (K 0).eval (r i)))
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval (x : ℝ) ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval (x : ℝ)) ^ 2 = C n * (ν n x * ((K n).eval (x : ℝ)) ^ 2))
    (hE : ∀ x ∈ X, Tendsto (fun n ↦ (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ)) atTop (𝓝 1)) :
    ∃ KLim : ℝ → ℝ, ∀ x, Tendsto (fun n ↦ (K n).eval (x : ℝ)) atTop (𝓝 (KLim x)) := by
  classical
  obtain ⟨a, ha, hmono, hfactor⟩ := factorInStableSignGaps K d l r hlr hsep hmonic hdeg hstart hstable
  let S : ℕ → Finset ℝ := fun n ↦ Finset.univ.image (a n)
  let R : ℝ := ∑ i : Fin d, (|l i| + |r i|)
  have hcard (n : ℕ) : (S n).card = d := by
    simp only [S, Finset.card_image_of_injective _ (hmono n).injective, Finset.card_univ,
      Fintype.card_fin]
  have hinS (n : ℕ) (i : Fin d) : a n i ∈ S n :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hroots (n : ℕ) (x : ℝ) (hx : x ∈ S n) : (K n).eval (x : ℝ) = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (ha n i).2.2
  have hFactor (n : ℕ) : K n = ∏ x ∈ S n, (Polynomial.X - Polynomial.C x) := by
    rw [hfactor n]
    symm
    exact Finset.prod_image (fun i _ j _ hij ↦ (hmono n).injective hij)
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ S n) : |x| ≤ R := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hR : |l i| + |r i| ≤ R :=
      Finset.single_le_sum (f := fun j : Fin d ↦ |l j| + |r j|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    apply abs_le.mpr
    exact ⟨by linarith [(ha n i).1, neg_abs_le (l i), abs_nonneg (r i)],
           by linarith [(ha n i).2.1, le_abs_self (r i), abs_nonneg (l i)]⟩
  have hsingle (i : Fin d) : ∃ t : ℝ, Tendsto (fun n ↦ a n i) atTop (𝓝 t) := by
    by_cases hfirst : i.val = 0
    · have hmin (n : ℕ) : a n i ∈ S n ∧ ∀ x ∈ S n, a n i ≤ x := by
        refine ⟨hinS n i, ?_⟩
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        apply (hmono n).monotone
        change i.val ≤ j.val
        omega
      obtain ⟨_, t, _, ht⟩ := leftExtremeRootLimitForDualOrbit X S K ν
        (fun n ↦ a n i) C d (l i) (r i) R (hgap i).2.2 (hgap i).1
        (fun n ↦ ⟨(ha n i).1, (ha n i).2.1⟩) hmin hroots hcard hFactor hbound
        hν hnonzero hortho hC htransport (hE _ (hgap i).1)
      exact ⟨t, ht⟩
    · have hmax (n : ℕ) : a n i ∈ S n ∧ ∀ x ∈ S n, x ≤ a n i := by
        refine ⟨hinS n i, ?_⟩
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        apply (hmono n).monotone
        change j.val ≤ i.val
        have hj := j.isLt
        omega
      obtain ⟨_, t, _, ht⟩ := rightExtremeRootLimitForDualOrbit X S K ν
        (fun n ↦ a n i) C d (l i) (r i) R (hgap i).2.2 (hgap i).2.1
        (fun n ↦ ⟨(ha n i).1, (ha n i).2.1⟩) hmax hroots hcard hmonic hdeg hFactor hbound
        hν hnonzero hortho hC htransport (hE _ (hgap i).2.1)
      exact ⟨t, ht⟩
  choose aLim haLim using hsingle
  refine ⟨fun x ↦ ∏ i : Fin d, (x - aLim i), ?_⟩
  intro x
  have hEval (n : ℕ) : (K n).eval (x : ℝ) = ∏ i : Fin d, (x - a n i) := by
    rw [hfactor n]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  simp_rw [hEval]
  apply tendsto_finsetProd
  intro i _
  exact (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))).sub (haLim i)


/-- Parity convergence for finite spectral weights and small dual degree. The tail starts at an
even restart, and the d sign-changing gaps are selected from the ordered support. -/
theorem smallDualSupportParityConvergence
    (X : Finset ℝ) (ν : ℕ → ℝ → ℝ) (K : ℕ → ℝ[X]) (C : ℕ → ℝ)
    (d : ℕ) (hd : d ≤ 2) (l r : Fin d → ℝ)
    (hlr : ∀ i, l i < r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (hgap : ∀ i, l i ∈ X ∧ r i ∈ X ∧ ∀ x ∈ X, x ≤ l i ∨ r i ≤ x)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = d)
    (hstart : ∀ i, (K 0).eval (l i) * (K 0).eval (r i) < 0)
    (hstable : ∀ n i,
      (0 < (K n).eval (l i) * (K 0).eval (l i)) ∧
      (0 < (K n).eval (r i) * (K 0).eval (r i)))
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval (x : ℝ) ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval (x : ℝ)) ^ 2 = C n * (ν n x * ((K n).eval (x : ℝ)) ^ 2))
    (hE : ∀ x ∈ X, Tendsto (fun n ↦ (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ)) atTop (𝓝 1))
    (w : ℕ → ↥X → ℝ) (P : ℕ → ℝ[X]) (H : ℕ → ℝ)
    (c pe po : ↥X → ℝ) (h : ℝ)
    (hh : 0 < h) (hc : ∀ x, c x ≠ 0) (hprod : ∀ x, pe x * po x = h)
    (hP : ∀ n (x : ↥X), (P n).eval (x : ℝ) ≠ 0)
    (hdual : ∀ n (x : ↥X), w n x * (P n).eval (x : ℝ) = H n * (c x * (K n).eval (x : ℝ)))
    (hH : Tendsto H atTop (𝓝 h))
    (hpe : ∀ x : ↥X, Tendsto (fun n ↦ (P (2*n)).eval (x : ℝ)) atTop (𝓝 (pe x)))
    (hpo : ∀ x : ↥X, Tendsto (fun n ↦ (P (2*n+1)).eval (x : ℝ)) atTop (𝓝 (po x))) :
    ∃ we wo : ↥X → ℝ,
      Tendsto (fun n ↦ w (2*n)) atTop (𝓝 we) ∧
      Tendsto (fun n ↦ w (2*n+1)) atTop (𝓝 wo) := by
  obtain ⟨KLim, hK⟩ := smallDualEvaluationLimits X ν K C d hd l r hlr hsep hgap
    hmonic hdeg hstart hstable hν hnonzero hortho hC htransport hE
  exact ⟨_, _, weightRecoveryFromDualLimits (↥X) w
    (fun n x ↦ (P n).eval (x : ℝ)) (fun n x ↦ (K n).eval (x : ℝ)) H c pe po
    (fun x ↦ KLim x) h hh hc hprod hP hdual hH hpe hpo (fun x ↦ hK x)⟩


/-- The endpoint ratio tending to one on a fixed finite support makes all
dual signs stable after a common even restart. -/
theorem eventuallyStableDualSigns
    (X : Finset ℝ) (K : ℕ → ℝ[X])
    (hnonzero : ∀ n x, x ∈ X → (K n).eval (x : ℝ) ≠ 0)
    (hE : ∀ x ∈ X, Tendsto (fun n ↦ (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ)) atTop (𝓝 1)) :
    ∃ N : ℕ, ∀ n x, x ∈ X → 0 < (K (2*N+n)).eval (x : ℝ) * (K (2*N)).eval (x : ℝ) := by
  have he : ∀ᶠ n in atTop, ∀ x ∈ X, 0 < (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ) :=
    (eventually_all_finset X).mpr fun x hx ↦ (hE x hx).eventually_const_lt zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨N, ?_⟩
  suffices h : ∀ x ∈ X, ∀ n, 0 < (K (2*N+n)).eval (x : ℝ) * (K (2*N)).eval (x : ℝ) by
    exact fun n x hx ↦ h x hx n
  intro x hx n
  induction n with
  | zero =>
    simpa only [add_zero, pow_two] using sq_pos_of_ne_zero (hnonzero (2*N) x hx)
  | succ n ih =>
    have hn : N ≤ 2*N+n := by omega
    have hq := hN _ hn x hx
    let curr := (K (2*N+n)).eval (x : ℝ)
    let next := (K (2*N+n+1)).eval (x : ℝ)
    let initial := (K (2*N)).eval (x : ℝ)
    have hcurr : curr ≠ 0 := hnonzero _ _ hx
    have hq' : 0 < next / curr := hq
    have hstep : 0 < next * curr := by
      calc
        0 < (next / curr) * curr ^ 2 := mul_pos hq' (sq_pos_of_ne_zero hcurr)
        _ = next * curr := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hcurr]
    have hProd : 0 < (next * initial) * curr ^ 2 := by
      calc
        0 < (next * curr) * (curr * initial) := mul_pos hstep ih
        _ = _ := by ring
    have hRes : 0 < next * initial := by
      by_contra! hnot
      exact hProd.not_ge (mul_nonpos_of_nonpos_of_nonneg hnot (sq_nonneg _))
    simpa only [next, initial, Nat.add_assoc] using hRes

/-- An alternating nonzero multiplier on the ordered nodes reverses which
adjacent pairs change sign. Counting the complement of the s primal sign
changes gives m-s ordered, disjoint gaps of the dual polynomial. -/
theorem dualGapsFromAlternatingMultipliers
    (m s : ℕ) (nodes : Fin (m + 1) → ℝ) (P K B : Fin (m + 1) → ℝ)
    (hNodes : StrictMono nodes) (hP : ∀ i, P i ≠ 0)
    (hrel : ∀ i, K i = B i * P i)
    (halt : ∀ i : Fin m, B i.castSucc * B i.succ < 0)
    (hcount : (Finset.univ.filter (fun i : Fin m ↦ P i.castSucc * P i.succ < 0)).card = s) :
    ∃ iGap : Fin (m-s) → Fin m,
      (∀ i, nodes (iGap i).castSucc < nodes (iGap i).succ) ∧
      (∀ i j, i < j → nodes (iGap i).succ ≤ nodes (iGap j).castSucc) ∧
      (∀ i j, nodes j ≤ nodes (iGap i).castSucc ∨ nodes (iGap i).succ ≤ nodes j) ∧
      (∀ i, K (iGap i).castSucc * K (iGap i).succ < 0) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ ¬ P i.castSucc * P i.succ < 0)
  have hcardS : S.card = m-s := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ P i.castSucc * P i.succ < 0)
    rw [hcount, Finset.card_univ, Fintype.card_fin] at hcomp
    change s + S.card = m at hcomp
    omega
  let iGap : Fin (m-s) → Fin m := fun i ↦ (S.orderIsoOfFin hcardS i).val
  have hi (i : Fin (m-s)) : iGap i ∈ S := (S.orderIsoOfFin hcardS i).property
  have hiMono : StrictMono iGap := fun _ _ hij ↦ (S.orderIsoOfFin hcardS).strictMono hij
  refine ⟨iGap, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hNodes
    change (iGap i).val < (iGap i).val + 1
    omega
  · intro i j hij
    apply hNodes.monotone
    have h := hiMono hij
    change (iGap i).val < (iGap j).val at h
    change (iGap i).val + 1 ≤ (iGap j).val
    omega
  · intro i j
    by_cases hj : j.val ≤ (iGap i).val
    · exact Or.inl (hNodes.monotone hj)
    · exact Or.inr (hNodes.monotone (show ((iGap i).succ).val ≤ j.val by
        change (iGap i).val + 1 ≤ j.val
        omega))
  · intro i
    let j := iGap i
    have hj : ¬ P j.castSucc * P j.succ < 0 := (Finset.mem_filter.mp (hi i)).2
    have hpPositive : 0 < P j.castSucc * P j.succ :=
      lt_of_le_of_ne (le_of_not_gt hj) (mul_ne_zero (hP _) (hP _)).symm
    change K j.castSucc * K j.succ < 0
    rw [hrel, hrel]
    calc
      _ = (B j.castSucc * B j.succ) * (P j.castSucc * P j.succ) := by ring
      _ < 0 := mul_neg_of_neg_of_pos (halt j) hpPositive


/-- Parity limits in finite spectral coordinates. The argument uses the primal coefficient limits
and sign changes, the alternating signs of the reciprocal nodal derivatives, and the endpoint
ratios on E₊. -/
theorem smallDualParityConvergenceFromSpectralData
    (X : Finset ℝ) (m s : ℕ) (hd : m - s ≤ 2)
    (nodes : Fin (m + 1) → ℝ) (hNodes : StrictMono nodes)
    (hX : X = Finset.univ.image nodes)
    (ν : ℕ → ℝ → ℝ) (K P : ℕ → ℝ[X]) (C H : ℕ → ℝ)
    (w : ℕ → ↥X → ℝ) (c pe po : ↥X → ℝ) (h : ℝ)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = m - s)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < m - s → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval (x : ℝ)) ^ 2 = C n * (ν n x * ((K n).eval (x : ℝ)) ^ 2))
    (hE : ∀ x ∈ X, Tendsto (fun n ↦ (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ)) atTop (𝓝 1))
    (hHH : ∀ n, 0 < H n) (hww : ∀ n x, 0 < w n x)
    (hh : 0 < h) (hc : ∀ x, c x ≠ 0)
    (halt : ∀ (i : Fin m) (x y : ↥X), (x : ℝ) = nodes i.castSucc →
      (y : ℝ) = nodes i.succ → c x * c y < 0)
    (hprod : ∀ x, pe x * po x = h)
    (hP : ∀ n (x : ↥X), (P n).eval (x : ℝ) ≠ 0)
    (hcount : ∀ n, (Finset.univ.filter (fun i : Fin m ↦
      (P n).eval (nodes i.castSucc) * (P n).eval (nodes i.succ) < 0)).card = s)
    (hdual : ∀ n (x : ↥X), w n x * (P n).eval (x : ℝ) = H n * (c x * (K n).eval (x : ℝ)))
    (hH : Tendsto H atTop (𝓝 h))
    (hpe : ∀ x : ↥X, Tendsto (fun n ↦ (P (2*n)).eval (x : ℝ)) atTop (𝓝 (pe x)))
    (hpo : ∀ x : ↥X, Tendsto (fun n ↦ (P (2*n+1)).eval (x : ℝ)) atTop (𝓝 (po x))) :
    ∃ we wo : ↥X → ℝ,
      Tendsto (fun n ↦ w (2*n)) atTop (𝓝 we) ∧
      Tendsto (fun n ↦ w (2*n+1)) atTop (𝓝 wo) := by
  classical
  have hnode (i : Fin (m + 1)) : nodes i ∈ X := by
    rw [hX]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let jX : Fin (m + 1) → ↥X := fun i ↦ ⟨nodes i, hnode i⟩
  have hnonzero (n : ℕ) (x : ℝ) (hx : x ∈ X) : (K n).eval (x : ℝ) ≠ 0 := by
    intro hz
    let x' : ↥X := ⟨x,hx⟩
    have hdEq := hdual n x'
    have hzero : (K n).eval (x' : ℝ) = 0 := hz
    rw [hzero, mul_zero, mul_zero] at hdEq
    exact mul_ne_zero (hww n x').ne' (hP n x') hdEq
  obtain ⟨N, hStable⟩ := eventuallyStableDualSigns X K hnonzero hE
  let B : Fin (m + 1) → ℝ := fun i ↦ w (2*N) (jX i) / (H (2*N) * c (jX i))
  have hrelB (i : Fin (m + 1)) : (K (2*N)).eval (nodes i) = B i * (P (2*N)).eval (nodes i) := by
    have hdEq := hdual (2*N) (jX i)
    have hden := mul_ne_zero (hHH (2*N)).ne' (hc (jX i))
    change (K (2*N)).eval (jX i : ℝ) = B i * (P (2*N)).eval (jX i : ℝ)
    rw [show B i * (P (2*N)).eval (jX i : ℝ) =
        (w (2*N) (jX i) * (P (2*N)).eval (jX i : ℝ)) / (H (2*N) * c (jX i)) by
      dsimp [B]
      ring]
    exact (eq_div_iff hden).mpr (by linear_combination -hdEq)
  have haltB (i : Fin m) : B i.castSucc * B i.succ < 0 := by
    dsimp only [B]
    rw [div_mul_div_comm]
    apply div_neg_of_pos_of_neg (mul_pos (hww _ _) (hww _ _))
    have halt' := halt i (jX i.castSucc) (jX i.succ) rfl rfl
    have hOrder :
        (H (2*N) * c (jX i.castSucc)) * (H (2*N) * c (jX i.succ)) =
          H (2*N) ^ 2 * (c (jX i.castSucc) * c (jX i.succ)) := by ring
    rw [hOrder]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (hHH _).ne') halt'
  obtain ⟨iGap, hlr, hsep, hconsecutive, hstart⟩ := dualGapsFromAlternatingMultipliers
    m s nodes (fun i ↦ (P (2*N)).eval (nodes i)) (fun i ↦ (K (2*N)).eval (nodes i)) B hNodes
    (fun i ↦ hP (2*N) (jX i)) hrelB haltB (hcount (2*N))
  let l := fun i ↦ nodes (iGap i).castSucc
  let r := fun i ↦ nodes (iGap i).succ
  have hgap (i : Fin (m - s)) : l i ∈ X ∧ r i ∈ X ∧ ∀ x ∈ X, x ≤ l i ∨ r i ≤ x := by
    refine ⟨hnode _, hnode _, ?_⟩
    intro x hx
    rw [hX] at hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hconsecutive i j
  let K' := fun n ↦ K (n+2*N)
  have hstart' (i : Fin (m - s)) : (K' 0).eval (l i) * (K' 0).eval (r i) < 0 := by
    simpa [K', l, r] using hstart i
  have hStable' (n : ℕ) (i : Fin (m - s)) :
      (0 < (K' n).eval (l i) * (K' 0).eval (l i)) ∧
      (0 < (K' n).eval (r i) * (K' 0).eval (r i)) := by
    simpa only [K', zero_add, Nat.add_comm] using
      And.intro (hStable n (l i) (hgap i).1) (hStable n (r i) (hgap i).2.1)
  have hTransport' (n : ℕ) (x : ℝ) (hx : x ∈ X) :
      ν (n + 2 + 2*N) x * ((K' (n + 1)).eval (x : ℝ)) ^ 2 =
        C (n+2*N) * (ν (n+2*N) x * ((K' n).eval (x : ℝ)) ^ 2) := by
    simpa only [K', Nat.add_right_comm n 2  (2*N), Nat.add_right_comm n 1 (2*N)] using
      htransport (n+2*N) x hx
  have hE' (x : ℝ) (hx : x ∈ X) :
      Tendsto (fun n ↦ (K' (n+1)).eval (x : ℝ) / (K' n).eval (x : ℝ)) atTop (𝓝 1) := by
    simpa only [K', Function.comp_def, Nat.add_right_comm _ 1 (2*N)] using
      (hE x hx).comp (tendsto_add_atTop_nat (2*N))
  obtain ⟨KLim, hKLim⟩ := smallDualEvaluationLimits X (fun n ↦ ν (n+2*N))
    K' (fun n ↦ C (n+2*N)) (m-s) hd l r hlr hsep hgap
    (fun n ↦ hmonic _) (fun n ↦ hdeg _) hstart' hStable'
    (fun n ↦ hν _) (fun n ↦ hnonzero _) (fun n ↦ hortho _) (fun n ↦ hC _) hTransport' hE'
  have hK (x : ↥X) : Tendsto (fun n ↦ (K n).eval (x : ℝ)) atTop (𝓝 (KLim x)) :=
    (tendsto_add_atTop_iff_nat (f := fun n ↦ (K n).eval (x : ℝ)) (2*N)).mp (hKLim x)
  exact ⟨_, _, weightRecoveryFromDualLimits (↥X) w
    (fun n x ↦ (P n).eval (x : ℝ)) (fun n x ↦ (K n).eval (x : ℝ)) H c pe po
    (fun x ↦ KLim x) h hh hc hprod hP hdual hH hpe hpo hK⟩
end ForsytheCG
