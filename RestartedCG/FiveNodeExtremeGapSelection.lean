module

public import RestartedCG.FiveNodeExtremeGapSelectionStatement
public import RestartedCG.FiniteExteriorWindows
public import RestartedCG.DualRootIsolation
public import RestartedCG.SixNodeRootTracking

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

private theorem finiteDegreeEvalLimit (d : ℕ) (K : ℕ → ℝ[X]) (Q : ℝ[X]) (x : ℝ)
    (hK : ∀ n, (K n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (h : ∀ j, Tendsto (fun n ↦ (K n).coeff j) atTop (𝓝 (Q.coeff j))) :
    Tendsto (fun n ↦ (K n).eval x) atTop (𝓝 (Q.eval x)) := by
  have hEval (n : ℕ) := (K n).eval_eq_sum_range' (Nat.lt_succ_of_le (hK n)) x
  rw [Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ) x]
  simp only [hEval]
  exact tendsto_finsetSum _ fun j _ ↦ (h j).mul_const _

private theorem nodalLinearDegree (A : Finset ℝ) (θ : ℝ) :
    (Lagrange.nodal A id * (X - C θ)).natDegree ≤ A.card + 1 := by
  refine natDegree_mul_le.trans_eq ?_
  rw [Lagrange.natDegree_nodal, natDegree_X_sub_C]

set_option maxHeartbeats 3000000 in
theorem fiveNodeExtremeGapSelection : FiveNodeExtremeGapSelection := by
  classical
  intro A K l r exteriorRight hlr hSide hK hGap hSub
  let b := max r (∑ g ∈ A, |g|) + 1
  have hb : r < b := by dsimp only [b]; linarith [le_max_left r (∑ g ∈ A, |g|)]
  have hAbove (g : ℝ) (hg : g ∈ A) : g < b := by
    have h : |g| ≤ ∑ x ∈ A, |x| := Finset.single_le_sum (fun x _ ↦ abs_nonneg x) hg
    dsimp only [b]
    linarith [le_abs_self g, le_max_right r (∑ g ∈ A, |g|)]
  have hAvoidGap (g : ℝ) (hg : g ∈ A) : g ∉ Set.Icc l r := by
    intro h
    have hs := hSide g hg
    cases exteriorRight
    · exact (show g < l from hs).not_ge h.1
    · exact (show r < g from hs).not_ge h.2
  obtain ⟨L, U, hWidth, hNear, hAvoid, hSep⟩ :=
    finiteExteriorWindows A l r b (b + 1) hlr hb (lt_add_of_pos_right b zero_lt_one)
      (fun g hg ↦ ⟨hAvoidGap g hg, fun hm ↦ (hAbove g hg).not_ge hm.1⟩)
  have hExteriorSign :
      ∀ᶠ n in atTop, ∀ g ∈ A, (K n).eval (L g) * (K n).eval (U g) < 0 := by
    apply (eventually_all_finset A).mpr
    intro g hg
    by_contra hc
    obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hc)
    obtain ⟨ψ, θ, hψ, hθ, hCoeffs⟩ := hSub φ hφ
    let Q := Lagrange.nodal A id * (X - C θ)
    have hQL := finiteDegreeEvalLimit _ _ Q (L g) (fun n ↦ (hK _).natDegree_eq.le)
      (nodalLinearDegree A θ) hCoeffs
    have hQU := finiteDegreeEvalLimit _ _ Q (U g) (fun n ↦ (hK _).natDegree_eq.le)
      (nodalLinearDegree A θ) hCoeffs
    have hPos : 0 ≤ Q.eval (L g) * Q.eval (U g) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (hQL.mul hQU) (fun n ↦ le_of_not_gt (hBad (ψ n)))
    have hFactorPos (z : ℝ) (hz : z < L g ∨ U g < z) : 0 < (L g - z) * (U g - z) := by
      rcases hz with h | h
      · exact mul_pos (sub_pos.mpr h)
          (sub_pos.mpr (h.trans ((hWidth g hg).1.trans (hWidth g hg).2)))
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (((hWidth g hg).1.trans (hWidth g hg).2).trans h)) (sub_neg.mpr h)
    have hOutθ : θ < L g ∨ U g < θ := (hAvoid g hg).1.elim
      (fun h ↦ Or.inr (h.trans_le hθ.1)) (fun h ↦ Or.inl (hθ.2.trans_lt h))
    have hProd : 0 < (∏ z ∈ A.erase g, (L g - z)) * (∏ z ∈ A.erase g, (U g - z)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_pos fun z hz ↦ hFactorPos z
        (hNear g hg z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1)
    have hNodal (x : ℝ) :
        (Lagrange.nodal A id).eval x = (x - g) * ∏ z ∈ A.erase g, (x - z) := by
      rw [Lagrange.eval_nodal]
      simp only [id_eq]
      exact (Finset.mul_prod_erase A _ hg).symm
    have hNeg : Q.eval (L g) * Q.eval (U g) < 0 := by
      simp only [Q, eval_mul, eval_sub, eval_X, eval_C, hNodal]
      calc
        _ = ((L g - g) * (U g - g)) *
            (((∏ z ∈ A.erase g, (L g - z)) * (∏ z ∈ A.erase g, (U g - z))) *
              ((L g - θ) * (U g - θ))) := by ring
        _ < 0 := mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (sub_neg.mpr (hWidth g hg).1) (sub_pos.mpr (hWidth g hg).2))
          (mul_pos hProd (hFactorPos θ hOutθ))
    exact hNeg.not_ge hPos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hGap.and hExteriorSign)
  let S : Finset (Option ↥A) := Finset.univ
  let L' (i : Option ↥A) := i.elim l (fun g ↦ L g)
  let U' (i : Option ↥A) := i.elim r (fun g ↦ U g)
  let ij (i : Option ↥A) : Fin 2 ⊕ ↥A := i.elim (Sum.inl 0) Sum.inr
  have hij : Function.Injective ij := by
    intro i j h
    cases i <;> cases j <;> simp_all [ij]
  have hCard : S.card = A.card + 1 := by
    simp only [S, Finset.card_univ, Fintype.card_option, Fintype.card_coe]
  have hRoots (n : ℕ) := polynomialSignWindowIsolation S L' U' (K (N + n))
    (fun i _ ↦ by
      cases i with
      | none => exact hlr
      | some g => exact (hWidth g g.property).1.trans (hWidth g g.property).2)
    (fun i _ j _ hne ↦ by
      have h := hSep (fun heq ↦ hne (hij heq))
      cases i <;> cases j <;> exact h)
    (hCard.symm ▸ hK (N + n))
    (fun i _ ↦ by
      have h := hN (N + n) (by omega)
      cases i with | none => exact h.1 | some g => exact h.2 g g.property)
  choose t ht hFact hUnique using hRoots
  refine ⟨N, t, ?_, hFact, ?_⟩
  · intro n
    have h0 := ht n none (Finset.mem_univ _)
    refine ⟨h0.1, h0.2, ?_⟩
    intro x hx
    change (K (N + n)).eval x = 0 at hx
    rw [hFact n, eval_prod, Finset.prod_eq_zero_iff] at hx
    obtain ⟨i, _, h⟩ := hx
    have hx : x = t n i := sub_eq_zero.mp (by simpa only [eval_sub, eval_X, eval_C] using h)
    subst x
    cases i with
    | none => cases exteriorRight <;> exact le_rfl
    | some g =>
        have hg := ht n (some g) (Finset.mem_univ _)
        have hFar := (hAvoid g g.property).1
        have hs := hSide g g.property
        cases exteriorRight
        · have hBefore : U g < l := hFar.resolve_right (fun h ↦
            (show (g : ℝ) < l from hs).not_gt ((hlr.trans h).trans (hWidth g g.property).1))
          exact (hg.1.2.trans (hBefore.trans h0.1.1)).le
        · have hAfter : r < L g := hFar.resolve_left (fun h ↦
            (show r < (g : ℝ) from hs).not_gt (((hWidth g g.property).2.trans h).trans hlr))
          exact (h0.1.2.trans (hAfter.trans hg.1.1)).le
  · intro g
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    by_contra! h
    obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr h)
    let f (n : ℕ) := N + φ n
    have hf : StrictMono f := fun _ _ h ↦ Nat.add_lt_add_left (hφ h) N
    obtain ⟨ψ, θ, hψ, hθ, hCoeff⟩ := hSub f hf
    let y (n : ℕ) := t (φ (ψ n)) (some g)
    have hY (n : ℕ) : y n ∈ Set.Icc (L g) (U g) := by
      have ht' := (ht (φ (ψ n)) (some g) (Finset.mem_univ _)).1
      exact ⟨ht'.1.le, ht'.2.le⟩
    obtain ⟨z, hz, χ, hχ, hZ⟩ := isCompact_Icc.tendsto_subseq hY
    let Q := Lagrange.nodal A id * (X - C θ)
    have hRoot := boundedDegreeRootLimit (A.card + 1) _ Q _ z
      (fun n ↦ (hK (f (ψ (χ n)))).natDegree_eq.le) (nodalLinearDegree A θ)
      (fun j ↦ (hCoeff j).comp hχ.tendsto_atTop) hZ
      (Eventually.of_forall fun n ↦ (ht (φ (ψ (χ n))) (some g) (Finset.mem_univ _)).2)
    change Q.eval z = 0 at hRoot
    simp only [Q, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
      Lagrange.eval_nodal, Finset.prod_eq_zero_iff, id_eq] at hRoot
    have hEq : z = (g : ℝ) := by
      rcases hRoot with ⟨u, hu, rfl⟩ | he
      · by_contra hu'
        rcases hNear g g.property z hu hu' with h | h
        · exact h.not_ge hz.1
        · exact h.not_ge hz.2
      · subst z
        rcases (hAvoid g g.property).1 with h | h
        · exact (lt_irrefl _ (hz.2.trans_lt (h.trans_le hθ.1))).elim
        · exact (lt_irrefl _ (hθ.2.trans_lt (h.trans_le hz.1))).elim
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (hEq ▸ hZ) ε hε
    exact (hBad (ψ (χ m))).not_gt (hm m le_rfl)

end RestartedCG
