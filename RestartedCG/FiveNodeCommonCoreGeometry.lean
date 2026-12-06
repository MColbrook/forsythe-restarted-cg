module

public import RestartedCG.FiveNodeCommonCoreGeometryStatement
public import RestartedCG.FiveNodeRootGeometry
public import RestartedCG.FiniteOrthogonalGapRoots
public import RestartedCG.DualRootIsolation

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

set_option maxHeartbeats 3000000 in
theorem fiveNodeCommonCoreGeometry : FiveNodeCommonCoreGeometry := by
  classical
  intro e Pe Po ue uo α h J D he hh hPe hPo hw hOrthE hOrthO hGeom
  have hPprod (x : ℝ) : Pe.eval x * Po.eval x - h = fiveNodeNodalValue e x * (x - α) := by
    have heval : D.eval x = fiveNodeNodalValue e x := by
      change (Lagrange.nodal (Finset.univ.image e) id).eval x = _
      rw [Lagrange.eval_nodal, Finset.prod_image (fun _ _ _ _ h ↦ he.injective h)]
      rfl
    have heq := congrArg (Polynomial.eval x) hGeom
    simpa only [eval_mul, eval_sub, eval_C, eval_X, heval] using heq
  have hprodNode (x : ℝ) (hx : x ∈ J) : Pe.eval x * Po.eval x = h := by
    have hd : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
    have heq := congrArg (Polynomial.eval x) hGeom
    simp only [eval_mul, eval_sub, eval_C, eval_X, hd, zero_mul] at heq
    exact sub_eq_zero.mp heq
  have hNotZero (x : ℝ) (hx : x ∈ J) : Pe.eval x ≠ 0 ∧ Po.eval x ≠ 0 := by
    have hn : Pe.eval x * Po.eval x ≠ 0 := by rw [hprodNode x hx]; exact hh.ne'
    exact ⟨fun h ↦ hn (by rw [h, zero_mul]), fun h ↦ hn (by rw [h, mul_zero])⟩
  obtain ⟨re, je, hre, hje, hRootE, hGapsE, hPE⟩ :=
    finiteOrthogonalGapRoots 4 3 e ue Pe he hPe (by decide)
      (fun x hx ↦ (hw x hx).1) (fun x hx ↦ (hNotZero x hx).1) hOrthE
  obtain ⟨ro, jo, hro, hjo, hRootO, hGapsO, hPO⟩ :=
    finiteOrthogonalGapRoots 4 3 e uo Po he hPo (by decide)
      (fun x hx ↦ (hw x hx).2) (fun x hx ↦ (hNotZero x hx).2) hOrthO
  have hGeomE := fiveNodeRootGeometry e re je α h he hje hh hGapsE
    (fun i ↦ by simpa only [show Pe.eval (re i) = 0 from hRootE i, zero_mul, zero_sub] using
      (hPprod (re i)).symm)
  have hGeomO := fiveNodeRootGeometry e ro jo α h he hjo hh hGapsO
    (fun i ↦ by simpa only [show Po.eval (ro i) = 0 from hRootO i, mul_zero, zero_sub] using
      (hPprod (ro i)).symm)
  have hNode (i : Fin 5) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hAlt (i : Fin 4) : D.derivative.eval (e i.castSucc) * D.derivative.eval (e i.succ) < 0 := by
    apply consecutiveNodalDerivativeSigns J _ _ (hNode _) (hNode _)
    · apply he
      change i.val < i.val + 1
      omega
    · intro t ht
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      by_cases hk : k.val ≤ i.val
      · exact Or.inl (he.monotone hk)
      · exact Or.inr (he.monotone (show i.val + 1 ≤ k.val from by omega))
  have hD₄ : 0 < D.derivative.eval (e 4) := by
    change 0 < (Lagrange.nodal J id).derivative.eval (id (e 4))
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (hNode 4), Lagrange.eval_nodal]
    apply Finset.prod_pos
    intro t ht
    obtain ⟨hne, htJ⟩ := Finset.mem_erase.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htJ
    exact sub_pos.mpr (he (lt_of_le_of_ne (by omega) (fun h ↦ hne (congrArg e h))))
  have hD₃ : D.derivative.eval (e 3) < 0 := by
    have hs := hAlt (3 : Fin 4)
    change D.derivative.eval (e 3) * D.derivative.eval (e 4) < 0 at hs
    rcases mul_neg_iff.mp hs with ⟨_, hb⟩ | ⟨hn, _⟩
    · exact (hD₄.not_gt hb).elim
    · exact hn
  have hD₂ : 0 < D.derivative.eval (e 2) := by
    have hs := hAlt (2 : Fin 4)
    change D.derivative.eval (e 2) * D.derivative.eval (e 3) < 0 at hs
    rcases mul_neg_iff.mp hs with ⟨hp, _⟩ | ⟨_, hb⟩
    · exact hp
    · exact (hD₃.not_gt hb).elim
  have hD₁ : D.derivative.eval (e 1) < 0 := by
    have hs := hAlt (1 : Fin 4)
    change D.derivative.eval (e 1) * D.derivative.eval (e 2) < 0 at hs
    rcases mul_neg_iff.mp hs with ⟨_, hb⟩ | ⟨hn, _⟩
    · exact (hD₂.not_gt hb).elim
    · exact hn
  have hEval (p : ℝ[X]) (r : Fin 3 → ℝ) (hp : p = ∏ i, (X - C (r i))) (x : ℝ) :
      p.eval x = ∏ i, (x - r i) := by simp only [hp, eval_prod, eval_sub, eval_X, eval_C]
  have hEvalTriple (p : ℝ[X]) (r : Fin 3 → ℝ) (hp : p = ∏ i, (X - C (r i))) (x : ℝ) :
      p.eval x = (x - r 0) * ((x - r 1) * (x - r 2)) := by
    rw [hEval p r hp x]
    simp [Fin.prod_univ_succ, Fin.succ]
  have hC0 : (0 : Fin 4).castSucc = (0 : Fin 5) := by decide
  have hC1 : (1 : Fin 4).castSucc = (1 : Fin 5) := by decide
  have hC2 : (2 : Fin 4).castSucc = (2 : Fin 5) := by decide
  have hC3 : (3 : Fin 4).castSucc = (3 : Fin 5) := by decide
  have hS0 : (0 : Fin 4).succ = (1 : Fin 5) := by decide
  have hS1 : (1 : Fin 4).succ = (2 : Fin 5) := by decide
  have hS2 : (2 : Fin 4).succ = (3 : Fin 5) := by decide
  have hS3 : (3 : Fin 4).succ = (4 : Fin 5) := by decide
  have h12 := he (show (1 : Fin 5) < 2 from by decide)
  have h23 := he (show (2 : Fin 5) < 3 from by decide)
  have hLeftSigns (p : ℝ[X]) (r : Fin 3 → ℝ) (j : Fin 3 → Fin 4)
      (hp : p = ∏ i, (X - C (r i)))
      (hG : ∀ i, r i ∈ Set.Ioo (e (j i).castSucc) (e (j i).succ))
      (h0 : j 0 = 0) (h1 : j 1 = 2) (h2 : j 2 = 3) :
      p.eval (e 1) * D.derivative.eval (e 1) < 0 ∧
        0 < p.eval (e 2) * D.derivative.eval (e 2) := by
    have hR0 : r 0 ∈ Set.Ioo (e 0) (e 1) := by simpa only [h0, hC0, hS0] using hG 0
    have hR1 : r 1 ∈ Set.Ioo (e 2) (e 3) := by simpa only [h1, hC2, hS2] using hG 1
    have hR2 : r 2 ∈ Set.Ioo (e 3) (e 4) := by simpa only [h2, hC3, hS3] using hG 2
    have hPos (x : ℝ) (h₀ : r 0 < x) (h₁ : x < r 1) (h₂ : x < r 2) : 0 < p.eval x := by
      rw [hEvalTriple p r hp]
      exact mul_pos (sub_pos.mpr h₀) (mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₂))
    exact ⟨mul_neg_of_pos_of_neg (hPos _ hR0.2 (h12.trans hR1.1) (h12.trans (h23.trans hR2.1))) hD₁,
      mul_pos (hPos _ (hR0.2.trans h12) hR1.1 (h23.trans hR2.1)) hD₂⟩
  have hRightSigns (p : ℝ[X]) (r : Fin 3 → ℝ) (j : Fin 3 → Fin 4)
      (hp : p = ∏ i, (X - C (r i)))
      (hG : ∀ i, r i ∈ Set.Ioo (e (j i).castSucc) (e (j i).succ))
      (h0 : j 0 = 0) (h1 : j 1 = 1) (h2 : j 2 = 3) :
      p.eval (e 2) * D.derivative.eval (e 2) < 0 ∧
        0 < p.eval (e 3) * D.derivative.eval (e 3) := by
    have hR0 : r 0 ∈ Set.Ioo (e 0) (e 1) := by simpa only [h0, hC0, hS0] using hG 0
    have hR1 : r 1 ∈ Set.Ioo (e 1) (e 2) := by simpa only [h1, hC1, hS1] using hG 1
    have hR2 : r 2 ∈ Set.Ioo (e 3) (e 4) := by simpa only [h2, hC3, hS3] using hG 2
    have hNeg (x : ℝ) (h₀ : r 0 < x) (h₁ : r 1 < x) (h₂ : x < r 2) : p.eval x < 0 := by
      rw [hEvalTriple p r hp]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr h₀) (mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₂))
    exact ⟨mul_neg_of_neg_of_pos (hNeg _ (hR0.2.trans h12) hR1.2 (h23.trans hR2.1)) hD₂,
      mul_pos_of_neg_of_neg (hNeg _ (hR0.2.trans (h12.trans h23)) (hR1.2.trans h23) hR2.1) hD₃⟩
  rcases hGeomE with ⟨he0, he1, he2, hα, hαE₁, hαE₂, hPEα, hQE⟩ |
      ⟨he0, he1, he2, hα, hαE₁, hαE₂, hPEα, hQE⟩
  · rcases hGeomO with ⟨ho0, ho1, ho2, _, hαO₁, hαO₂, hPOα, _⟩ | ⟨_, _, _, hImpossible, _⟩
    · have hej : je = jo := by
        funext i
        fin_cases i
        · exact he0.trans ho0.symm
        · exact he1.trans ho1.symm
        · exact he2.trans ho2.symm
      refine ⟨re, ro, je, hje, (fun i ↦ ⟨hGapsE i, by simpa only [hej] using hGapsO i⟩), hPE, hPO, he0, he2,
        Or.inl ⟨he1, hα, hαE₁, hαE₂, hαO₁, hαO₂, ?_, ?_, ?_, ?_⟩⟩
      · rwa [hEval Pe re hPE]
      · rwa [hEval Po ro hPO]
      · intro z hz
        linarith only [hPprod z, hQE z hz, hh]
      · rintro p (rfl | rfl)
        · exact hLeftSigns _ re je hPE hGapsE he0 he1 he2
        · exact hLeftSigns _ ro jo hPO hGapsO ho0 ho1 ho2
    · exact (hα.not_gt hImpossible).elim
  · rcases hGeomO with ⟨_, _, _, hImpossible, _⟩ | ⟨ho0, ho1, ho2, _, hαO₁, hαO₂, hPOα, _⟩
    · exact (hα.not_gt hImpossible).elim
    · have hej : je = jo := by
        funext i
        fin_cases i
        · exact he0.trans ho0.symm
        · exact he1.trans ho1.symm
        · exact he2.trans ho2.symm
      refine ⟨re, ro, je, hje, (fun i ↦ ⟨hGapsE i, hej.symm ▸ hGapsO i⟩), hPE, hPO, he0, he2,
        Or.inr ⟨he1, hα, hαE₁, hαE₂, hαO₁, hαO₂, ?_, ?_, ?_, ?_⟩⟩
      · rwa [hEval Pe re hPE]
      · rwa [hEval Po ro hPO]
      · intro z hz
        linarith only [hPprod z, hQE z hz, hh]
      · rintro p (rfl | rfl)
        · exact hRightSigns _ re je hPE hGapsE he0 he1 he2
        · exact hRightSigns _ ro jo hPO hGapsO ho0 ho1 ho2

theorem fiveNodeCoreLinearRootInGap : FiveNodeCoreLinearRootInGap := by
  intro J l r h u P R D hl hr hh hR hu hRec hL hU
  have hEval (x : ℝ) (hx : x ∈ J) (hn : D.derivative.eval x ≠ 0) :
      R.eval x = u x * (P.eval x * D.derivative.eval x) / h := by
    have he := (eq_div_iff hn).mp (hRec x hx)
    apply (eq_div_iff hh.ne').mpr
    calc
      _ = h * R.eval x := mul_comm _ _
      _ = _ := by rw [← he]; ring
  have hl' : D.derivative.eval l ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hL
    exact (lt_irrefl 0) hL
  have hr' : D.derivative.eval r ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hU
    exact (lt_irrefl 0) hU
  have hRL : R.eval l ≤ 0 := by
    rw [hEval l hl hl']
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hu l hl) hL.le) hh.le
  have hRU : 0 ≤ R.eval r := by
    rw [hEval r hr hr']
    exact div_nonneg (mul_nonneg (hu r hr) hU.le) hh.le
  let θ := -R.coeff 0
  have hFact : R = X - C θ := by
    rw [hR.monic.eq_X_add_C hR.natDegree_eq]
    simp [θ]
  rw [hFact, eval_sub, eval_X, eval_C] at hRL hRU
  exact ⟨θ, ⟨sub_nonpos.mp hRL, sub_nonneg.mp hRU⟩, hFact⟩

end RestartedCG
