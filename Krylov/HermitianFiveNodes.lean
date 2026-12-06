module
public import Krylov.HermitianFiveGeometry
public import Krylov.HermitianSubsetGaps

/-! # The reciprocal sextic and its two possible gap patterns
The finite orthogonality theorem and endpoint-sign calculation are
from the authors' `RestartedCG.FiveNodeCommonCoreGeometry`.
-/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian

theorem reciprocal_five_factor (J : Finset ℝ) (M : ℝ[X]) (h : ℝ)
    (hJ : J.card=5) (hM : M.IsMonicOfDegree 6) (hh : h<1)
    (hv : ∀ e ∈ J, M.eval e=h*e^6) :
    ∃ α : ℝ, M-C h*X^6=C (1-h)*Lagrange.nodal J id*(X-C α) := by
  classical
  let D := Lagrange.nodal J id
  let Q := C (1-h)⁻¹*(M-C h*X^6)
  have hn := (sub_pos.mpr hh).ne'
  have hQ : Q.IsMonicOfDegree 6 := by
    apply (isMonicOfDegree_iff _ _).mpr
    constructor
    · apply (natDegree_C_mul_le _ _).trans
      exact (natDegree_sub_le _ _).trans (max_le hM.natDegree_eq.le
        ((natDegree_C_mul_le _ _).trans (by simp)))
    · simp [Q,coeff_C_mul,coeff_sub,((isMonicOfDegree_iff _ _).mp hM).2,hn]
  have dvd : D ∣ Q := by
    rw [show D=Lagrange.nodal J id by rfl,Lagrange.nodal_eq]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab; exact pairwise_coprime_X_sub_C (s:=id) Function.injective_id hab
    · intro t ht; apply dvd_iff_isRoot.mpr
      simp [IsRoot,Q,hv t ht]
  obtain ⟨R,hr⟩ := dvd
  have hD : D.IsMonicOfDegree 5 := ⟨Lagrange.natDegree_nodal.trans hJ,Lagrange.nodal_monic⟩
  have hR : R.IsMonicOfDegree 1 := hD.of_mul_left (hr ▸ hQ)
  refine ⟨-R.coeff 0,?_⟩
  have hmon := hR.monic.eq_X_add_C hR.natDegree_eq
  calc
    M-C h*X^6=C (1-h)*Q := by
      simp only [Q,←mul_assoc,←C_mul,mul_inv_cancel₀ hn,map_one,one_mul]
    _ = C (1-h)*D*(X-C (-R.coeff 0)) := by
      rw [hr,mul_assoc]; congr 2; simpa using hmon

/-- Both reflected cubics omit the same middle gap. The endpoint signs
hold for either phase. The outermost roots also locate a test point to
the right or the left of that gap. -/
theorem reciprocal_five_geometry (e : Fin 5 → ℝ) (Pe Po : ℝ[X]) (E O : Finset ℝ)
    (ue uo : ℝ → ℝ) (α h : ℝ)
    (he : StrictMono e) (he0 : ∀ i, e i≠0) (hh : 0<h) (hh1 : h<1)
    (hPe : Pe.IsMonicOfDegree 3) (hPo : Po.IsMonicOfDegree 3) :
    let J := Finset.univ.image e
    let D := Lagrange.nodal J id
    E⊆J → O⊆J → 3<E.card → 3<O.card →
    (∀ t ∈ E, 0<ue t) → (∀ t ∈ O, 0<uo t) →
    (∀ q : ℝ[X], q.natDegree<3 → ∑ x ∈ E, ue x*(Pe*q).eval x=0) →
    (∀ q : ℝ[X], q.natDegree<3 → ∑ x ∈ O, uo x*(Po*q).eval x=0) →
    Pe*Po-C h*X^6=C (1-h)*D*(X-C α) →
    ∃ (re ro : Fin 3 → ℝ) (j : Fin 3 → Fin 4), StrictMono j ∧
      (∀ i, re i∈Ioo (e (j i).castSucc) (e (j i).succ) ∧
            ro i∈Ioo (e (j i).castSucc) (e (j i).succ)) ∧
      Pe=∏ i, (X-C (re i)) ∧ Po=∏ i, (X-C (ro i)) ∧ j 0=0 ∧ j 2=3 ∧
      ((j 1=2 ∧ e 2<α ∧ α<e 4 ∧ ∀ F, F=Pe ∨ F=Po →
        F.eval (e 1)*D.derivative.eval (e 1)<0 ∧ 0<F.eval (e 2)*D.derivative.eval (e 2)) ∨
       (j 1=1 ∧ e 0<α ∧ α<e 2 ∧ ∀ F, F=Pe ∨ F=Po →
        F.eval (e 2)*D.derivative.eval (e 2)<0 ∧ 0<F.eval (e 3)*D.derivative.eval (e 3))) := by
  classical
  intro J D hE hO hEc hOc hWe hWo hOrthE hOrthO hGeom
  have heval (t : ℝ) : D.eval t = fiveNodeNodalValue e t := by
    change (Lagrange.nodal (Finset.univ.image e) id).eval t=_
    rw [Lagrange.eval_nodal,Finset.prod_image (fun _ _ _ _ h ↦ he.injective h)]
    rfl
  have prodEq (t : ℝ) : Pe.eval t*Po.eval t-h*t^6 = (1-h)*(D.eval t*(t-α)) := by
    simpa only [eval_mul,eval_sub,eval_pow,eval_X,eval_C,mul_assoc] using congrArg (eval t) hGeom
  have hNotZero (t : ℝ) (ht : t∈J) : Pe.eval t≠0 ∧ Po.eval t≠0 := by
    have hd : D.eval t=0 := Lagrange.eval_nodal_at_node (v:=id) ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have hP := prodEq (e i)
    rw [hd,zero_mul,mul_zero,sub_eq_zero] at hP
    have hp := (hP.trans_ne (mul_ne_zero hh.ne' (pow_ne_zero 6 (he0 i))))
    exact ⟨fun q ↦ hp (by rw [q,zero_mul]),fun q ↦ hp (by rw [q,mul_zero])⟩
  obtain ⟨re,je,_,hje,rootE,hGapsE,hPE⟩ := subset_gap_roots 4 3 e E ue Pe he hPe hEc hWe hOrthE hE
    (fun t ht ↦ (hNotZero t ht).1)
  obtain ⟨ro,jo,_,hjo,rootO,hGapsO,hPO⟩ := subset_gap_roots 4 3 e O uo Po he hPo hOc hWo hOrthO hO
    (fun t ht ↦ (hNotZero t ht).2)
  have sg (t : ℝ) (ht : Pe.eval t=0 ∨ Po.eval t=0) :
      fiveNodeNodalValue e t*(t-α)≤0 := by
    have heq := prodEq t
    rcases ht with ht | ht <;> rw [ht] at heq <;> simp only [zero_mul,mul_zero,zero_sub] at heq
    all_goals
      rw [←heval]
      exact nonpos_of_mul_nonpos_right (heq.symm.trans_le (neg_nonpos.mpr
        (mul_nonneg hh.le (by positivity)))) (sub_pos.mpr hh1)
  have hGeomE := five_gap_pattern e re je α he hje hGapsE (fun i ↦ sg _ (Or.inl (rootE i)))
  have hGeomO := five_gap_pattern e ro jo α he hjo hGapsO (fun i ↦ sg _ (Or.inr (rootO i)))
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
  rcases hGeomE with ⟨e0,e1,e2,ha,hb⟩ | ⟨e0,e1,e2,ha,hb⟩
  · rcases hGeomO with ⟨o0,o1,o2,_,_⟩ | ⟨_,_,_,_,ho⟩
    · have eqj : je=jo := by
        funext i; fin_cases i
        · exact e0.trans o0.symm
        · exact e1.trans o1.symm
        · exact e2.trans o2.symm
      refine ⟨re,ro,je,hje,fun i ↦ ⟨hGapsE i,eqj ▸ hGapsO i⟩,hPE,hPO,e0,e2,
        Or.inl ⟨e1,ha,hb,?_⟩⟩
      rintro F (rfl|rfl)
      · exact hLeftSigns _ _ _ hPE hGapsE e0 e1 e2
      · exact hLeftSigns _ _ _ hPO hGapsO o0 o1 o2
    · exact (lt_asymm ha ho).elim
  · rcases hGeomO with ⟨_,_,_,ho,_⟩ | ⟨o0,o1,o2,_,_⟩
    · exact (lt_asymm hb ho).elim
    · have eqj : je=jo := by
        funext i; fin_cases i
        · exact e0.trans o0.symm
        · exact e1.trans o1.symm
        · exact e2.trans o2.symm
      refine ⟨re,ro,je,hje,fun i ↦ ⟨hGapsE i,eqj ▸ hGapsO i⟩,hPE,hPO,e0,e2,
        Or.inr ⟨e1,ha,hb,?_⟩⟩
      rintro F (rfl|rfl)
      · exact hRightSigns _ _ _ hPE hGapsE e0 e1 e2
      · exact hRightSigns _ _ _ hPO hGapsO o0 o1 o2

end ForsytheKrylov.Hermitian
