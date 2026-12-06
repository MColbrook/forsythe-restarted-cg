module

public import RestartedCG.QuarticExampleDeterminantDerivativesStatement
public import RestartedCG.QuarticExampleJointMoments
public import RestartedCG.QuarticExampleWeightedDerivative

@[expose] public section


open scoped BigOperators ContDiff Classical

namespace ForsytheCG

open ProofProject

private theorem withinFinsetProd
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (f : ι → E → ℝ) (s : Set E) (x : E) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (C : ℝ) (hC : 0 ≤ C) (u : Finset ι)
    (hDiff : ∀ i ∈ u, ContDiffOn ℝ 5 (f i) s)
    (hBound : ∀ i ∈ u, ∀ k ≤ 5, ‖iteratedFDerivWithin ℝ k (f i) s x‖ ≤ C) :
    ∀ k ≤ 5, ‖iteratedFDerivWithin ℝ k (fun z ↦ ∏ i ∈ u, f i z) s x‖ ≤
      C ^ u.card * (u.card : ℝ) ^ k := by
  induction u using Finset.induction_on with
  | empty =>
    intro k hk
    cases k with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ k => simp [iteratedFDerivWithin_succ_const]
  | @insert i u hi ih =>
    intro k hk
    have hD (j : ι) (hj : j ∈ u) : ContDiffOn ℝ 5 (f j) s :=
      hDiff j (Finset.mem_insert_of_mem hj)
    have hB (j : ι) (hj : j ∈ u) : ∀ l ≤ 5, ‖iteratedFDerivWithin ℝ l (f j) s x‖ ≤ C :=
      hBound j (Finset.mem_insert_of_mem hj)
    have hp := prescribedWeightedDerivativeProduct E (f i) (fun z ↦ ∏ j ∈ u, f j z)
      s x 5 C (C ^ u.card) 1 (u.card : ℝ) (hDiff i (Finset.mem_insert_self _ _))
      (contDiffOn_prod hD) hs hx hC (pow_nonneg hC _) (by norm_num) (by positivity)
      (fun l hl ↦ by simpa only [one_pow, mul_one] using hBound i (Finset.mem_insert_self _ _) l hl)
      (ih hD hB) k hk
    rw [show (fun z ↦ ∏ j ∈ insert i u, f j z) = (fun z ↦ f i z * ∏ j ∈ u, f j z) by
      funext z; rw [Finset.prod_insert hi]]
    rw [Finset.card_insert_of_notMem hi, pow_succ, Nat.cast_succ]
    simpa [mul_comm C, add_comm (1 : ℝ)] using hp

private theorem determinantDerivativeBound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → Matrix (Fin 4) (Fin 4) ℝ) (s : Set E) (x : E)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hSmooth : ∀ i j, ContDiffOn ℝ 5 (fun z ↦ M z i j) s)
    (hBounds : ∀ i j k, k ≤ 5 →
      ‖iteratedFDerivWithin ℝ k (fun z ↦ M z i j) s x‖ ≤ supplementDyadic 683)
    (k : ℕ) (hk : k ≤ 5) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ (M z).det) s x‖ < supplementDyadic 2800 := by
  let C := supplementDyadic 683
  let sign (σ : Equiv.Perm (Fin 4)) := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let term (σ : Equiv.Perm (Fin 4)) (z : E) := sign σ * ∏ i, M z (σ i) i
  have hsign (σ : Equiv.Perm (Fin 4)) : |sign σ| = 1 := by
    change |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1
    exact_mod_cast Equiv.Perm.sign_abs σ
  have hf (σ : Equiv.Perm (Fin 4)) :
      ContDiffOn ℝ 5 (fun z ↦ ∏ i, M z (σ i) i) s :=
    contDiffOn_prod fun i _ ↦ hSmooth (σ i) i
  have ht (σ : Equiv.Perm (Fin 4)) : ContDiffOn ℝ 5 (term σ) s :=
    contDiffOn_const.mul (hf σ)
  have hTerm (σ : Equiv.Perm (Fin 4)) :
      ‖iteratedFDerivWithin ℝ k (term σ) s x‖ ≤ C ^ 4 * (4 : ℝ) ^ k := by
    have hC : 0 ≤ C := (zpow_pos (by norm_num) _).le
    have hb := withinFinsetProd (fun i z ↦ M z (σ i) i) s x hs hx C hC Finset.univ
      (fun i _ ↦ hSmooth (σ i) i) (fun i _ j hj ↦ hBounds (σ i) i j hj)
    have hconst (j : ℕ) (hj : j ≤ 5) :
        ‖iteratedFDerivWithin ℝ j (fun _ : E ↦ sign σ) s x‖ ≤ 1 * (0 : ℝ) ^ j := by
      cases j with
      | zero => simp [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, hsign]
      | succ j => simp [iteratedFDerivWithin_succ_const]
    apply (prescribedWeightedDerivativeProduct E (fun _ ↦ sign σ)
      (fun z ↦ ∏ i, M z (σ i) i) s x 5 1 (C ^ 4) 0 4 contDiffOn_const (hf σ)
      hs hx (by norm_num) (pow_nonneg hC _) (by norm_num) (by norm_num)
      hconst (fun j hj ↦ by simpa using hb j hj) k hk).trans
    simp
  rw [show (fun z ↦ (M z).det) = (fun z ↦ ∑ σ, term σ z) by
    funext z
    rw [Matrix.det_apply']]
  rw [iteratedFDerivWithin_fun_sum_apply hs hx
    (fun σ _ ↦ ((ht σ).of_le (by exact_mod_cast hk)) x hx)]
  apply (norm_sum_le _ _).trans_lt
  apply (Finset.sum_le_sum (fun σ _ ↦ hTerm σ)).trans_lt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  rw [hcard]
  have hp : C ^ 4 = supplementDyadic 2732 := by
    dsimp only [C, supplementDyadic]
    rw [← zpow_natCast, ← zpow_mul]
    rfl
  rw [hp, ← mul_assoc]
  have hk₄ : (4 : ℝ) ^ k ≤ 1024 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk).trans (by norm_num)
  have hpos : 0 ≤ 24 * supplementDyadic 2732 := mul_nonneg (by norm_num) (zpow_pos (by norm_num) _).le
  apply (mul_le_mul_of_nonneg_left hk₄ hpos).trans_lt
  have hcap : (24 : ℝ) * supplementDyadic 2732 * 1024 ≤ supplementDyadic 2747 := by
    calc
      _ = 24576 * supplementDyadic 2732 := by ring
      _ ≤ supplementDyadic 15 * supplementDyadic 2732 :=
        mul_le_mul_of_nonneg_right (by norm_num [supplementDyadic]) (zpow_pos (by norm_num) _).le
      _ = _ := by
        unfold supplementDyadic
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
  exact hcap.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

theorem prescribedJointGramDeterminantDerivatives : PrescribedJointGramDeterminantDerivatives := by
  intro q hq w hw k hk
  let s := restartFourQInterval ×ˢ (Set.univ : Set (Fin 8 → ℝ))
  let z := (q, w)
  let M := prescribedJointGram
  have hu : UniqueDiffOn ℝ restartFourQInterval := by
    unfold restartFourQInterval
    exact uniqueDiffOn_Icc (by norm_num)
  have hs : UniqueDiffOn ℝ s := hu.prod uniqueDiffOn_univ
  have hz : z ∈ s := ⟨hq, trivial⟩
  have hsmooth (i j : Fin 4) (p : ℝ × (Fin 8 → ℝ)) (hp : p ∈ s) :
      ContDiffAt ℝ 5 (fun z ↦ M z i j) p :=
    prescribedJointMomentContDiffAt p.1 hp.1 p.2 (1 + i.val + j.val)
  have hbound (i j : Fin 4) (l : ℕ) (hl : l ≤ 5) :
      ‖iteratedFDerivWithin ℝ l (fun z ↦ M z i j) s z‖ ≤ supplementDyadic 683 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hsmooth i j z hz).of_le (by exact_mod_cast hl)) hz]
    exact (prescribedJointMomentDerivativeBounds q hq w hw (1 + i.val + j.val) (by omega) l hl).le
  have haux (F : (ℝ × (Fin 8 → ℝ)) → Matrix (Fin 4) (Fin 4) ℝ)
      (hF : ∀ i j p, p ∈ s → ContDiffAt ℝ 5 (fun z ↦ F z i j) p)
      (hB : ∀ i j l, l ≤ 5 →
        ‖iteratedFDerivWithin ℝ l (fun z ↦ F z i j) s z‖ ≤ supplementDyadic 683) :
      ‖iteratedFDeriv ℝ k (fun z ↦ (F z).det) z‖ < supplementDyadic 2800 := by
    have hFdet : ContDiffAt ℝ 5 (fun v ↦ (F v).det) z := by
      let term (σ : Equiv.Perm (Fin 4)) (x : ℝ × (Fin 8 → ℝ)) :=
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, F x (σ i) i
      have hprod (σ : Equiv.Perm (Fin 4)) (u : Finset (Fin 4)) :
          ContDiffAt ℝ 5 (fun x ↦ ∏ i ∈ u, F x (σ i) i) z := by
        induction u using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using
            (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (1 : ℝ)) z)
        | @insert i u hi ih =>
          simpa only [Finset.prod_insert hi, Pi.mul_apply] using (hF (σ i) i z hz).mul ih
      have hterm (σ : Equiv.Perm (Fin 4)) : ContDiffAt ℝ 5 (term σ) z :=
        contDiffAt_const.mul (hprod σ Finset.univ)
      have hsum (u : Finset (Equiv.Perm (Fin 4))) :
          ContDiffAt ℝ 5 (fun x ↦ ∑ σ ∈ u, term σ x) z := by
        induction u using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using
            (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (0 : ℝ)) z)
        | @insert σ u hσ ih =>
          simpa only [Finset.sum_insert hσ, Pi.add_apply] using (hterm σ).add ih
      rw [show (fun x ↦ (F x).det) = (fun x ↦ ∑ σ, term σ x) by
        funext x
        rw [Matrix.det_apply']]
      exact hsum Finset.univ
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hFdet.of_le (by exact_mod_cast hk)) hz]
    exact determinantDerivativeBound F s z hs hz (fun i j p hp ↦ (hF i j p hp).contDiffWithinAt) hB k hk
  refine ⟨haux M hsmooth hbound, ?_⟩
  intro a b
  simp only [Matrix.adjugate_apply]
  refine haux (fun t ↦ (M t).updateRow b (Pi.single a 1)) ?_ ?_
  · intro i j p hp
    by_cases h : i = b
    · have he : (fun t ↦ (M t).updateRow b (Pi.single a 1) i j) =
          (fun _ : ℝ × (Fin 8 → ℝ) ↦ (Pi.single a (1 : ℝ) : Fin 4 → ℝ) j) := by
        funext t
        simp [Matrix.updateRow_apply, h]
      rw [he]
      exact contDiffAt_const
    · simpa [Matrix.updateRow_apply, h] using hsmooth i j p hp
  · intro i j l hl
    by_cases h : i = b
    · cases l with
      | zero =>
        simp [Matrix.updateRow_apply, h, norm_iteratedFDerivWithin_zero, Real.norm_eq_abs,
          Pi.single_apply]
        split
        · simp only [abs_one]
          change (1 : ℝ) ≤ (2 : ℝ) ^ (683 : ℤ)
          rw [← zpow_zero (2 : ℝ)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        · have hpos : 0 < supplementDyadic 683 := by unfold supplementDyadic; positivity
          simpa only [abs_zero] using hpos.le
      | succ l =>
        simp [Matrix.updateRow_apply, h, iteratedFDerivWithin_succ_const]
        exact (zpow_pos (by norm_num) _).le
    · simpa [Matrix.updateRow_apply, h] using hbound i j l hl

end ForsytheCG