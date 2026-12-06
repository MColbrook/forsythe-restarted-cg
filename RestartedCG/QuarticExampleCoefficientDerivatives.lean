module

public import RestartedCG.QuarticExampleCoefficientDerivativesStatement
public import RestartedCG.QuarticExampleDeterminantDerivatives
public import RestartedCG.QuarticExampleLocalDerivativeCalculus

@[expose] public section


open scoped BigOperators ContDiff Classical

namespace ForsytheCG

open ProofProject

private theorem matrixDetContDiffAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (M : E → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j, ContDiffAt ℝ 5 (fun t ↦ M t i j) x) :
    ContDiffAt ℝ 5 (fun t ↦ (M t).det) x := by
  let term (σ : Equiv.Perm (Fin 4)) (z : E) :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M z (σ i) i
  have hprod (σ : Equiv.Perm (Fin 4)) (u : Finset (Fin 4)) :
      ContDiffAt ℝ 5 (fun z ↦ ∏ i ∈ u, M z (σ i) i) x := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (1 : ℝ)) x)
    | @insert i u hi ih =>
      simpa only [Finset.prod_insert hi, Pi.mul_apply] using (hM (σ i) i).mul ih
  have hterm (σ : Equiv.Perm (Fin 4)) : ContDiffAt ℝ 5 (term σ) x :=
    contDiffAt_const.mul (hprod σ Finset.univ)
  have hsum (u : Finset (Equiv.Perm (Fin 4))) :
      ContDiffAt ℝ 5 (fun z ↦ ∑ σ ∈ u, term σ z) x := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (0 : ℝ)) x)
    | @insert σ u hσ ih =>
      simpa only [Finset.sum_insert hσ, Pi.add_apply] using (hterm σ).add ih
  rw [show (fun z ↦ (M z).det) = (fun z ↦ ∑ σ, term σ z) by
    funext z
    rw [Matrix.det_apply']]
  exact hsum Finset.univ

theorem prescribedJointCoefficientDerivativeBounds : PrescribedJointCoefficientDerivativeBounds := by
  intro q hq w hw hdet i k hk
  let x := (q, w)
  let M := prescribedJointGram
  let f := fun z ↦ (M z).det
  let A (j : Fin 4) := fun z ↦ (M z).adjugate i j
  let m (j : Fin 4) := fun z ↦ -prescribedJointMoment j.val z
  let term (j : Fin 4) (z : ℝ × (Fin 8 → ℝ)) := A j z * m j z
  let sum := fun z ↦ ∑ j, term j z
  let D := supplementDyadic 2800
  have hD : 0 ≤ D := (zpow_pos (by norm_num) _).le
  have hEntries (j l : Fin 4) : ContDiffAt ℝ 5 (fun z ↦ M z j l) x :=
    prescribedJointMomentContDiffAt q hq w (1 + j.val + l.val)
  have hDetSmooth : ContDiffAt ℝ 5 f x := matrixDetContDiffAt M hEntries
  have hAdjSmooth (j : Fin 4) : ContDiffAt ℝ 5 (A j) x := by
    simp only [A, Matrix.adjugate_apply]
    apply matrixDetContDiffAt
    intro a b
    by_cases ha : a = j
    · simpa [Matrix.updateRow_apply, ha] using (contDiffAt_const :
        ContDiffAt ℝ 5 (fun _ : ℝ × (Fin 8 → ℝ) ↦ (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b) x)
    · simpa [Matrix.updateRow_apply, ha] using hEntries a b
  have hMSmooth (j : Fin 4) : ContDiffAt ℝ 5 (m j) x :=
    (prescribedJointMomentContDiffAt q hq w j.val).neg
  have hTermSmooth (j : Fin 4) : ContDiffAt ℝ 5 (term j) x :=
    (hAdjSmooth j).mul (hMSmooth j)
  have hSumSmooth (s : Finset (Fin 4)) : ContDiffAt ℝ 5 (fun z ↦ ∑ j ∈ s, term j z) x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (0 : ℝ)) x)
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj, Pi.add_apply] using (hTermSmooth j).add ih
  have hDetBound (l : ℕ) (hl : l ≤ 5) : ‖iteratedFDeriv ℝ l f x‖ ≤ D :=
    (prescribedJointGramDeterminantDerivatives q hq w hw l hl).1.le
  have hReciprocal :=
    prescribedLocalReciprocalComposition _ f x hDetSmooth hdet hDetBound
  have hReciprocalSmooth : ContDiffAt ℝ 5 (fun z ↦ 1 / f z) x := by
    have hn : f x ≠ 0 := abs_pos.mp ((zpow_pos (by norm_num) _).trans hdet)
    exact contDiffAt_const.div hDetSmooth hn
  have hA (j : Fin 4) (l : ℕ) (hl : l ≤ 5) :
      ‖iteratedFDeriv ℝ l (A j) x‖ ≤ D * (1 : ℝ) ^ l := by
    simpa only [one_pow, mul_one] using
      ((prescribedJointGramDeterminantDerivatives q hq w hw l hl).2 i j).le
  have hM (j : Fin 4) (l : ℕ) (hl : l ≤ 5) :
      ‖iteratedFDeriv ℝ l (m j) x‖ ≤ supplementDyadic 683 * (1 : ℝ) ^ l := by
    rw [show m j = -(prescribedJointMoment j.val) by rfl, iteratedFDeriv_neg, Pi.neg_apply, norm_neg, one_pow, mul_one]
    exact (prescribedJointMomentDerivativeBounds q hq w hw j.val (by omega) l hl).le
  have hTerm (j : Fin 4) (l : ℕ) (hl : l ≤ 5) :
      ‖iteratedFDeriv ℝ l (term j) x‖ ≤ supplementDyadic 3488 := by
    apply (prescribedLocalWeightedDerivativeProduct _ (A j) (m j) x 5 D (supplementDyadic 683)
      1 1 (hAdjSmooth j) (hMSmooth j) hD (zpow_pos (by norm_num) _).le
      (by norm_num) (by norm_num) (hA j) (hM j) l hl).trans
    have h₂ : ((1 : ℝ) + 1) ^ l ≤ 32 := (pow_le_pow_right₀ (by norm_num) hl).trans (by norm_num)
    apply (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hD (zpow_pos (by norm_num) _).le)).trans
    dsimp only [D, supplementDyadic]
    rw [show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  have hSum (l : ℕ) (hl : l ≤ 5) :
      ‖iteratedFDeriv ℝ l sum x‖ ≤ supplementDyadic 3490 * (1 : ℝ) ^ l := by
    simp only [one_pow, mul_one, sum]
    rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ (hTermSmooth j).of_le (by exact_mod_cast hl))]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun j _ ↦ hTerm j l hl)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    unfold supplementDyadic
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  change ‖iteratedFDeriv ℝ k (fun z ↦ (1 / f z) * sum z) x‖ < _
  apply (prescribedLocalWeightedDerivativeProduct _ (fun z ↦ 1 / f z) sum x 5
    (supplementDyadic 1269) (supplementDyadic 3490) D 1
    hReciprocalSmooth (hSumSmooth Finset.univ) (zpow_pos (by norm_num) _).le
    (zpow_pos (by norm_num) _).le hD (by norm_num) hReciprocal hSum k hk).trans_lt
  have h1 : 1 ≤ D := by
    dsimp only [D, supplementDyadic]
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hDsum : D + 1 ≤ supplementDyadic 2801 := by
    have heq : D + D = supplementDyadic 2801 := by
      rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
      dsimp only [D, supplementDyadic]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rfl
    exact (add_le_add (le_refl D) h1).trans_eq heq
  have hDpow : (D + 1) ^ k ≤ supplementDyadic 14005 := by
    apply (pow_le_pow_left₀ (by positivity) hDsum k).trans
    apply (pow_le_pow_right₀ (h1.trans ((le_add_of_nonneg_right zero_le_one).trans hDsum)) hk).trans
    unfold supplementDyadic
    rw [← zpow_natCast, ← zpow_mul]
    exact le_rfl
  apply (mul_le_mul_of_nonneg_left hDpow
    (mul_nonneg (zpow_pos (by norm_num) _).le (zpow_pos (by norm_num) _).le)).trans_lt
  unfold supplementDyadic
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

theorem prescribedJointCoefficientContDiffAt (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hn : (prescribedJointGram (q, w)).det ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ 5 (prescribedJointCoefficient i) (q, w) := by
  let x := (q, w)
  let M := prescribedJointGram
  have hEntries (a b : Fin 4) : ContDiffAt ℝ 5 (fun z ↦ M z a b) x :=
    prescribedJointMomentContDiffAt q hq w (1 + a.val + b.val)
  have hRecip : ContDiffAt ℝ 5 (fun z ↦ 1 / (M z).det) x :=
    contDiffAt_const.div (matrixDetContDiffAt M hEntries) hn
  have hTerm (j : Fin 4) : ContDiffAt ℝ 5
      (fun z ↦ (M z).adjugate i j * (-prescribedJointMoment j.val z)) x := by
    apply ContDiffAt.mul
    · simp only [Matrix.adjugate_apply]
      apply matrixDetContDiffAt
      intro a b
      by_cases ha : a = j
      · simpa [Matrix.updateRow_apply, ha] using (contDiffAt_const :
          ContDiffAt ℝ 5 (fun _ : ℝ × (Fin 8 → ℝ) ↦ (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b) x)
      · simpa [Matrix.updateRow_apply, ha] using hEntries a b
    · exact (prescribedJointMomentContDiffAt q hq w j.val).neg
  have hsum (s : Finset (Fin 4)) : ContDiffAt ℝ 5
      (fun z ↦ ∑ j ∈ s, (M z).adjugate i j * (-prescribedJointMoment j.val z)) x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (0 : ℝ)) x)
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj, Pi.add_apply] using (hTerm j).add ih
  exact hRecip.mul (hsum Finset.univ)

end ForsytheCG