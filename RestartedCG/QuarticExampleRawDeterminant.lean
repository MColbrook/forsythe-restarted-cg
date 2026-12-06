module

public import RestartedCG.QuarticExampleRawDeterminantStatement
public import RestartedCG.QuarticExampleGramPerturbation

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

private theorem determinantAbsoluteBound (M : Matrix (Fin 4) (Fin 4) ℝ) (R : ℝ)
    (hR : 0 ≤ R) (h : ∀ i j, |M i j| ≤ R) : |M.det| ≤ 24 * R ^ 4 := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin 4), R ^ 4 := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      have hp := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin 4 ↦ |M (σ i) i|)
        (g := fun _ ↦ R) (fun i _ ↦ abs_nonneg _) (fun i _ ↦ h (σ i) i)
      simpa using hp
    _ = _ := by norm_num [Fintype.card_perm, Nat.factorial]

theorem prescribedDeterminantLowerFromInverse (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hinv : ∀ c : Fin 4 → ℝ, ‖c‖ ≤ supplementDyadic 51 * ‖M.mulVec c‖)
    (hs : Function.Surjective M.mulVec) : supplementDyadic (-209) < |M.det| := by
  let e (j : Fin 4) : Fin 4 → ℝ := Pi.single j 1
  choose v hv using hs
  let inv : Matrix (Fin 4) (Fin 4) ℝ := fun i j ↦ v (e j) i
  have hUnit (j : Fin 4) : ‖e j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    by_cases hi : i = j
    · subst i
      simp [e]
    · simp [e, Pi.single_eq_of_ne hi]
  have hInvEntry (i j : Fin 4) : |inv i j| ≤ supplementDyadic 51 := by
    calc
      _ ≤ ‖v (e j)‖ := by
        simpa only [inv, Real.norm_eq_abs] using norm_le_pi_norm (v (e j)) i
      _ ≤ supplementDyadic 51 * ‖e j‖ := by simpa only [hv] using hinv (v (e j))
      _ ≤ _ := by
        have hD : 0 ≤ supplementDyadic 51 := (zpow_pos (by norm_num) _).le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hUnit j) hD
  have hmul : M * inv = 1 := by
    ext i j
    have hh := congrFun (hv (e j)) i
    change (∑ k : Fin 4, M i k * v (e j) k) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    simpa [Matrix.mulVec, dotProduct, e, Matrix.one_apply, Pi.single_apply, eq_comm] using hh
  have hdet : M.det * inv.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdetAbs : |M.det| * |inv.det| = 1 := by rw [← abs_mul, hdet, abs_one]
  have hsmall : |inv.det| < supplementDyadic 209 := by
    apply (determinantAbsoluteBound inv _ (zpow_pos (by norm_num) _).le hInvEntry).trans_lt
    norm_num [supplementDyadic]
  by_contra! hb
  have hn : |M.det| ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdetAbs
    norm_num at hdetAbs
  have ha : 0 < |M.det| := lt_of_le_of_ne (abs_nonneg _) hn.symm
  have hh := (mul_lt_mul_of_pos_left hsmall ha).trans_le
    (mul_le_mul_of_nonneg_right hb (zpow_pos (by norm_num) _).le)
  rw [hdetAbs] at hh
  norm_num [supplementDyadic] at hh

theorem prescribedRawGramDeterminant : PrescribedRawGramDeterminant := by
  intro d hd q hq nodes hn hboxes a ζ E ha hraw
  have H := prescribedRawChartGramInverse d hd q hq nodes hn hboxes a ζ E ha hraw
  exact prescribedDeterminantLowerFromInverse _ H.1 (fun b ↦ (H.2 b).exists)

end ForsytheCG