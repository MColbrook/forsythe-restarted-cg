module

public import RestartedCG.QuarticExampleGramInverseStatement
public import ProofProject.RestartFourPhaseCoordinateJacobian

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open ProofProject Polynomial

private theorem coeff_mul_linear_le (p : ℝ[X]) (a b B : ℝ)
    (ha : |a| ≤ 10) (hb : |b| ≤ 1) (hB : 0 ≤ B)
    (hp : ∀ n, |p.coeff n| ≤ B) (n : ℕ) :
    |((C b * (X - C a)) * p).coeff n| ≤ 11 * B := by
  have h := mul_le_mul ha (hp n) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)
  rw [mul_assoc, coeff_C_mul, abs_mul]
  have haux : |(((X - C a) * p).coeff n)| ≤ 11 * B := by
    rw [sub_mul, coeff_sub, coeff_C_mul]
    calc
      _ ≤ |(X * p).coeff n| + |a * p.coeff n| := abs_sub _ _
      _ ≤ B + 10 * B := by
        rw [abs_mul]
        apply add_le_add _ h
        cases n with
        | zero => simpa only [coeff_X_mul_zero, abs_zero] using hB
        | succ n => simpa only [coeff_X_mul] using hp n
      _ = _ := by ring
  simpa only [one_mul] using mul_le_mul hb haux (abs_nonneg _) zero_le_one

private theorem cardinalCoeffBound (x : Fin 4 → ℝ)
    (hx : ∀ j, |x j| ≤ 10) (hsep : ∀ i j, i ≠ j → 1 < |x i - x j|)
    (i : Fin 4) (s : Finset (Fin 4)) (hi : i ∉ s) :
    ∀ n, |(∏ j ∈ s, Lagrange.basisDivisor (x i) (x j)).coeff n| ≤ 11 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    intro n
    cases n <;> norm_num [coeff_one]
  | @insert a s hs ih =>
    intro n
    rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, pow_succ']
    have hai : i ≠ a := fun he ↦ hi (by simp [he])
    have hxi := hsep i a hai
    have hb : |(x i - x a)⁻¹| ≤ 1 := by
      rw [abs_inv, inv_le_one₀ (zero_lt_one.trans hxi)]
      exact hxi.le
    exact coeff_mul_linear_le _ _ _ _ (hx a) hb (by positivity)
      (ih (fun his ↦ hi (Finset.mem_insert_of_mem his))) n

theorem prescribedCubicSamplingBound : PrescribedCubicSamplingBound := by
  intro x hx hsep p hp
  let values (i : Fin 4) := p.eval (x i)
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin 4)) := by
    intro i _ j _ hij
    by_contra! hn
    have h := hsep i j hn
    rw [hij, sub_self, abs_zero] at h
    norm_num at h
  have hdeg : p.degree < ((Finset.univ : Finset (Fin 4)).card : WithBot ℕ) := by
    apply p.degree_le_natDegree.trans_lt
    exact_mod_cast (show p.natDegree < (Finset.univ : Finset (Fin 4)).card by simpa using (show p.natDegree < 4 by omega))
  have heq : p = Lagrange.interpolate Finset.univ x values :=
    Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg (fun _ _ ↦ rfl)
  have hcard (j : Fin 4) (n : ℕ) :
      |(Lagrange.basis Finset.univ x j).coeff n| ≤ 1331 := by
    have h := cardinalCoeffBound x hx hsep j (Finset.univ.erase j) (by simp) n
    simpa [Lagrange.basis, show (11 : ℝ) ^ (3 : ℕ) = 1331 by norm_num] using h
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have heq' := congrArg (fun f : ℝ[X] ↦ f.coeff (i : ℕ)) heq
  rw [Lagrange.interpolate_apply] at heq'
  simp only [Polynomial.finsetSum_coeff, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at heq'
  rw [heq']
  calc
    _ ≤ ∑ j : Fin 4, |values j * (Lagrange.basis Finset.univ x j).coeff i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, ‖values‖ * 1331 := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm values j)
        (hcard j i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem prescribedRawGramInverse : PrescribedRawGramInverse := by
  intro nodes w hn hw select hsw hsep
  let Γ := prescribedRawGram nodes w
  let A := supplementDyadic (-21)
  have hA : 0 < A := zpow_pos (by norm_num) _
  have hbound (c : Fin 4 → ℝ) : ‖c‖ ≤ supplementDyadic 50 * ‖Γ.mulVec c‖ := by
    let p := restartFourLowerVariationPolynomial c
    let x (i : Fin 4) := nodes (select i)
    let E := ∑ i : Fin 8, w i * nodes i * (p.eval (nodes i)) ^ 2
    have hnn (i : Fin 8) : 0 ≤ w i * nodes i * (p.eval (nodes i)) ^ 2 :=
      mul_nonneg (mul_nonneg (hw i) (zero_le_one.trans (hn i).1.le)) (sq_nonneg _)
    have hE : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ hnn i
    have hterm (i : Fin 4) : A * (p.eval (x i)) ^ 2 ≤ E := by
      calc
        _ ≤ (w (select i) * nodes (select i)) * (p.eval (x i)) ^ 2 :=
          mul_le_mul_of_nonneg_right ((hsw i).trans (by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (hn (select i)).1.le (hw (select i)))) (sq_nonneg _)
        _ ≤ _ := Finset.single_le_sum (f := fun j ↦ w j * nodes j * (p.eval (nodes j)) ^ 2)
          (fun j _ ↦ hnn j) (Finset.mem_univ (select i))
    have hevalN : ‖fun i : Fin 4 ↦ p.eval (x i)‖ ≤ Real.sqrt (E / A) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs (p.eval (x i))]
      apply Real.sqrt_le_sqrt
      apply (le_div_iff₀ hA).mpr
      simpa only [mul_comm] using hterm i
    have hpN := (prescribedCubicSamplingBound x
      (fun i ↦ by rw [abs_of_pos (zero_lt_one.trans (hn (select i)).1)]; exact (hn (select i)).2.le)
      hsep p (restartFourLowerVariationPolynomial_natDegree_le_three c)).trans
        (mul_le_mul_of_nonneg_left hevalN (by norm_num))
    have hcp : (fun i : Fin 4 ↦ p.coeff i) = c := by
      funext i
      exact restartFourLowerVariationPolynomial_coeff_fin c i
    rw [hcp] at hpN
    have hdot : E = ∑ r : Fin 4, c r * (Γ.mulVec c) r := by
      symm
      simp only [Γ, prescribedRawGram, finiteMomentGram_mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have heq := restartFourLowerVariationPolynomial_eval c (nodes i)
      simp only [p, heq, lowerPolynomialEval, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hd : E ≤ 4 * ‖c‖ * ‖Γ.mulVec c‖ := by
      rw [hdot]
      calc
        _ ≤ ∑ r : Fin 4, |c r * (Γ.mulVec c) r| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ _r : Fin 4, ‖c‖ * ‖Γ.mulVec c‖ := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c r)
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Γ.mulVec c) r)
            (abs_nonneg _) (norm_nonneg _)
        _ = _ := by simp; ring
    by_cases hc : c = 0
    · simp [hc]
    have hcN : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hpN₂ := pow_le_pow_left₀ (norm_nonneg _) hpN 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hE hA.le)] at hpN₂
    apply (mul_le_mul_iff_right₀ hcN).mp
    calc
      _ = ‖c‖ ^ 2 := by ring
      _ ≤ (5324 : ℝ) ^ 2 * (E / A) := hpN₂
      _ ≤ (5324 : ℝ) ^ 2 * ((4 * ‖c‖ * ‖Γ.mulVec c‖) / A) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hA.le) (sq_nonneg _)
      _ = (4 * (5324 : ℝ) ^ 2 / A) * ‖Γ.mulVec c‖ * ‖c‖ := by ring
      _ ≤ _ := by
        rw [mul_comm ‖c‖ (supplementDyadic 50 * ‖Γ.mulVec c‖)]
        apply mul_le_mul_of_nonneg_right _ hcN.le
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        norm_num [A, supplementDyadic]
  have hinj : Function.Injective Γ.toLin' := by
    intro x y hxy
    have heq : Γ.mulVec (x - y) = 0 := by
      change Γ.toLin' (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hz := hbound (x - y)
    simp only [heq, norm_zero, mul_zero, norm_le_zero_iff] at hz
    exact sub_eq_zero.mp hz
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Γ.toLin') rfl).mp hinj
  refine ⟨hbound, ?_⟩
  intro b
  obtain ⟨c, hc⟩ := hsurj b
  change Γ.mulVec c = b at hc
  exact ⟨c, hc, fun d hd ↦ hinj (hd.trans hc.symm)⟩

end ForsytheCG