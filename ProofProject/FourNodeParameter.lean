module

public import ProofProject.FourNodeDrift

@[expose] public section


/-!
# The closed parameter region of a four-node limiting family
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign inequalities forced by nonnegative limiting weights in the four-node identities.
Using multiplication instead of division keeps the definition valid without
additional denominator hypotheses. -/
def fourNodeParameterRegion (lam : ι → ℝ) (S : Finset ι)
    (P : Polynomial ℝ) : Set ℝ :=
  {a | ∀ i ∈ S,
    0 ≤ (lam i - a) * Lagrange.nodalWeight S lam i * P.eval (lam i)}

theorem fourNodeParameterRegion_between
    {lam : ι → ℝ} {S : Finset ι} {P : Polynomial ℝ}
    {a b x : ℝ}
    (ha : a ∈ fourNodeParameterRegion lam S P)
    (hb : b ∈ fourNodeParameterRegion lam S P)
    (hx : x ∈ Set.uIcc a b) :
    x ∈ fourNodeParameterRegion lam S P := by
  intro i hi
  have hai := ha i hi
  have hbi := hb i hi
  rw [Set.mem_uIcc] at hx
  by_cases hd : 0 ≤ Lagrange.nodalWeight S lam i * P.eval (lam i)
  · rcases hx with hx | hx <;> nlinarith
  · have hd' : Lagrange.nodalWeight S lam i * P.eval (lam i) < 0 :=
      lt_of_not_ge hd
    rcases hx with hx | hx <;> nlinarith

theorem isClosed_fourNodeParameterRegion
    (lam : ι → ℝ) (S : Finset ι) (P : Polynomial ℝ) :
    IsClosed (fourNodeParameterRegion lam S P) := by
  rw [show fourNodeParameterRegion lam S P =
      ⋂ i ∈ S, {a : ℝ | 0 ≤
        (lam i - a) * Lagrange.nodalWeight S lam i * P.eval (lam i)} by
    ext a
    simp [fourNodeParameterRegion]]
  refine isClosed_biInter fun i _ ↦ ?_
  change IsClosed ((fun a : ℝ ↦
    (lam i - a) * Lagrange.nodalWeight S lam i * P.eval (lam i)) ⁻¹' Set.Ici 0)
  exact isClosed_Ici.preimage (by fun_prop)

/-- On the admissible parameter region, the nodal quartic has the fixed
orientation encoded by the product of the four Lagrange-factor values. -/
theorem fourNode_nodal_eval_mul_factorProduct_nonneg
    {lam : ι → ℝ} {S : Finset ι} (hS : S.card = 4)
    {P : Polynomial ℝ} {a : ℝ}
    (ha : a ∈ fourNodeParameterRegion lam S P) :
    0 ≤ (fourNodeNodal lam S).eval a *
      ∏ i ∈ S, (Lagrange.nodalWeight S lam i * P.eval (lam i)) := by
  have hprod : 0 ≤ ∏ i ∈ S,
      ((lam i - a) * Lagrange.nodalWeight S lam i * P.eval (lam i)) :=
    Finset.prod_nonneg fun i hi ↦ ha i hi
  calc
    0 ≤ ∏ i ∈ S,
        ((lam i - a) * Lagrange.nodalWeight S lam i * P.eval (lam i)) := hprod
    _ = (fourNodeNodal lam S).eval a *
        ∏ i ∈ S, (Lagrange.nodalWeight S lam i * P.eval (lam i)) := by
      have hsplit :
          (∏ i ∈ S,
              ((lam i - a) * Lagrange.nodalWeight S lam i * P.eval (lam i))) =
            (∏ i ∈ S, (lam i - a)) *
              ∏ i ∈ S, (Lagrange.nodalWeight S lam i * P.eval (lam i)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        ring
      rw [hsplit]
      congr 1
      calc
        (∏ i ∈ S, (lam i - a)) = ∏ i ∈ S, -(a - lam i) := by
          apply Finset.prod_congr rfl
          intro i _
          ring
        _ = (-1 : ℝ) ^ S.card * ∏ i ∈ S, (a - lam i) :=
          Finset.prod_neg _
        _ = (fourNodeNodal lam S).eval a := by
          rw [hS]
          norm_num [fourNodeNodal, Lagrange.eval_nodal]

theorem fourNodeAlpha_mem_parameterRegion
    {lam w : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hwout : ∀ i ∉ S, w i = 0)
    (hw : ∀ i, 0 ≤ w i)
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : 0 < twoMonicEnergy lam w)
    {P : Polynomial ℝ}
    (hsame : ∀ i ∈ S,
      0 < twoMonicEval lam w (lam i) * P.eval (lam i)) :
    fourNodeAlpha lam S w ∈ fourNodeParameterRegion lam S P := by
  intro i hi
  have hformula := fourNode_weight_times_orthogonal_eval
    hlam hS hwout hdet hH.ne' i hi
  have hright : 0 ≤
      w i * (twoMonicEval lam w (lam i) * P.eval (lam i)) :=
    mul_nonneg (hw i) (hsame i hi).le
  have hscaled : 0 ≤ twoMonicEnergy lam w *
      ((lam i - fourNodeAlpha lam S w) *
        Lagrange.nodalWeight S lam i * P.eval (lam i)) := by
    calc
      0 ≤ w i * (twoMonicEval lam w (lam i) * P.eval (lam i)) := hright
      _ = (w i * twoMonicEval lam w (lam i)) * P.eval (lam i) := by ring
      _ = twoMonicEnergy lam w *
          ((lam i - fourNodeAlpha lam S w) *
            Lagrange.nodalWeight S lam i * P.eval (lam i)) := by
        rw [hformula]
        ring
  exact nonneg_of_mul_nonneg_right hscaled hH

theorem fourNodeParameterRegion_congr_of_nodewise_same_sign
    {lam : ι → ℝ} {S : Finset ι} {P Q : Polynomial ℝ}
    (hsame : ∀ i ∈ S, 0 < P.eval (lam i) * Q.eval (lam i)) :
    fourNodeParameterRegion lam S P = fourNodeParameterRegion lam S Q := by
  ext a
  constructor <;> intro ha i hi
  · have h := ha i hi
    let base := (lam i - a) * Lagrange.nodalWeight S lam i
    change 0 ≤ base * P.eval (lam i) at h
    change 0 ≤ base * Q.eval (lam i)
    rcases mul_pos_iff.mp (hsame i hi) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hb : 0 ≤ base := nonneg_of_mul_nonneg_left h hp
      exact mul_nonneg hb hq.le
    · have hb : base ≤ 0 := nonpos_of_mul_nonneg_left h hp
      exact mul_nonneg_of_nonpos_of_nonpos hb hq.le
  · have h := ha i hi
    let base := (lam i - a) * Lagrange.nodalWeight S lam i
    change 0 ≤ base * Q.eval (lam i) at h
    change 0 ≤ base * P.eval (lam i)
    rcases mul_pos_iff.mp (hsame i hi) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hb : 0 ≤ base := nonneg_of_mul_nonneg_left h hq
      exact mul_nonneg hb hp.le
    · have hb : base ≤ 0 := nonpos_of_mul_nonneg_left h hq
      exact mul_nonneg_of_nonpos_of_nonpos hb hp.le

theorem fourNodeParameterRegion_bdd
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4) {p₁ p₀ : ℝ}
    (hnode : ∀ i ∈ S, twoStepLimitEval p₁ p₀ (lam i) ≠ 0) :
    BddBelow (fourNodeParameterRegion lam S
      (twoStepLimitPolynomial p₁ p₀)) ∧
    BddAbove (fourNodeParameterRegion lam S
      (twoStepLimitPolynomial p₁ p₀)) := by
  let d : ι → ℝ := fun i ↦
    Lagrange.nodalWeight S lam i * twoStepLimitEval p₁ p₀ (lam i)
  have hdne (i : ι) (hi : i ∈ S) : d i ≠ 0 := by
    exact mul_ne_zero (Lagrange.nodalWeight_ne_zero hlam.injOn hi) (hnode i hi)
  have hL0 : ∑ i ∈ S, Lagrange.nodalWeight S lam i = 0 := by
    simpa only [pow_zero, one_mul] using
      lagrange_four_moment_zero hlam.injOn hS (j := 0) (by omega)
  have hL1 : ∑ i ∈ S, lam i * Lagrange.nodalWeight S lam i = 0 := by
    simpa only [pow_one] using
      lagrange_four_moment_zero hlam.injOn hS (j := 1) (by omega)
  have hL2 : ∑ i ∈ S, lam i ^ 2 * Lagrange.nodalWeight S lam i = 0 :=
    lagrange_four_moment_zero hlam.injOn hS (j := 2) (by omega)
  have hdsum : ∑ i ∈ S, d i = 0 := by
    calc
      _ = (∑ i ∈ S, lam i ^ 2 * Lagrange.nodalWeight S lam i) +
          p₁ * (∑ i ∈ S, lam i * Lagrange.nodalWeight S lam i) +
          p₀ * (∑ i ∈ S, Lagrange.nodalWeight S lam i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [d, twoStepLimitPolynomial_eval, twoStepLimitEval]
        ring
      _ = 0 := by rw [hL0, hL1, hL2]; ring
  have hSnonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hS
    norm_num at hS
  have hexPos : ∃ i ∈ S, 0 < d i := by
    by_contra hnot
    push_neg at hnot
    have hallneg : ∀ i ∈ S, d i < 0 := by
      intro i hi
      exact lt_of_le_of_ne (hnot i hi) (hdne i hi)
    have hsumneg : ∑ i ∈ S, d i < 0 := by
      have hpos : 0 < ∑ i ∈ S, -d i :=
        Finset.sum_pos (fun i hi ↦ neg_pos.mpr (hallneg i hi)) hSnonempty
      rw [Finset.sum_neg_distrib] at hpos
      linarith
    linarith
  have hexNeg : ∃ i ∈ S, d i < 0 := by
    by_contra hnot
    push_neg at hnot
    have hallpos : ∀ i ∈ S, 0 < d i := by
      intro i hi
      exact lt_of_le_of_ne (hnot i hi) (hdne i hi).symm
    have hsumpos : 0 < ∑ i ∈ S, d i :=
      Finset.sum_pos hallpos hSnonempty
    linarith
  obtain ⟨ipos, hipos, hdpos⟩ := hexPos
  obtain ⟨ineg, hineg, hdneg⟩ := hexNeg
  constructor
  · refine ⟨lam ineg, fun a ha ↦ ?_⟩
    have hai := ha ineg hineg
    have hai' : 0 ≤ (lam ineg - a) * d ineg := by
      simpa [d, twoStepLimitPolynomial_eval, mul_assoc] using hai
    nlinarith
  · refine ⟨lam ipos, fun a ha ↦ ?_⟩
    have hai := ha ipos hipos
    have hai' : 0 ≤ (lam ipos - a) * d ipos := by
      simpa [d, twoStepLimitPolynomial_eval, mul_assoc] using hai
    nlinarith

/-- A quadratic complementary factor cannot vanish at a parameter satisfying
the four nonnegative-family inequalities. The proof is the short Lagrange
argument hidden in the sign-change discussion after the four-node identities. -/
theorem fourNode_other_factor_ne_zero_on_parameterRegion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {P : Polynomial ℝ} {q₁ q₀ h a : ℝ}
    (hh : 0 < h)
    (hprod : ∀ i ∈ S,
      P.eval (lam i) * twoStepLimitEval q₁ q₀ (lam i) = h)
    (ha : a ∈ fourNodeParameterRegion lam S P) :
    twoStepLimitEval q₁ q₀ a ≠ 0 := by
  intro hQa
  have hnode_ne (i : ι) (hi : i ∈ S) : lam i ≠ a := by
    intro hia
    have hp := hprod i hi
    rw [hia, hQa, mul_zero] at hp
    linarith
  have hQfactor (t : ℝ) :
      twoStepLimitEval q₁ q₀ t = (t - a) * (t + q₁ + a) := by
    dsimp [twoStepLimitEval] at hQa ⊢
    nlinarith
  have hterm_pos (i : ι) (hi : i ∈ S) :
      0 < (lam i + q₁ + a) * Lagrange.nodalWeight S lam i := by
    let base := (lam i - a) * Lagrange.nodalWeight S lam i
    let p := P.eval (lam i)
    let q := twoStepLimitEval q₁ q₀ (lam i)
    have hpq : 0 < p * q := by simpa [p, q, hprod i hi] using hh
    have hpne : p ≠ 0 := by
      intro hpzero
      rw [hpzero, zero_mul] at hpq
      exact (lt_irrefl 0) hpq
    have hbase_ne : base ≠ 0 := by
      dsimp [base]
      exact mul_ne_zero (sub_ne_zero.mpr (hnode_ne i hi))
        (Lagrange.nodalWeight_ne_zero hlam.injOn hi)
    have hbasep : 0 < base * p := by
      have hnonneg := ha i hi
      change 0 ≤ base * p at hnonneg
      exact lt_of_le_of_ne hnonneg (mul_ne_zero hbase_ne hpne).symm
    have hbaseq : 0 < base * q := by
      rcases mul_pos_iff.mp hbasep with ⟨hb, hp⟩ | ⟨hb, hp⟩
      · rcases mul_pos_iff.mp hpq with ⟨_, hq⟩ | ⟨hp', _⟩
        · exact mul_pos hb hq
        · exfalso; linarith
      · rcases mul_pos_iff.mp hpq with ⟨hp', _⟩ | ⟨_, hq⟩
        · exfalso; linarith
        · exact mul_pos_of_neg_of_neg hb hq
    have hrewritten :
        base * q = (lam i - a) ^ 2 *
          ((lam i + q₁ + a) * Lagrange.nodalWeight S lam i) := by
      dsimp [base, q]
      rw [hQfactor]
      ring
    rw [hrewritten] at hbaseq
    have hsquare : 0 ≤ (lam i - a) ^ 2 := sq_nonneg _
    exact pos_of_mul_pos_right hbaseq hsquare
  have hsum_pos :
      0 < ∑ i ∈ S, (lam i + q₁ + a) * Lagrange.nodalWeight S lam i := by
    apply Finset.sum_pos
    · exact hterm_pos
    · rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty] at hS
      norm_num at hS
  have hL0 : ∑ i ∈ S, Lagrange.nodalWeight S lam i = 0 := by
    simpa only [pow_zero, one_mul] using
      lagrange_four_moment_zero hlam.injOn hS (j := 0) (by omega)
  have hL1 : ∑ i ∈ S, lam i * Lagrange.nodalWeight S lam i = 0 := by
    simpa only [pow_one] using
      lagrange_four_moment_zero hlam.injOn hS (j := 1) (by omega)
  have hsum_zero :
      (∑ i ∈ S, (lam i + q₁ + a) * Lagrange.nodalWeight S lam i) = 0 := by
    calc
      _ = (∑ i ∈ S, lam i * Lagrange.nodalWeight S lam i) +
          (q₁ + a) * (∑ i ∈ S, Lagrange.nodalWeight S lam i) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hL0, hL1]; ring
  linarith

theorem fourNode_other_factor_same_sign_on_parameterRegion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {P : Polynomial ℝ} {q₁ q₀ h a b : ℝ}
    (hh : 0 < h)
    (hprod : ∀ i ∈ S,
      P.eval (lam i) * twoStepLimitEval q₁ q₀ (lam i) = h)
    (ha : a ∈ fourNodeParameterRegion lam S P)
    (hb : b ∈ fourNodeParameterRegion lam S P) :
    0 < twoStepLimitEval q₁ q₀ a * twoStepLimitEval q₁ q₀ b := by
  have hane := fourNode_other_factor_ne_zero_on_parameterRegion
    hlam hS hh hprod ha
  have hbne := fourNode_other_factor_ne_zero_on_parameterRegion
    hlam hS hh hprod hb
  by_contra hnot
  have hnonpos :
      twoStepLimitEval q₁ q₀ a * twoStepLimitEval q₁ q₀ b ≤ 0 :=
    le_of_not_gt hnot
  have hzeroMem : 0 ∈ Set.uIcc
      (twoStepLimitEval q₁ q₀ a) (twoStepLimitEval q₁ q₀ b) := by
    rw [Set.mem_uIcc]
    rcases mul_nonpos_iff.mp hnonpos with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
    · exact Or.inr ⟨hb0, ha0⟩
    · exact Or.inl ⟨ha0, hb0⟩
  obtain ⟨x, hx, hxzero⟩ := (Set.mem_image _ _ _).mp
    (intermediate_value_uIcc
      (f := fun t ↦ twoStepLimitEval q₁ q₀ t)
      (by unfold twoStepLimitEval; fun_prop) hzeroMem)
  have hxregion := fourNodeParameterRegion_between ha hb hx
  have hxne := fourNode_other_factor_ne_zero_on_parameterRegion
    hlam hS hh hprod hxregion
  apply hxne
  exact hxzero

end

end ProofProject
