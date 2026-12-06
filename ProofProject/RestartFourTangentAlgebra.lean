module

public import ProofProject.RestartFourAlgebraicDataBase

@[expose] public section


/-!
# Exact polynomial algebra for restart-four tangent forcing

This module follows. Polynomial division is used only by
monic polynomials; all divisibility claims are proved in Lean from vanishing
at the displayed point.
-/

namespace ProofProject

noncomputable section

open Polynomial

theorem monicQuadratic_secondDividedDifference
    {A : Polynomial ℝ} (hA : IsMonicOfDegree A 2)
    {a t x : ℝ} (hta : t ≠ a) (hxa : x ≠ a) :
    (A.eval t - A.eval a) / (t - a) -
        (A.eval x - A.eval a) / (x - a) = t - x := by
  obtain ⟨r, hr, hrdeg⟩ := hA.exists_natDegree_lt (by omega)
  have hrdeg' : r.natDegree ≤ 1 := by omega
  rw [hr, eq_X_add_C_of_natDegree_le_one hrdeg']
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  field_simp [hta, hxa]
  ring

theorem restartFourTangentScalarCancellation
    {C a t x pa qa pt qt px qx Da Dx
      apa apt apx aqa aqt aqx : ℝ}
    (hC : C ≠ 0) (hpa : pa ≠ 0) (hqa : qa ≠ 0)
    (hpt : pt ≠ 0) (hpx : px ≠ 0)
    (hta : t ≠ a) (hxa : x ≠ a) (htx : t ≠ x)
    (hcore : pt * qt = C) (hext : px * qx = -C)
    (hAP : (apt - apa) / (t - a) - (apx - apa) / (x - a) = t - x)
    (hAQ : (aqt - aqa) / (t - a) - (aqx - aqa) / (x - a) = t - x) :
    let upt := pt * (Da / pa + apt - apa) / (C * (t - a))
    let uqt := qt * (Da / qa + aqt - aqa) / (C * (t - a))
    let upx := (px * (Da / pa + apx - apa) - Dx) / (C * (x - a))
    let uqx := (qx * (Da / qa + aqx - aqa) - Dx) / (C * (x - a))
    let kp := (upt * px - upx * pt) / (x - t)
    let kq := (uqt * qx - uqx * qt) / (x - t)
    let normal := 4 * px / (x - a) * (px / pa - qx / qa)
    let ell := -Da / (t - a)
    (-4 * px * kp) * qt + pt * (4 * px * kq) -
        4 * (px ^ 2 + C) - normal * ell = 0 := by
  dsimp
  have hqt : qt = C / pt := (eq_div_iff hpt).2 (by nlinarith [hcore])
  have hqx : qx = -C / px := (eq_div_iff hpx).2 (by nlinarith [hext])
  rw [hqt, hqx]
  have hreduce :
      (-4 * px *
          ((pt * (Da / pa + apt - apa) / (C * (t - a))) * px -
            ((px * (Da / pa + apx - apa) - Dx) / (C * (x - a))) * pt) /
            (x - t)) * (C / pt) +
        pt * (4 * px *
          (((C / pt) * (Da / qa + aqt - aqa) / (C * (t - a))) *
              (-C / px) -
            ((((-C / px) * (Da / qa + aqx - aqa) - Dx) /
                (C * (x - a))) * (C / pt))) /
            (x - t)) -
        4 * (px ^ 2 + C) -
        (4 * px / (x - a) * (px / pa - (-C / px) / qa)) *
          (-Da / (t - a)) =
      4 * px ^ 2 / (t - x) *
          ((apt - apa) / (t - a) - (apx - apa) / (x - a)) +
        4 * C / (t - x) *
          ((aqt - aqa) / (t - a) - (aqx - aqa) / (x - a)) -
        4 * (px ^ 2 + C) := by
    field_simp [hC, hpa, hqa, hpt, hpx, hta, hxa, htx]
    ring
  calc
    _ = 4 * px ^ 2 / (t - x) *
          ((apt - apa) / (t - a) - (apx - apa) / (x - a)) +
        4 * C / (t - x) *
          ((aqt - aqa) / (t - a) - (aqx - aqa) / (x - a)) -
        4 * (px ^ 2 + C) := by
      convert hreduce using 1 <;> ring
    _ = 0 := by
      rw [hAP, hAQ]
      field_simp [htx]
      ring

theorem restartFourDelta_isMonicOfDegree
    (d : RestartFourAlgebraicData) (q : ℝ) :
    IsMonicOfDegree (restartFourDelta d q) 6 := by
  exact isMonicOfDegree_finprod_X_sub_C 6 (restartFourCoreRoot d q)

theorem restartFourDataOf_coreRoot_ne_alpha
    {alpha amplitude tangent qStar omegaStar} {q a : ℝ}
    (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (i : Fin 6) :
    restartFourCoreRoot
        (restartFourDataOf alpha amplitude tangent qStar omegaStar) q i ≠ a := by
  have hi :=
    (restartFourMinusRootBranch_spec hq (restartFourCoreIndex i)).1
  fin_cases i
  · change (-4093343349462829 / 1073741824000000 : ℝ) <
        restartFourMinusRootBranch q 0 ∧
        restartFourMinusRootBranch q 0 <
          (-1023335837365707 / 268435456000000 : ℝ) at hi
    change restartFourMinusRootBranch q 0 ≠ a
    norm_num [restartFourAlphaInterval] at hi ha ⊢
    linarith
  · change (-312697324200309 / 134217728000000 : ℝ) <
        restartFourMinusRootBranch q 1 ∧
        restartFourMinusRootBranch q 1 <
          (-1250789296801233 / 536870912000000 : ℝ) at hi
    change restartFourMinusRootBranch q 1 ≠ a
    norm_num [restartFourAlphaInterval] at hi ha ⊢
    linarith
  · change (-182245351494021 / 536870912000000 : ℝ) <
        restartFourMinusRootBranch q 3 ∧
        restartFourMinusRootBranch q 3 <
          (-1457962811952159 / 4294967296000000 : ℝ) at hi
    change restartFourMinusRootBranch q 3 ≠ a
    norm_num [restartFourAlphaInterval] at hi ha ⊢
    linarith
  · change (45058325692297 / 67108864000000 : ℝ) <
        restartFourMinusRootBranch q 4 ∧
        restartFourMinusRootBranch q 4 <
          (72093321107677 / 107374182400000 : ℝ) at hi
    change restartFourMinusRootBranch q 4 ≠ a
    norm_num [restartFourAlphaInterval] at hi ha ⊢
    linarith
  · change (2351815971925777 / 1073741824000000 : ℝ) <
        restartFourMinusRootBranch q 6 ∧
        restartFourMinusRootBranch q 6 <
          (940726388770311 / 429496729600000 : ℝ) at hi
    change restartFourMinusRootBranch q 6 ≠ a
    norm_num [restartFourAlphaInterval] at hi ha ⊢
    linarith
  · change (297105496968041927 / 68719476736000000 : ℝ) <
        restartFourMinusRootBranch q 7 ∧
        restartFourMinusRootBranch q 7 <
          (37138187121005241 / 8589934592000000 : ℝ) at hi
    change restartFourMinusRootBranch q 7 ≠ a
    norm_num [restartFourAlphaInterval] at hi ha ⊢
    linarith

theorem restartFourDataOf_externalRoot_ne_alpha
    {alpha amplitude tangent qStar omegaStar} {q a : ℝ}
    (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (g : Fin 2) :
    restartFourExternalRoot
        (restartFourDataOf alpha amplitude tangent qStar omegaStar) q g ≠ a := by
  have hg :=
    (restartFourPlusRootBranch_spec hq (restartFourExternalIndex g)).1
  fin_cases g
  · change (-5005911073587099 / 2147483648000000 : ℝ) <
        restartFourPlusRootBranch q 1 ∧
        restartFourPlusRootBranch q 1 <
          (-2502955536793543 / 1073741824000000 : ℝ) at hg
    change restartFourPlusRootBranch q 1 ≠ a
    norm_num [restartFourAlphaInterval] at hg ha ⊢
    linarith
  · change (4705817969910359 / 2147483648000000 : ℝ) <
        restartFourPlusRootBranch q 6 ∧
        restartFourPlusRootBranch q 6 <
          (117645449247759 / 53687091200000 : ℝ) at hg
    change restartFourPlusRootBranch q 6 ≠ a
    norm_num [restartFourAlphaInterval] at hg ha ⊢
    linarith

theorem restartFourDelta_eval_coreRoot
    (d : RestartFourAlgebraicData) (q : ℝ) (i : Fin 6) :
    (restartFourDelta d q).eval (restartFourCoreRoot d q i) = 0 := by
  classical
  rw [restartFourDelta, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem restartFourDataOf_coreProduct
    {alpha amplitude tangent qStar omegaStar} {q : ℝ}
    (hq : q ∈ restartFourQInterval) (i : Fin 6) :
    restartFourP.eval
          (restartFourCoreRoot
            (restartFourDataOf alpha amplitude tangent qStar omegaStar) q i) *
        (restartFourQ q).eval
          (restartFourCoreRoot
            (restartFourDataOf alpha amplitude tangent qStar omegaStar) q i) =
      restartFourC := by
  have h := restartFourFminus_eval_minusRootBranch hq (restartFourCoreIndex i)
  exact sub_eq_zero.mp (by
    simpa [restartFourFminus, eval_sub, eval_mul, eval_C,
      restartFourCoreRoot] using h)

theorem restartFourDataOf_externalProduct
    {alpha amplitude tangent qStar omegaStar} {q : ℝ}
    (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourP.eval
          (restartFourExternalRoot
            (restartFourDataOf alpha amplitude tangent qStar omegaStar) q g) *
        (restartFourQ q).eval
          (restartFourExternalRoot
            (restartFourDataOf alpha amplitude tangent qStar omegaStar) q g) =
      -restartFourC := by
  have h := restartFourFplus_eval_plusRootBranch hq (restartFourExternalIndex g)
  exact eq_neg_of_add_eq_zero_left (by
    simpa [restartFourFplus, eval_add, eval_mul, eval_C,
      restartFourExternalRoot] using h)

def restartFourAP (d : RestartFourAlgebraicData) (q : ℝ) : Polynomial ℝ :=
  restartFourDelta d q /ₘ restartFourP

def restartFourBP (d : RestartFourAlgebraicData) (q : ℝ) : Polynomial ℝ :=
  restartFourDelta d q %ₘ restartFourP

def restartFourAQ (d : RestartFourAlgebraicData) (q : ℝ) : Polynomial ℝ :=
  restartFourDelta d q /ₘ restartFourQ q

def restartFourBQ (d : RestartFourAlgebraicData) (q : ℝ) : Polynomial ℝ :=
  restartFourDelta d q %ₘ restartFourQ q

theorem restartFourAP_isMonicOfDegree
    (d : RestartFourAlgebraicData) (q : ℝ) :
    IsMonicOfDegree (restartFourAP d q) 2 := by
  have hDelta := restartFourDelta_isMonicOfDegree d q
  refine ⟨?_, ?_⟩
  · rw [restartFourAP,
      natDegree_divByMonic _ restartFourP_isMonicOfDegree.monic,
      hDelta.natDegree_eq, restartFourP_isMonicOfDegree.natDegree_eq]
  · rw [Monic.def, restartFourAP,
      leadingCoeff_divByMonic_of_monic restartFourP_isMonicOfDegree.monic]
    · exact hDelta.leadingCoeff_eq
    · rw [degree_eq_natDegree restartFourP_isMonicOfDegree.monic.ne_zero,
        degree_eq_natDegree hDelta.monic.ne_zero,
        restartFourP_isMonicOfDegree.natDegree_eq, hDelta.natDegree_eq]
      norm_num

theorem restartFourAQ_isMonicOfDegree
    (d : RestartFourAlgebraicData) (q : ℝ) :
    IsMonicOfDegree (restartFourAQ d q) 2 := by
  have hDelta := restartFourDelta_isMonicOfDegree d q
  have hQ := restartFourQ_isMonicOfDegree q
  refine ⟨?_, ?_⟩
  · rw [restartFourAQ, natDegree_divByMonic _ hQ.monic,
      hDelta.natDegree_eq, hQ.natDegree_eq]
  · rw [Monic.def, restartFourAQ,
      leadingCoeff_divByMonic_of_monic hQ.monic]
    · exact hDelta.leadingCoeff_eq
    · rw [degree_eq_natDegree hQ.monic.ne_zero,
        degree_eq_natDegree hDelta.monic.ne_zero,
        hQ.natDegree_eq, hDelta.natDegree_eq]
      norm_num

theorem restartFourDelta_eq_AP_mul_P_add_BP
    (d : RestartFourAlgebraicData) (q : ℝ) :
    restartFourDelta d q =
      restartFourAP d q * restartFourP + restartFourBP d q := by
  rw [restartFourAP, restartFourBP]
  nth_rewrite 1 [← modByMonic_add_div (restartFourDelta d q) restartFourP]
  ring

theorem restartFourDelta_eq_AQ_mul_Q_add_BQ
    (d : RestartFourAlgebraicData) (q : ℝ) :
    restartFourDelta d q =
      restartFourAQ d q * restartFourQ q + restartFourBQ d q := by
  rw [restartFourAQ, restartFourBQ]
  nth_rewrite 1 [← modByMonic_add_div
    (restartFourDelta d q) (restartFourQ q)]
  ring

theorem restartFourBP_natDegree_lt_four
    (d : RestartFourAlgebraicData) (q : ℝ) :
    (restartFourBP d q).natDegree < 4 := by
  rw [restartFourBP]
  exact (natDegree_modByMonic_lt _ restartFourP_isMonicOfDegree.monic
    (by
      intro h
      have := congrArg natDegree h
      simpa [restartFourP_isMonicOfDegree.natDegree_eq] using this)).trans_eq
        restartFourP_isMonicOfDegree.natDegree_eq

theorem restartFourBQ_natDegree_lt_four
    (d : RestartFourAlgebraicData) (q : ℝ) :
    (restartFourBQ d q).natDegree < 4 := by
  rw [restartFourBQ]
  exact (natDegree_modByMonic_lt _ (restartFourQ_isMonicOfDegree q).monic
    (by
      intro h
      have := congrArg natDegree h
      simpa [(restartFourQ_isMonicOfDegree q).natDegree_eq] using this)).trans_eq
        (restartFourQ_isMonicOfDegree q).natDegree_eq

def restartFourUNumerator
    (R B : Polynomial ℝ) (a : ℝ) : Polynomial ℝ :=
  C (B.eval a / R.eval a) * R - B

def restartFourUPolynomial
    (R B : Polynomial ℝ) (a : ℝ) : Polynomial ℝ :=
  C restartFourC⁻¹ *
    (restartFourUNumerator R B a /ₘ (X - C a))

def restartFourUP (d : RestartFourAlgebraicData) (q a : ℝ) : Polynomial ℝ :=
  restartFourUPolynomial restartFourP (restartFourBP d q) a

def restartFourUQ (d : RestartFourAlgebraicData) (q a : ℝ) : Polynomial ℝ :=
  restartFourUPolynomial (restartFourQ q) (restartFourBQ d q) a

private theorem restartFourUPolynomial_identity
    {R B : Polynomial ℝ} {a : ℝ} (hR : R.eval a ≠ 0) :
    C restartFourC * (X - C a) * restartFourUPolynomial R B a =
      C (B.eval a / R.eval a) * R - B := by
  have hroot : IsRoot (restartFourUNumerator R B a) a := by
    rw [IsRoot.def]
    simp only [restartFourUNumerator, eval_sub, eval_mul, eval_C]
    rw [div_mul_cancel₀ _ hR, sub_self]
  have hC : restartFourC ≠ 0 := by
    norm_num [restartFourC]
  unfold restartFourUPolynomial
  calc
    C restartFourC * (X - C a) *
          (C restartFourC⁻¹ *
            (restartFourUNumerator R B a /ₘ (X - C a))) =
        (C restartFourC * C restartFourC⁻¹) *
          ((X - C a) *
            (restartFourUNumerator R B a /ₘ (X - C a))) := by ac_rfl
    _ = (X - C a) *
          (restartFourUNumerator R B a /ₘ (X - C a)) := by
      rw [← C_mul, mul_inv_cancel₀ hC, C_1, one_mul]
    _ = restartFourUNumerator R B a :=
      mul_divByMonic_eq_iff_isRoot.2 hroot
    _ = C (B.eval a / R.eval a) * R - B := rfl

theorem restartFourUP_identity
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hP : restartFourP.eval a ≠ 0) :
    C restartFourC * (X - C a) * restartFourUP d q a =
      C ((restartFourBP d q).eval a / restartFourP.eval a) *
        restartFourP - restartFourBP d q := by
  exact restartFourUPolynomial_identity hP

theorem restartFourUQ_identity
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hQ : (restartFourQ q).eval a ≠ 0) :
    C restartFourC * (X - C a) * restartFourUQ d q a =
      C ((restartFourBQ d q).eval a / (restartFourQ q).eval a) *
        restartFourQ q - restartFourBQ d q := by
  exact restartFourUPolynomial_identity hQ

theorem restartFourUP_eval_eq
    {d : RestartFourAlgebraicData} {q a z : ℝ}
    (hP : restartFourP.eval a ≠ 0) (hza : z ≠ a) :
    (restartFourUP d q a).eval z =
      (((restartFourBP d q).eval a / restartFourP.eval a) *
          restartFourP.eval z - (restartFourBP d q).eval z) /
        (restartFourC * (z - a)) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval z)
    (restartFourUP_identity (d := d) (q := q) (a := a) hP)
  simp only [eval_mul, eval_C, eval_sub, eval_X] at h
  apply (eq_div_iff (mul_ne_zero (by norm_num [restartFourC])
    (sub_ne_zero.mpr hza))).2
  calc
    (restartFourUP d q a).eval z * (restartFourC * (z - a)) =
        restartFourC * (z - a) * (restartFourUP d q a).eval z := by ring
    _ = _ := h

theorem restartFourUQ_eval_eq
    {d : RestartFourAlgebraicData} {q a z : ℝ}
    (hQ : (restartFourQ q).eval a ≠ 0) (hza : z ≠ a) :
    (restartFourUQ d q a).eval z =
      (((restartFourBQ d q).eval a / (restartFourQ q).eval a) *
          (restartFourQ q).eval z - (restartFourBQ d q).eval z) /
        (restartFourC * (z - a)) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval z)
    (restartFourUQ_identity (d := d) (q := q) (a := a) hQ)
  simp only [eval_mul, eval_C, eval_sub, eval_X] at h
  apply (eq_div_iff (mul_ne_zero (by norm_num [restartFourC])
    (sub_ne_zero.mpr hza))).2
  calc
    (restartFourUQ d q a).eval z * (restartFourC * (z - a)) =
        restartFourC * (z - a) * (restartFourUQ d q a).eval z := by ring
    _ = _ := h

def restartFourKernelNumerator
    (R U : Polynomial ℝ) (x : ℝ) : Polynomial ℝ :=
  C (U.eval x) * R - C (R.eval x) * U

def restartFourKernelPolynomial
    (R U : Polynomial ℝ) (x : ℝ) : Polynomial ℝ :=
  restartFourKernelNumerator R U x /ₘ (X - C x)

def restartFourKP (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Polynomial ℝ :=
  restartFourKernelPolynomial restartFourP (restartFourUP d q a)
    (restartFourExternalRoot d q g)

def restartFourKQ (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Polynomial ℝ :=
  restartFourKernelPolynomial (restartFourQ q) (restartFourUQ d q a)
    (restartFourExternalRoot d q g)

private theorem restartFourKernelPolynomial_identity
    (R U : Polynomial ℝ) (x : ℝ) :
    (X - C x) * restartFourKernelPolynomial R U x =
      C (U.eval x) * R - C (R.eval x) * U := by
  apply mul_divByMonic_eq_iff_isRoot.2
  rw [IsRoot.def]
  simp only [restartFourKernelNumerator, eval_sub, eval_mul, eval_C]
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem restartFourKP_identity
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (X - C (restartFourExternalRoot d q g)) * restartFourKP d q a g =
      C ((restartFourUP d q a).eval (restartFourExternalRoot d q g)) *
        restartFourP -
      C (restartFourP.eval (restartFourExternalRoot d q g)) *
        restartFourUP d q a := by
  exact restartFourKernelPolynomial_identity _ _ _

theorem restartFourKQ_identity
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (X - C (restartFourExternalRoot d q g)) * restartFourKQ d q a g =
      C ((restartFourUQ d q a).eval (restartFourExternalRoot d q g)) *
        restartFourQ q -
      C ((restartFourQ q).eval (restartFourExternalRoot d q g)) *
        restartFourUQ d q a := by
  exact restartFourKernelPolynomial_identity _ _ _

theorem restartFourKP_eval_eq
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) {t : ℝ}
    (htx : t ≠ restartFourExternalRoot d q g) :
    (restartFourKP d q a g).eval t =
      ((restartFourUP d q a).eval t *
          restartFourP.eval (restartFourExternalRoot d q g) -
        (restartFourUP d q a).eval (restartFourExternalRoot d q g) *
          restartFourP.eval t) /
        (restartFourExternalRoot d q g - t) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval t)
    (restartFourKP_identity d q a g)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  apply (eq_div_iff (sub_ne_zero.mpr htx.symm)).2
  linear_combination -h

theorem restartFourKQ_eval_eq
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) {t : ℝ}
    (htx : t ≠ restartFourExternalRoot d q g) :
    (restartFourKQ d q a g).eval t =
      ((restartFourUQ d q a).eval t *
          (restartFourQ q).eval (restartFourExternalRoot d q g) -
        (restartFourUQ d q a).eval (restartFourExternalRoot d q g) *
          (restartFourQ q).eval t) /
        (restartFourExternalRoot d q g - t) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval t)
    (restartFourKQ_identity d q a g)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  apply (eq_div_iff (sub_ne_zero.mpr htx.symm)).2
  linear_combination -h

def restartFourLPolynomial
    (d : RestartFourAlgebraicData) (q a : ℝ) : Polynomial ℝ :=
  (restartFourDelta d q - C ((restartFourDelta d q).eval a)) /ₘ
    (X - C a)

theorem restartFourLPolynomial_identity
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    (X - C a) * restartFourLPolynomial d q a =
      restartFourDelta d q - C ((restartFourDelta d q).eval a) := by
  apply mul_divByMonic_eq_iff_isRoot.2
  rw [IsRoot.def]
  simp

theorem restartFourLPolynomial_eval_eq
    (d : RestartFourAlgebraicData) (q a : ℝ) {t : ℝ} (hta : t ≠ a) :
    (restartFourLPolynomial d q a).eval t =
      ((restartFourDelta d q).eval t - (restartFourDelta d q).eval a) /
        (t - a) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval t)
    (restartFourLPolynomial_identity d q a)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  apply (eq_div_iff (sub_ne_zero.mpr hta)).2
  simpa [mul_comm] using h

def restartFourPG (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Polynomial ℝ :=
  C (-4 * restartFourP.eval (restartFourExternalRoot d q g)) *
    restartFourKP d q a g

def restartFourQG (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Polynomial ℝ :=
  C (4 * restartFourP.eval (restartFourExternalRoot d q g)) *
    restartFourKQ d q a g

def restartFourVC (d : RestartFourAlgebraicData)
    (q : ℝ) (g : Fin 2) : ℝ :=
  4 * (restartFourP.eval (restartFourExternalRoot d q g) ^ 2 + restartFourC)

def restartFourTangentNumerator (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Polynomial ℝ :=
  restartFourPG d q a g * restartFourQ q +
    restartFourP * restartFourQG d q a g -
    C (restartFourVC d q g) -
    C (restartFourNormalCoeff d q a g) * restartFourLPolynomial d q a

def restartFourVH (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Polynomial ℝ :=
  restartFourTangentNumerator d q a g /ₘ restartFourDelta d q

def restartFourConstructedTangent (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Fin 3 → ℝ :=
  ![restartFourVC d q g,
    (restartFourVH d q a g).coeff 0,
    (restartFourVH d q a g).coeff 1]

theorem restartFourTangentNumerator_eval_core_eq_zero
    {alpha amplitude tangent qStar omegaStar} {q a : ℝ}
    (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (g : Fin 2) (i : Fin 6) :
    let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
    (restartFourTangentNumerator d q a g).eval
      (restartFourCoreRoot d q i) = 0 := by
  let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
  let t := restartFourCoreRoot d q i
  let x := restartFourExternalRoot d q g
  have hta : t ≠ a := restartFourDataOf_coreRoot_ne_alpha hq ha i
  have hxa : x ≠ a := restartFourDataOf_externalRoot_ne_alpha hq ha g
  have hcore : restartFourP.eval t * (restartFourQ q).eval t = restartFourC :=
    restartFourDataOf_coreProduct hq i
  have hext : restartFourP.eval x * (restartFourQ q).eval x = -restartFourC :=
    restartFourDataOf_externalProduct hq g
  have hPt : restartFourP.eval t ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcore
    norm_num [restartFourC] at hcore
  have hPx : restartFourP.eval x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hext
    norm_num [restartFourC] at hext
  have htx : t ≠ x := by
    intro h
    rw [h] at hcore
    have hCpos : 0 < restartFourC := by norm_num [restartFourC]
    nlinarith [hcore, hext]
  have hDt : (restartFourDelta d q).eval t = 0 :=
    restartFourDelta_eval_coreRoot d q i
  have hDP (z : ℝ) :
      (restartFourDelta d q).eval z =
        (restartFourAP d q).eval z * restartFourP.eval z +
          (restartFourBP d q).eval z := by
    simpa only [eval_add, eval_mul] using congrArg (fun p : Polynomial ℝ ↦ p.eval z)
      (restartFourDelta_eq_AP_mul_P_add_BP d q)
  have hDQ (z : ℝ) :
      (restartFourDelta d q).eval z =
        (restartFourAQ d q).eval z * (restartFourQ q).eval z +
          (restartFourBQ d q).eval z := by
    simpa only [eval_add, eval_mul] using congrArg (fun p : Polynomial ℝ ↦ p.eval z)
      (restartFourDelta_eq_AQ_mul_Q_add_BQ d q)
  have hBPa : (restartFourBP d q).eval a =
      (restartFourDelta d q).eval a -
        (restartFourAP d q).eval a * restartFourP.eval a := by
    linarith [hDP a]
  have hBPt : (restartFourBP d q).eval t =
      -(restartFourAP d q).eval t * restartFourP.eval t := by
    linarith [hDP t]
  have hBPx : (restartFourBP d q).eval x =
      (restartFourDelta d q).eval x -
        (restartFourAP d q).eval x * restartFourP.eval x := by
    linarith [hDP x]
  have hBQa : (restartFourBQ d q).eval a =
      (restartFourDelta d q).eval a -
        (restartFourAQ d q).eval a * (restartFourQ q).eval a := by
    linarith [hDQ a]
  have hBQt : (restartFourBQ d q).eval t =
      -(restartFourAQ d q).eval t * (restartFourQ q).eval t := by
    linarith [hDQ t]
  have hBQx : (restartFourBQ d q).eval x =
      (restartFourDelta d q).eval x -
        (restartFourAQ d q).eval x * (restartFourQ q).eval x := by
    linarith [hDQ x]
  have hUPt : (restartFourUP d q a).eval t =
      restartFourP.eval t *
        ((restartFourDelta d q).eval a / restartFourP.eval a +
          (restartFourAP d q).eval t - (restartFourAP d q).eval a) /
        (restartFourC * (t - a)) := by
    rw [restartFourUP_eval_eq hPa hta, hBPa, hBPt]
    field_simp [hPa, hta, restartFourC]
    ring
  have hUPx : (restartFourUP d q a).eval x =
      (restartFourP.eval x *
          ((restartFourDelta d q).eval a / restartFourP.eval a +
            (restartFourAP d q).eval x - (restartFourAP d q).eval a) -
        (restartFourDelta d q).eval x) /
        (restartFourC * (x - a)) := by
    rw [restartFourUP_eval_eq hPa hxa, hBPa, hBPx]
    field_simp [hPa, hxa, restartFourC]
    ring
  have hUQt : (restartFourUQ d q a).eval t =
      (restartFourQ q).eval t *
        ((restartFourDelta d q).eval a / (restartFourQ q).eval a +
          (restartFourAQ d q).eval t - (restartFourAQ d q).eval a) /
        (restartFourC * (t - a)) := by
    rw [restartFourUQ_eval_eq hQa hta, hBQa, hBQt]
    field_simp [hQa, hta, restartFourC]
    ring
  have hUQx : (restartFourUQ d q a).eval x =
      ((restartFourQ q).eval x *
          ((restartFourDelta d q).eval a / (restartFourQ q).eval a +
            (restartFourAQ d q).eval x - (restartFourAQ d q).eval a) -
        (restartFourDelta d q).eval x) /
        (restartFourC * (x - a)) := by
    rw [restartFourUQ_eval_eq hQa hxa, hBQa, hBQx]
    field_simp [hQa, hxa, restartFourC]
    ring
  have hKPt := restartFourKP_eval_eq d q a g htx
  have hKQt := restartFourKQ_eval_eq d q a g htx
  have hLt := restartFourLPolynomial_eval_eq d q a hta
  rw [hDt, zero_sub] at hLt
  have hAP := monicQuadratic_secondDividedDifference
    (restartFourAP_isMonicOfDegree d q) hta hxa
  have hAQ := monicQuadratic_secondDividedDifference
    (restartFourAQ_isMonicOfDegree d q) hta hxa
  have hcancel := restartFourTangentScalarCancellation
    (C := restartFourC) (a := a) (t := t) (x := x)
    (pa := restartFourP.eval a) (qa := (restartFourQ q).eval a)
    (pt := restartFourP.eval t) (qt := (restartFourQ q).eval t)
    (px := restartFourP.eval x) (qx := (restartFourQ q).eval x)
    (Da := (restartFourDelta d q).eval a)
    (Dx := (restartFourDelta d q).eval x)
    (apa := (restartFourAP d q).eval a)
    (apt := (restartFourAP d q).eval t)
    (apx := (restartFourAP d q).eval x)
    (aqa := (restartFourAQ d q).eval a)
    (aqt := (restartFourAQ d q).eval t)
    (aqx := (restartFourAQ d q).eval x)
    (by norm_num [restartFourC]) hPa hQa hPt hPx hta hxa htx
    hcore hext hAP hAQ
  dsimp only at hcancel
  rw [← hUPt, ← hUQt, ← hUPx, ← hUQx, ← hKPt, ← hKQt,
    ← hLt] at hcancel
  simpa [restartFourTangentNumerator, restartFourPG, restartFourQG,
    restartFourVC, restartFourNormalCoeff, eval_sub, eval_add, eval_mul,
    eval_C] using hcancel

theorem restartFourTangentNumerator_modDelta_eq_zero
    {alpha amplitude tangent qStar omegaStar} {q a : ℝ}
    (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0) (g : Fin 2) :
    let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
    restartFourTangentNumerator d q a g %ₘ restartFourDelta d q = 0 := by
  let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
  let N := restartFourTangentNumerator d q a g
  let D := restartFourDelta d q
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (N %ₘ D)
    (restartFourDataOf_coreRoot_strictMono alpha amplitude tangent
      qStar omegaStar hq).injective
  · intro i
    change (N %ₘ D).eval (restartFourCoreRoot d q i) = 0
    have hdivision := congrArg
      (fun p : Polynomial ℝ ↦ p.eval (restartFourCoreRoot d q i))
      (modByMonic_add_div N D)
    have hD := restartFourDelta_eval_coreRoot d q i
    have hN := restartFourTangentNumerator_eval_core_eq_zero
      (alpha := alpha) (amplitude := amplitude) (tangent := tangent)
      (qStar := qStar) (omegaStar := omegaStar)
      hq ha hPa hQa g i
    change D.eval (restartFourCoreRoot d q i) = 0 at hD
    change N.eval (restartFourCoreRoot d q i) = 0 at hN
    simpa only [eval_add, eval_mul, hD, zero_mul, add_zero] using
      hdivision.trans hN
  · have hD := restartFourDelta_isMonicOfDegree d q
    have hne : D ≠ 1 := by
      intro h
      have := congrArg natDegree h
      simp [D, hD.natDegree_eq] at this
    simpa [D, hD.natDegree_eq] using
      (natDegree_modByMonic_lt N hD.monic hne)

theorem restartFourTangentNumerator_eq_Delta_mul_VH
    {alpha amplitude tangent qStar omegaStar} {q a : ℝ}
    (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0) (g : Fin 2) :
    let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
    restartFourTangentNumerator d q a g =
      restartFourDelta d q * restartFourVH d q a g := by
  let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
  have hmod := restartFourTangentNumerator_modDelta_eq_zero
    (alpha := alpha) (amplitude := amplitude) (tangent := tangent)
    (qStar := qStar) (omegaStar := omegaStar)
    hq ha hPa hQa g
  change restartFourTangentNumerator d q a g =
    restartFourDelta d q *
      (restartFourTangentNumerator d q a g /ₘ restartFourDelta d q)
  nth_rewrite 1 [← modByMonic_add_div
    (restartFourTangentNumerator d q a g) (restartFourDelta d q)]
  rw [hmod, zero_add]

private theorem restartFourUPolynomial_natDegree_le_three
    (R B : Polynomial ℝ) (a : ℝ)
    (hR : R.natDegree ≤ 4) (hB : B.natDegree ≤ 3) :
    (restartFourUPolynomial R B a).natDegree ≤ 3 := by
  let N := restartFourUNumerator R B a
  have hN : N.natDegree ≤ 4 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · calc
        (C (B.eval a / R.eval a) * R).natDegree ≤
            (C (B.eval a / R.eval a)).natDegree + R.natDegree :=
          natDegree_mul_le
        _ ≤ 0 + 4 := Nat.add_le_add (by simp) hR
        _ = 4 := by omega
    · exact hB.trans (by omega)
  have hquot :
      (N /ₘ (X - C a)).natDegree ≤ 3 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
    omega
  unfold restartFourUPolynomial
  calc
    (C restartFourC⁻¹ * (N /ₘ (X - C a))).natDegree ≤
        (C restartFourC⁻¹).natDegree + (N /ₘ (X - C a)).natDegree :=
      natDegree_mul_le
    _ ≤ 0 + 3 := Nat.add_le_add (by simp) hquot
    _ = 3 := by omega

theorem restartFourUP_natDegree_le_three
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    (restartFourUP d q a).natDegree ≤ 3 := by
  have hB := restartFourBP_natDegree_lt_four d q
  exact restartFourUPolynomial_natDegree_le_three _ _ _
    restartFourP_isMonicOfDegree.natDegree_eq.le
    (by omega)

theorem restartFourUQ_natDegree_le_three
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    (restartFourUQ d q a).natDegree ≤ 3 := by
  have hB := restartFourBQ_natDegree_lt_four d q
  exact restartFourUPolynomial_natDegree_le_three _ _ _
    (restartFourQ_isMonicOfDegree q).natDegree_eq.le
    (by omega)

private theorem restartFourKernelPolynomial_natDegree_le_three
    (R U : Polynomial ℝ) (x : ℝ)
    (hR : R.natDegree ≤ 4) (hU : U.natDegree ≤ 3) :
    (restartFourKernelPolynomial R U x).natDegree ≤ 3 := by
  let N := restartFourKernelNumerator R U x
  have hN : N.natDegree ≤ 4 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · calc
        (C (U.eval x) * R).natDegree ≤
            (C (U.eval x)).natDegree + R.natDegree := natDegree_mul_le
        _ ≤ 0 + 4 := Nat.add_le_add (by simp) hR
        _ = 4 := by omega
    · calc
        (C (R.eval x) * U).natDegree ≤
            (C (R.eval x)).natDegree + U.natDegree := natDegree_mul_le
        _ ≤ 0 + 3 := Nat.add_le_add (by simp) hU
        _ ≤ 4 := by omega
  unfold restartFourKernelPolynomial
  change (N /ₘ (X - C x)).natDegree ≤ 3
  rw [natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]
  omega

theorem restartFourKP_natDegree_le_three
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (restartFourKP d q a g).natDegree ≤ 3 := by
  exact restartFourKernelPolynomial_natDegree_le_three _ _ _
    restartFourP_isMonicOfDegree.natDegree_eq.le
    (restartFourUP_natDegree_le_three d q a)

theorem restartFourKQ_natDegree_le_three
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (restartFourKQ d q a g).natDegree ≤ 3 := by
  exact restartFourKernelPolynomial_natDegree_le_three _ _ _
    (restartFourQ_isMonicOfDegree q).natDegree_eq.le
    (restartFourUQ_natDegree_le_three d q a)

theorem restartFourLPolynomial_natDegree_le_five
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    (restartFourLPolynomial d q a).natDegree ≤ 5 := by
  have hDelta := restartFourDelta_isMonicOfDegree d q
  have hN :
      (restartFourDelta d q - C ((restartFourDelta d q).eval a)).natDegree ≤
        6 := by
    exact (natDegree_sub_le _ _).trans (max_le
      hDelta.natDegree_eq.le ((by simp) :
        (C ((restartFourDelta d q).eval a)).natDegree ≤ 6))
  unfold restartFourLPolynomial
  rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
  omega

theorem restartFourPG_natDegree_le_three
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (restartFourPG d q a g).natDegree ≤ 3 := by
  unfold restartFourPG
  calc
    _ ≤ (C (-4 * restartFourP.eval (restartFourExternalRoot d q g))).natDegree +
        (restartFourKP d q a g).natDegree := natDegree_mul_le
    _ ≤ 0 + 3 := Nat.add_le_add (natDegree_C _).le
      (restartFourKP_natDegree_le_three d q a g)
    _ = 3 := by omega

theorem restartFourQG_natDegree_le_three
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (restartFourQG d q a g).natDegree ≤ 3 := by
  unfold restartFourQG
  calc
    _ ≤ (C (4 * restartFourP.eval (restartFourExternalRoot d q g))).natDegree +
        (restartFourKQ d q a g).natDegree := natDegree_mul_le
    _ ≤ 0 + 3 := Nat.add_le_add (natDegree_C _).le
      (restartFourKQ_natDegree_le_three d q a g)
    _ = 3 := by omega

theorem restartFourTangentNumerator_natDegree_le_seven
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (restartFourTangentNumerator d q a g).natDegree ≤ 7 := by
  have hpGQ :
      (restartFourPG d q a g * restartFourQ q).natDegree ≤ 7 := by
    calc
      _ ≤ (restartFourPG d q a g).natDegree +
          (restartFourQ q).natDegree := natDegree_mul_le
      _ ≤ 3 + 4 := Nat.add_le_add
        (restartFourPG_natDegree_le_three d q a g)
        (restartFourQ_isMonicOfDegree q).natDegree_eq.le
  have hPqG :
      (restartFourP * restartFourQG d q a g).natDegree ≤ 7 := by
    calc
      _ ≤ restartFourP.natDegree +
          (restartFourQG d q a g).natDegree := natDegree_mul_le
      _ ≤ 4 + 3 := Nat.add_le_add
        restartFourP_isMonicOfDegree.natDegree_eq.le
        (restartFourQG_natDegree_le_three d q a g)
  have hsum :
      (restartFourPG d q a g * restartFourQ q +
        restartFourP * restartFourQG d q a g).natDegree ≤ 7 :=
    (natDegree_add_le _ _).trans (max_le hpGQ hPqG)
  have hfirst :
      (restartFourPG d q a g * restartFourQ q +
        restartFourP * restartFourQG d q a g -
        C (restartFourVC d q g)).natDegree ≤ 7 :=
    (natDegree_sub_le _ _).trans
      (max_le hsum ((by simp) : (C (restartFourVC d q g)).natDegree ≤ 7))
  have hnormalL :
      (C (restartFourNormalCoeff d q a g) *
        restartFourLPolynomial d q a).natDegree ≤ 7 := by
    calc
      _ ≤ (C (restartFourNormalCoeff d q a g)).natDegree +
          (restartFourLPolynomial d q a).natDegree := natDegree_mul_le
      _ ≤ 0 + 5 := Nat.add_le_add (by simp)
        (restartFourLPolynomial_natDegree_le_five d q a)
      _ ≤ 7 := by omega
  unfold restartFourTangentNumerator
  exact (natDegree_sub_le _ _).trans (max_le hfirst hnormalL)

theorem restartFourVH_natDegree_le_one
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    (restartFourVH d q a g).natDegree ≤ 1 := by
  have hDelta := restartFourDelta_isMonicOfDegree d q
  have hN := restartFourTangentNumerator_natDegree_le_seven d q a g
  unfold restartFourVH
  rw [natDegree_divByMonic _ hDelta.monic, hDelta.natDegree_eq]
  omega

theorem restartFourVH_eq_affine
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    restartFourVH d q a g =
      C ((restartFourVH d q a g).coeff 0) +
        C ((restartFourVH d q a g).coeff 1) * X := by
  have h := eq_X_add_C_of_natDegree_le_one
    (restartFourVH_natDegree_le_one d q a g)
  calc
    restartFourVH d q a g =
        C ((restartFourVH d q a g).coeff 1) * X +
          C ((restartFourVH d q a g).coeff 0) := h
    _ = _ := by ring

theorem restartFourDataOf_isTangentConstruction
    {alpha amplitude tangent qStar omegaStar} {q a : ℝ}
    (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0) (g : Fin 2)
    (htangent :
      tangent q a g =
        restartFourConstructedTangent
          (restartFourDataOf alpha amplitude tangent qStar omegaStar) q a g) :
    IsRestartFourTangentConstruction
      (restartFourDataOf alpha amplitude tangent qStar omegaStar) q a g := by
  let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
  dsimp only [IsRestartFourTangentConstruction]
  refine ⟨restartFourAP d q, restartFourBP d q,
    restartFourAQ d q, restartFourBQ d q,
    restartFourUP d q a, restartFourUQ d q a,
    restartFourKP d q a g, restartFourKQ d q a g,
    restartFourLPolynomial d q a,
    restartFourDelta_eq_AP_mul_P_add_BP d q,
    restartFourBP_natDegree_lt_four d q,
    restartFourDelta_eq_AQ_mul_Q_add_BQ d q,
    restartFourBQ_natDegree_lt_four d q,
    restartFourUP_identity hPa,
    restartFourUQ_identity hQa,
    restartFourKP_identity d q a g,
    restartFourKQ_identity d q a g,
    restartFourLPolynomial_identity d q a,
    ?_, ?_⟩
  · change tangent q a g 0 = _
    rw [htangent]
    rfl
  · simp only [restartFourDataOf]
    rw [htangent]
    have hnum := restartFourTangentNumerator_eq_Delta_mul_VH
      (alpha := alpha) (amplitude := amplitude) (tangent := tangent)
      (qStar := qStar) (omegaStar := omegaStar)
      hq ha hPa hQa g
    have haff := restartFourVH_eq_affine d q a g
    dsimp only at hnum
    dsimp [d] at hnum haff ⊢
    rw [haff] at hnum
    simpa [restartFourTangentNumerator, restartFourPG, restartFourQG,
      restartFourConstructedTangent, restartFourDataOf] using hnum

end

end ProofProject
