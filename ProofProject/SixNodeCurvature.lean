module

public import ProofProject.SixNodeLinearizedReturn

@[expose] public section


/-!
# Clean six-node root curvature

This file formalizes the algebraic and sign part of the collision identities.
It includes the evaluation eliminations, the scaling of
the resulting phase-two response, and strict positivity under the explicit
root-gap signs.

The final predicate states the two Hessian evaluations needed to identify
the quadratic response of the finite-moment return map with the displayed
phase equations. They are hypotheses for the algebraic conclusions here.
-/

namespace ProofProject

noncomputable section

/-- The first-root curvature coefficient in the collision identities. -/
def sixNodeFirstRootCurvature
    (P Q D : Polynomial ℝ) (C rho sigma : ℝ) : ℝ :=
  -(D.eval sigma) / C *
    (P.eval sigma / P.eval rho + Q.eval sigma / Q.eval rho)

/-- The second-root curvature coefficient in the collision identities. -/
def sixNodeSecondRootCurvature
    (P Q D : Polynomial ℝ) (C rho sigma : ℝ) : ℝ :=
  -(D.eval rho) / C *
    (P.eval rho / P.eval sigma + Q.eval rho / Q.eval sigma)

/-- Evaluation of the fixed-sheet polynomial identity at an arbitrary point. -/
theorem sixNode_fixedSheet_eval
    {P Q D : Polynomial ℝ} {C t : ℝ}
    (hfixed : P * Q = D + Polynomial.C C) :
    P.eval t * Q.eval t = D.eval t + C := by
  have h := congrArg (fun R : Polynomial ℝ ↦ R.eval t) hfixed
  simpa using h

/-- The sum of the two evaluation ratios has one common denominator. -/
theorem sixNode_ratioSum_eq_commonDenominator
    {P Q : Polynomial ℝ} {x y : ℝ}
    (hPx : P.eval x ≠ 0) (hQx : Q.eval x ≠ 0) :
    P.eval y / P.eval x + Q.eval y / Q.eval x =
      (P.eval y * Q.eval x + Q.eval y * P.eval x) /
        (P.eval x * Q.eval x) := by
  field_simp

/-- The first curvature written without separate ratio denominators. -/
theorem sixNodeFirstRootCurvature_eq_commonDenominator
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0) :
    sixNodeFirstRootCurvature P Q D C rho sigma =
      -(D.eval sigma) / C *
        ((P.eval sigma * Q.eval rho + Q.eval sigma * P.eval rho) /
          (P.eval rho * Q.eval rho)) := by
  rw [sixNodeFirstRootCurvature,
    sixNode_ratioSum_eq_commonDenominator hPrho hQrho]

/-- The second curvature written without separate ratio denominators. -/
theorem sixNodeSecondRootCurvature_eq_commonDenominator
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hPsigma : P.eval sigma ≠ 0) (hQsigma : Q.eval sigma ≠ 0) :
    sixNodeSecondRootCurvature P Q D C rho sigma =
      -(D.eval rho) / C *
        ((P.eval rho * Q.eval sigma + Q.eval rho * P.eval sigma) /
          (P.eval sigma * Q.eval sigma)) := by
  rw [sixNodeSecondRootCurvature,
    sixNode_ratioSum_eq_commonDenominator hPsigma hQsigma]

/-- On the fixed sheet, the common denominator at the first root is
`D(rho)+C`. -/
theorem sixNodeFirstRootCurvature_eq_fixedSheetDenominator
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hfixed : P * Q = D + Polynomial.C C)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0) :
    sixNodeFirstRootCurvature P Q D C rho sigma =
      -(D.eval sigma) / C *
        ((P.eval sigma * Q.eval rho + Q.eval sigma * P.eval rho) /
          (D.eval rho + C)) := by
  rw [sixNodeFirstRootCurvature_eq_commonDenominator hPrho hQrho,
    sixNode_fixedSheet_eval hfixed]

/-- Reflected fixed-sheet denominator identity. -/
theorem sixNodeSecondRootCurvature_eq_fixedSheetDenominator
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hfixed : P * Q = D + Polynomial.C C)
    (hPsigma : P.eval sigma ≠ 0) (hQsigma : Q.eval sigma ≠ 0) :
    sixNodeSecondRootCurvature P Q D C rho sigma =
      -(D.eval rho) / C *
        ((P.eval rho * Q.eval sigma + Q.eval rho * P.eval sigma) /
          (D.eval sigma + C)) := by
  rw [sixNodeSecondRootCurvature_eq_commonDenominator hPsigma hQsigma,
    sixNode_fixedSheet_eval hfixed]

/-- The quotient in the clean linearized split has degree below six when
`D` is sextic, `u` is affine, and `K` is a monic quadratic. -/
theorem sixNode_curvatureQuotient_degree_lt_six
    {D K u : Polynomial ℝ}
    (hD : Polynomial.IsMonicOfDegree D 6)
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hu : u.natDegree ≤ 1) :
    ((D * u) /ₘ K).degree < 6 := by
  by_cases hquot : (D * u) /ₘ K = 0
  · rw [hquot, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hDu : (D * u).natDegree ≤ 7 := by
    calc
      (D * u).natDegree ≤ D.natDegree + u.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 6 + 1 := by rw [hD.natDegree_eq]; omega
      _ = 7 := by norm_num
  have hquotNat : ((D * u) /ₘ K).natDegree < 6 := by
    rw [Polynomial.natDegree_divByMonic (D * u) hK.monic,
      hK.natDegree_eq]
    omega
  exact (Polynomial.natDegree_lt_iff_degree_lt hquot).mp hquotNat

/-- The clean cubic splitting needed for the curvature calculation exists
and is unique. This is the direct curvature specialization of the linearized factor identity. -/
theorem sixNode_existsUnique_curvatureCubicSplitting
    {P Q D K u : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hcoprime : IsCoprime P Q)
    (hD : Polynomial.IsMonicOfDegree D 6)
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hu : u.natDegree ≤ 1) :
    ∃! pq : Polynomial.degreeLT ℝ 3 × Polynomial.degreeLT ℝ 3,
      Q * pq.1.1 + P * pq.2.1 = (D * u) /ₘ K :=
  sixNode_existsUnique_cubicSplitting hP hQ hcoprime
    (sixNode_curvatureQuotient_degree_lt_six hD hK hu)

/-- Scalar elimination in the phase-one response. The hypotheses are exactly the two evaluated polynomial
identities used. -/
theorem sixNode_phaseOne_response_evaluation
    {C Dbase Pbase Pother Qbase a k : ℝ}
    (hC : C ≠ 0) (hPbase : Pbase ≠ 0) (hQbase : Qbase ≠ 0)
    (hfixed : Pbase * Qbase = Dbase + C)
    (hfactor : Dbase * a + C * k = 0)
    (hreduced : -Pother * Qbase = -C * a + C * k) :
    a = Pother / Pbase ∧
      k = -(Dbase * Pother) / (C * Pbase) := by
  have hprod : Pbase * Qbase ≠ 0 := mul_ne_zero hPbase hQbase
  have haProduct : Pbase * Qbase * a = Pother * Qbase := by
    rw [hfixed]
    linarith
  have ha : a = Pother / Pbase := by
    apply (eq_div_iff hPbase).2
    apply (mul_right_cancel₀ hQbase)
    nlinarith
  refine ⟨ha, ?_⟩
  apply (eq_div_iff (mul_ne_zero hC hPbase)).2
  rw [ha] at hfactor
  field_simp [hPbase] at hfactor
  nlinarith

/-- Scalar elimination in the phase-two response. -/
theorem sixNode_phaseTwo_response_evaluation
    {C Dbase Pbase Pother Qbase Qother a k b ell : ℝ}
    (hPbase : Pbase ≠ 0) (hQbase : Qbase ≠ 0)
    (hfixed : Pbase * Qbase = Dbase + C)
    (hphaseOne : -Pother * Qbase = -C * a + C * k)
    (hphaseTwo :
      -C * a + 2 * C * k - Qother * Pbase = -C * b + C * ell)
    (hfactor : C * k = Dbase * b + C * ell) :
    b = Pother / Pbase + Qother / Qbase := by
  have hbProduct :
      Pbase * Qbase * b = Pother * Qbase + Qother * Pbase := by
    rw [hfixed]
    linarith
  field_simp [hPbase, hQbase]
  nlinarith

/-- The evaluated phase equations produce the normalized first-root
curvature coefficient after multiplication by `-D(other)/C`. -/
theorem sixNode_normalized_curvature_response_evaluation
    {C Dbase Dother Pbase Pother Qbase Qother a k b ell d : ℝ}
    (hC : C ≠ 0) (hPbase : Pbase ≠ 0) (hQbase : Qbase ≠ 0)
    (hfixed : Pbase * Qbase = Dbase + C)
    (hphaseOneFactor : Dbase * a + C * k = 0)
    (hphaseOneReduced : -Pother * Qbase = -C * a + C * k)
    (hphaseTwo :
      -C * a + 2 * C * k - Qother * Pbase = -C * b + C * ell)
    (hphaseTwoFactor : C * k = Dbase * b + C * ell)
    (hd : d = -Dother / C) :
    a = Pother / Pbase ∧
      k = -(Dbase * Pother) / (C * Pbase) ∧
      d * b =
        -Dother / C * (Pother / Pbase + Qother / Qbase) := by
  obtain ⟨ha, hk⟩ := sixNode_phaseOne_response_evaluation
    hC hPbase hQbase hfixed hphaseOneFactor hphaseOneReduced
  have hb := sixNode_phaseTwo_response_evaluation hPbase hQbase hfixed
    hphaseOneReduced hphaseTwo hphaseTwoFactor
  exact ⟨ha, hk, by rw [hd, hb]⟩

/-- The root-gap signs make the first ratio bracket strictly negative. -/
theorem sixNode_firstRatioBracket_neg
    {P Q : Polynomial ℝ} {rho sigma : ℝ}
    (hPrho : 0 < P.eval rho) (hQrho : 0 < Q.eval rho)
    (hPsigma : P.eval sigma < 0) (hQsigma : Q.eval sigma < 0) :
    P.eval sigma / P.eval rho + Q.eval sigma / Q.eval rho < 0 := by
  exact add_neg (div_neg_of_neg_of_pos hPsigma hPrho)
    (div_neg_of_neg_of_pos hQsigma hQrho)

/-- The reflected ratio bracket is likewise strictly negative. -/
theorem sixNode_secondRatioBracket_neg
    {P Q : Polynomial ℝ} {rho sigma : ℝ}
    (hPrho : 0 < P.eval rho) (hQrho : 0 < Q.eval rho)
    (hPsigma : P.eval sigma < 0) (hQsigma : Q.eval sigma < 0) :
    P.eval rho / P.eval sigma + Q.eval rho / Q.eval sigma < 0 := by
  exact add_neg (div_neg_of_pos_of_neg hPrho hPsigma)
    (div_neg_of_pos_of_neg hQrho hQsigma)

/-- Strict positivity of collision identities from the explicit root-gap signs. -/
theorem sixNodeFirstRootCurvature_pos
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hC : 0 < C) (hDsigma : 0 < D.eval sigma)
    (hPrho : 0 < P.eval rho) (hQrho : 0 < Q.eval rho)
    (hPsigma : P.eval sigma < 0) (hQsigma : Q.eval sigma < 0) :
    0 < sixNodeFirstRootCurvature P Q D C rho sigma := by
  unfold sixNodeFirstRootCurvature
  exact mul_pos_of_neg_of_neg
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hDsigma) hC)
    (sixNode_firstRatioBracket_neg hPrho hQrho hPsigma hQsigma)

/-- Strict positivity of the collision identities. -/
theorem sixNodeSecondRootCurvature_pos
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hC : 0 < C) (hDrho : 0 < D.eval rho)
    (hPrho : 0 < P.eval rho) (hQrho : 0 < Q.eval rho)
    (hPsigma : P.eval sigma < 0) (hQsigma : Q.eval sigma < 0) :
    0 < sixNodeSecondRootCurvature P Q D C rho sigma := by
  unfold sixNodeSecondRootCurvature
  exact mul_pos_of_neg_of_neg
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hDrho) hC)
    (sixNode_secondRatioBracket_neg hPrho hQrho hPsigma hQsigma)

/-- Simultaneous strict curvature on the two separated root gaps. -/
theorem sixNode_rootCurvatures_pos
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hC : 0 < C) (hDrho : 0 < D.eval rho) (hDsigma : 0 < D.eval sigma)
    (hPrho : 0 < P.eval rho) (hQrho : 0 < Q.eval rho)
    (hPsigma : P.eval sigma < 0) (hQsigma : Q.eval sigma < 0) :
    0 < sixNodeFirstRootCurvature P Q D C rho sigma ∧
      0 < sixNodeSecondRootCurvature P Q D C rho sigma :=
  ⟨sixNodeFirstRootCurvature_pos hC hDsigma hPrho hQrho hPsigma hQsigma,
    sixNodeSecondRootCurvature_pos hC hDrho hPrho hQrho hPsigma hQsigma⟩

/-- Exact target for the still-missing actual-map Hessian calculation.

If `B` is proved elsewhere to be the quadratic term of `U⁺-U`, this predicate
is precisely the assertion that its two critical pure-normal evaluations are
the algebraic positive coefficients established above. -/
def HasSixNodeActualRootCurvatureEvaluations
    (B : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ)
    (P Q D : Polynomial ℝ) (C rho sigma : ℝ) : Prop :=
  (B (Polynomial.X - Polynomial.C rho)
        (Polynomial.X - Polynomial.C rho)).eval rho =
      sixNodeFirstRootCurvature P Q D C rho sigma ∧
    (B (Polynomial.X - Polynomial.C sigma)
        (Polynomial.X - Polynomial.C sigma)).eval sigma =
      sixNodeSecondRootCurvature P Q D C rho sigma

end

end ProofProject
