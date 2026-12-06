module

public import ProofProject.SixNodeCurvature

@[expose] public section


/-!
# Mass preservation for the clean six-node cubic split

This is the coefficient-of-`t^5` calculation following the linearized factor identity. The
denominator-free statement is separated from its rational corollary: the
former only uses the factor identities and degree bounds, while the latter
uses the nonzero fixed-sheet constant to replace `Q(lambda_i)^2` by
`C^2 / P(lambda_i)^2`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- A polynomial of degree at most four has zero nodal-weighted sum over six
distinct nodes.  This is the coefficient-of-`t^5` form of Lagrange
interpolation. -/
theorem lagrange_six_weighted_eval_eq_zero_of_natDegree_lt_five
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {F : Polynomial ℝ} (hF : F.natDegree < 5) :
    ∑ i : Fin 6, sixNodeNodalWeight lam i * F.eval (lam i) = 0 := by
  have hdegree : F.degree < (6 : WithBot ℕ) := by
    by_cases hzero : F = 0
    · rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hzero]
      exact_mod_cast hF.trans (by omega : 5 < 6)
  have hlagrange := lagrange_six_coeff_five hlam hdegree
  have hcoeff : F.coeff 5 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hF
  rw [hcoeff] at hlagrange
  simpa [mul_comm] using hlagrange

/-- Denominator-free mass cancellation for any solution of the clean cubic
split.  The hypotheses are exactly the identities used in the
coefficient-of-`t^5` calculation; no division or coprimality is needed here.

At each node, the three polynomial identities turn `K p Q^2` into
`-Q r - C K q`.  The latter has degree at most four, so its nodal-weighted
sum vanishes. -/
theorem sixNode_cubicSplit_clearedMass_sum_zero
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K u R r p q : Polynomial ℝ} {C : ℝ}
    (hQdeg : Q.natDegree ≤ 3)
    (hKdeg : K.natDegree ≤ 2)
    (hrdeg : r.natDegree ≤ 1)
    (hqdeg : q.natDegree ≤ 2)
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C)
    (hdivision : sixNodeNodalPolynomial lam * u = K * R + r)
    (hsplit : Q * p + P * q = R) :
    ∑ i : Fin 6,
        sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) *
          Q.eval (lam i) ^ 2 = 0 := by
  let S : Polynomial ℝ := -(Q * r + Polynomial.C C * (K * q))
  have hQr : (Q * r).natDegree ≤ 4 := by
    calc
      (Q * r).natDegree ≤ Q.natDegree + r.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 3 + 1 := Nat.add_le_add hQdeg hrdeg
      _ = 4 := by norm_num
  have hKq : (K * q).natDegree ≤ 4 := by
    calc
      (K * q).natDegree ≤ K.natDegree + q.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 2 + 2 := Nat.add_le_add hKdeg hqdeg
      _ = 4 := by norm_num
  have hCKq : (Polynomial.C C * (K * q)).natDegree ≤ 4 :=
    (Polynomial.natDegree_C_mul_le C (K * q)).trans hKq
  have hSdeg : S.natDegree < 5 := by
    have hadd : (Q * r + Polynomial.C C * (K * q)).natDegree ≤ 4 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hQr hCKq)
    dsimp [S]
    rw [Polynomial.natDegree_neg]
    omega
  have hSsum :=
    lagrange_six_weighted_eval_eq_zero_of_natDegree_lt_five hlam hSdeg
  calc
    (∑ i : Fin 6,
        sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) *
          Q.eval (lam i) ^ 2) =
        ∑ i : Fin 6, sixNodeNodalWeight lam i * S.eval (lam i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hfixedEval := congrArg
        (fun F : Polynomial ℝ ↦ F.eval (lam i)) hfixed
      have hdivisionEval := congrArg
        (fun F : Polynomial ℝ ↦ F.eval (lam i)) hdivision
      have hsplitEval := congrArg
        (fun F : Polynomial ℝ ↦ F.eval (lam i)) hsplit
      simp only [Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C] at hfixedEval hdivisionEval hsplitEval
      rw [sixNodeNodalPolynomial_eval_node] at hfixedEval hdivisionEval
      have hPQ : P.eval (lam i) * Q.eval (lam i) = C := by
        simpa using hfixedEval
      have hKR : K.eval (lam i) * R.eval (lam i) = -r.eval (lam i) := by
        linarith
      have hQp : Q.eval (lam i) * p.eval (lam i) =
          R.eval (lam i) - P.eval (lam i) * q.eval (lam i) := by
        linarith
      calc
        sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) *
              Q.eval (lam i) ^ 2 =
            sixNodeNodalWeight lam i *
              (K.eval (lam i) * Q.eval (lam i) *
                (Q.eval (lam i) * p.eval (lam i))) := by ring
        _ = sixNodeNodalWeight lam i *
              (K.eval (lam i) * Q.eval (lam i) *
                (R.eval (lam i) - P.eval (lam i) * q.eval (lam i))) := by
          rw [hQp]
        _ = sixNodeNodalWeight lam i *
              (Q.eval (lam i) * (K.eval (lam i) * R.eval (lam i)) -
                K.eval (lam i) *
                  (P.eval (lam i) * Q.eval (lam i)) * q.eval (lam i)) := by
          ring
        _ = sixNodeNodalWeight lam i *
              (-Q.eval (lam i) * r.eval (lam i) -
                C * K.eval (lam i) * q.eval (lam i)) := by
          rw [hKR, hPQ]
          ring
        _ = sixNodeNodalWeight lam i * S.eval (lam i) := by
          simp only [S, Polynomial.eval_neg, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C]
          ring
    _ = 0 := hSsum

/-- Clearing the fixed-sheet denominators converts the rational mass
variation into the denominator-free `K p Q^2` sum. -/
theorem sixNode_fixedSheet_mass_denominator_clearing
    {lam : Fin 6 → ℝ} {P Q K p : Polynomial ℝ} {C : ℝ}
    (hC : C ≠ 0)
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C) :
    C ^ 2 *
        (∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
          p.eval (lam i) / P.eval (lam i) ^ 2) =
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        p.eval (lam i) * Q.eval (lam i) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hfixedEval := congrArg
    (fun F : Polynomial ℝ ↦ F.eval (lam i)) hfixed
  simp only [Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C] at hfixedEval
  rw [sixNodeNodalPolynomial_eval_node] at hfixedEval
  have hPQ : P.eval (lam i) * Q.eval (lam i) = C := by
    simpa using hfixedEval
  have hPne : P.eval (lam i) ≠ 0 := by
    have hprod : P.eval (lam i) * Q.eval (lam i) ≠ 0 := by
      rw [hPQ]
      exact hC
    exact (mul_ne_zero_iff.mp hprod).1
  have hratio : C ^ 2 / P.eval (lam i) ^ 2 = Q.eval (lam i) ^ 2 := by
    apply (div_eq_iff (pow_ne_zero 2 hPne)).2
    calc
      C ^ 2 = (P.eval (lam i) * Q.eval (lam i)) ^ 2 := by rw [hPQ]
      _ = Q.eval (lam i) ^ 2 * P.eval (lam i) ^ 2 := by ring
  rw [show C ^ 2 *
      (sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) /
        P.eval (lam i) ^ 2) =
      sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) *
        (C ^ 2 / P.eval (lam i) ^ 2) by ring]
  rw [hratio]

/-- Rational mass preservation for any clean cubic split. This is the exact
identity needed to show that the split variation preserves the norm/energy
coordinate in the linearized factor identity. -/
theorem sixNode_cubicSplit_mass_sum_zero
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K u R r p q : Polynomial ℝ} {C : ℝ}
    (hC : C ≠ 0)
    (hQdeg : Q.natDegree ≤ 3)
    (hKdeg : K.natDegree ≤ 2)
    (hrdeg : r.natDegree ≤ 1)
    (hqdeg : q.natDegree ≤ 2)
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C)
    (hdivision : sixNodeNodalPolynomial lam * u = K * R + r)
    (hsplit : Q * p + P * q = R) :
    ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        p.eval (lam i) / P.eval (lam i) ^ 2 = 0 := by
  have hclear := sixNode_cubicSplit_clearedMass_sum_zero hlam
    hQdeg hKdeg hrdeg hqdeg hfixed hdivision hsplit
  have hdenom := sixNode_fixedSheet_mass_denominator_clearing
    hC (K := K) (p := p) hfixed
  have hscaled : C ^ 2 *
      (∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        p.eval (lam i) / P.eval (lam i) ^ 2) = 0 :=
    hdenom.trans hclear
  exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hC)

/-- The unique clean split by the quotient `(D*u) /ₘ K` exists together
with its rational mass-preservation identity. -/
theorem sixNode_existsUnique_massPreservingCubicSplit
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K u : Polynomial ℝ} {C : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hcoprime : IsCoprime P Q)
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hu : u.natDegree ≤ 1)
    (hC : C ≠ 0)
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C) :
    ∃! pq : Polynomial.degreeLT ℝ 3 × Polynomial.degreeLT ℝ 3,
      Q * pq.1.1 + P * pq.2.1 =
          (sixNodeNodalPolynomial lam * u) /ₘ K ∧
        ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
          pq.1.1.eval (lam i) / P.eval (lam i) ^ 2 = 0 := by
  obtain ⟨pq, hpq, hpqUnique⟩ :=
    sixNode_existsUnique_curvatureCubicSplitting hP hQ hcoprime
      (sixNodeNodalPolynomial_isMonicOfDegree lam) hK hu
  have hqdeg : pq.2.1.natDegree ≤ 2 := by
    by_cases hzero : pq.2.1 = 0
    · simp [hzero]
    · have hlt : pq.2.1.natDegree < 3 :=
        (Polynomial.natDegree_lt_iff_degree_lt hzero).2
          (Polynomial.mem_degreeLT.mp pq.2.2)
      omega
  have hrdeg :
      (sixNodeFactorRemainder K
        (sixNodeNodalPolynomial lam * u)).natDegree ≤ 1 :=
    sixNodeFactorRemainder_natDegree_le_one hK
  have hmass :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
          pq.1.1.eval (lam i) / P.eval (lam i) ^ 2 = 0 := by
    apply sixNode_cubicSplit_mass_sum_zero hlam hC
      (by rw [hQ.natDegree_eq]) (by rw [hK.natDegree_eq])
      hrdeg hqdeg hfixed
    · exact sixNode_factorQuotient_remainder_identity K
        (sixNodeNodalPolynomial lam) u
    · exact hpq
  refine ⟨pq, ⟨hpq, hmass⟩, ?_⟩
  intro ab hab
  exact hpqUnique ab hab.1

end

end ProofProject
