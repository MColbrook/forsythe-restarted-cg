module

public import ProofProject.FiveNodeExternalUvarovKernelBridge
public import ProofProject.FiveNodeExternalKernelSigns

@[expose] public section


/-!
# From the returned kernel jet to the normalized affine response

This module isolates the remaining algebra between.
The Christoffel--Darboux identities are used in cross-multiplied form, so no
pointwise division by `t - h` is introduced. Their top two coefficients
determine the degree-five kernel difference. Division by the monic
five-node nodal polynomial then only uses the top two coefficients of the
degree-six numerator, including when lower completion factors collide.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The top two coefficients forced by a degree-three
Christoffel--Darboux identity. -/
theorem fiveNode_cdKernel_top_coefficients
    {P R k : ℝ[X]} {H h : ℝ}
    (hP : P.IsMonicOfDegree 3)
    (hR : R.IsMonicOfDegree 2)
    (hk : k.natDegree ≤ 2)
    (hH : H ≠ 0)
    (hCD :
      C H * (X - C h) * k =
        P * C (R.eval h) - R * C (P.eval h)) :
    k.coeff 2 = R.eval h / H ∧
      k.coeff 1 = (h + P.coeff 2) * (R.eval h / H) - P.eval h / H := by
  have hP3 : P.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
  have hR2 : R.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff R 2).mp hR |>.2
  have hPzero (n : ℕ) (hn : 3 < n) : P.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt hn)
  have hRzero (n : ℕ) (hn : 2 < n) : R.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.natDegree_eq.trans_lt hn)
  have hkzero (n : ℕ) (hn : 2 < n) : k.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hk.trans_lt hn)
  have hcoeff3 := congrArg (fun p : ℝ[X] ↦ p.coeff 3) hCD
  have hcoeff2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hCD
  norm_num [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Polynomial.coeff_X,
    hPzero, hRzero, hkzero, hP3, hR2] at hcoeff3 hcoeff2
  have hk2 : k.coeff 2 = R.eval h / H := by
    apply (eq_div_iff hH).2
    nlinarith [hcoeff3]
  constructor
  · exact hk2
  · rw [hk2] at hcoeff2
    field_simp [hH] at hcoeff2 ⊢
    nlinarith [hcoeff2]

/-- Only the top two terms of a cubic times a quadratic-bounded polynomial
can contribute in degrees five and four. -/
theorem fiveNode_cubic_mul_quadratic_top_coefficients
    {P k : ℝ[X]}
    (hP : P.IsMonicOfDegree 3)
    (hk : k.natDegree ≤ 2) :
    (P * k).coeff 5 = k.coeff 2 ∧
      (P * k).coeff 4 = P.coeff 2 * k.coeff 2 + k.coeff 1 := by
  have hP3 : P.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
  have hPzero (n : ℕ) (hn : 3 < n) : P.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt hn)
  have hkzero (n : ℕ) (hn : 2 < n) : k.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hk.trans_lt hn)
  constructor <;>
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hPzero, hkzero, hP3]

/-- Root response implies the two coefficient identities `s₅,s₄`
without introducing the rational expression at `t = h`. -/
theorem fiveNode_cdDifference_top_coefficients
    {P Q RP RQ kP kQ : ℝ[X]} {HP HQ h : ℝ}
    (hP : P.IsMonicOfDegree 3)
    (hQ : Q.IsMonicOfDegree 3)
    (hRP : RP.IsMonicOfDegree 2)
    (hRQ : RQ.IsMonicOfDegree 2)
    (hkP : kP.natDegree ≤ 2)
    (hkQ : kQ.natDegree ≤ 2)
    (hHP : HP ≠ 0) (hHQ : HQ ≠ 0)
    (hCDP :
      C HP * (X - C h) * kP =
        P * C (RP.eval h) - RP * C (P.eval h))
    (hCDQ :
      C HQ * (X - C h) * kQ =
        Q * C (RQ.eval h) - RQ * C (Q.eval h)) :
    let S := P * kQ - Q * kP
    let s5 := RQ.eval h / HQ - RP.eval h / HP
    S.coeff 5 = s5 ∧
      S.coeff 4 =
        (h + P.coeff 2 + Q.coeff 2) * s5 +
          P.eval h / HP - Q.eval h / HQ := by
  dsimp
  have hkPtop := fiveNode_cdKernel_top_coefficients
    hP hRP hkP hHP hCDP
  have hkQtop := fiveNode_cdKernel_top_coefficients
    hQ hRQ hkQ hHQ hCDQ
  have hPkQ := fiveNode_cubic_mul_quadratic_top_coefficients hP hkQ
  have hQkP := fiveNode_cubic_mul_quadratic_top_coefficients hQ hkP
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
    hPkQ.1, hQkP.1, hPkQ.2, hQkP.2,
    hkPtop.1, hkPtop.2, hkQtop.1, hkQtop.2]
  constructor
  · rfl
  · ring

/-- The affine top-coefficient quotient for division by a monic quintic. -/
def fiveNodeMonicQuinticTopQuotient (D G : ℝ[X]) : ℝ[X] :=
  C (G.coeff 6) * X + C (G.coeff 5 - D.coeff 4 * G.coeff 6)

@[simp]
theorem fiveNodeMonicQuinticTopQuotient_coeff_one (D G : ℝ[X]) :
    (fiveNodeMonicQuinticTopQuotient D G).coeff 1 = G.coeff 6 := by
  simp [fiveNodeMonicQuinticTopQuotient]

@[simp]
theorem fiveNodeMonicQuinticTopQuotient_coeff_zero (D G : ℝ[X]) :
    (fiveNodeMonicQuinticTopQuotient D G).coeff 0 =
      G.coeff 5 - D.coeff 4 * G.coeff 6 := by
  simp [fiveNodeMonicQuinticTopQuotient]

/-- Top coefficients of a monic quintic times an affine-bounded
polynomial. -/
theorem fiveNode_monicQuintic_mul_affine_top_coefficients
    {D T : ℝ[X]}
    (hD : D.IsMonicOfDegree 5)
    (hT : T.natDegree ≤ 1) :
    (D * T).coeff 6 = T.coeff 1 ∧
      (D * T).coeff 5 = D.coeff 4 * T.coeff 1 + T.coeff 0 := by
  have hD5 : D.coeff 5 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 5).mp hD |>.2
  have hDzero (n : ℕ) (hn : 5 < n) : D.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hD.natDegree_eq.trans_lt hn)
  have hTzero (n : ℕ) (hn : 1 < n) : T.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hT.trans_lt hn)
  constructor <;>
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hDzero, hTzero, hD5]

/-- A monic-quintic factorization with a degree-at-most-four remainder is
recovered exactly by the two top coefficients. -/
theorem fiveNodeMonicQuinticTopQuotient_eq_of_factor
    {D G T R : ℝ[X]}
    (hD : D.IsMonicOfDegree 5)
    (hT : T.natDegree ≤ 1)
    (hR : R.natDegree ≤ 4)
    (hfactor : G = D * T + R) :
    fiveNodeMonicQuinticTopQuotient D G = T := by
  have hR5 : R.coeff 5 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hR6 : R.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hmul := fiveNode_monicQuintic_mul_affine_top_coefficients hD hT
  have hG6 : G.coeff 6 = T.coeff 1 := by
    rw [hfactor, Polynomial.coeff_add, hR6, add_zero, hmul.1]
  have hG5 : G.coeff 5 = D.coeff 4 * T.coeff 1 + T.coeff 0 := by
    rw [hfactor, Polynomial.coeff_add, hR5, add_zero, hmul.2]
  apply Polynomial.ext
  intro n
  by_cases h0 : n = 0
  · subst n
    simp [hG5, hG6]
  by_cases h1 : n = 1
  · subst n
    simp [hG6]
  have hn : 1 < n := by omega
  have h1' : 1 ≠ n := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hT.trans_lt hn)]
  simp [fiveNodeMonicQuinticTopQuotient, Polynomial.coeff_X,
    Polynomial.coeff_C, h0, h1']

/-- Consequently the Mathlib monic quotient of a degree-at-most-six
numerator is exactly its top-coefficient affine quotient. -/
theorem fiveNode_divByMonic_quintic_eq_topQuotient
    {D G : ℝ[X]}
    (hD : D.IsMonicOfDegree 5)
    (hG : G.natDegree ≤ 6) :
    G /ₘ D = fiveNodeMonicQuinticTopQuotient D G := by
  let T := G /ₘ D
  let R := G %ₘ D
  have hT : T.natDegree ≤ 1 := by
    dsimp [T]
    rw [Polynomial.natDegree_divByMonic G hD.monic, hD.natDegree_eq]
    omega
  have hR : R.natDegree ≤ 4 := by
    by_cases hz : R = 0
    · simp [hz]
    · have hdegree := Polynomial.degree_modByMonic_lt G hD.monic
      rw [Polynomial.degree_eq_natDegree hz,
        Polynomial.degree_eq_natDegree hD.monic.ne_zero,
        hD.natDegree_eq] at hdegree
      have hnat : R.natDegree < 5 := by
        exact_mod_cast hdegree
      omega
  have hfactor : G = D * T + R := by
    have hdivision := Polynomial.modByMonic_add_div G D
    change R + D * T = G at hdivision
    rw [add_comm] at hdivision
    exact hdivision.symm
  exact (fiveNodeMonicQuinticTopQuotient_eq_of_factor
    hD hT hR hfactor).symm

/-- Scalar multiplication commutes with the degree-six/degree-five monic
quotient.  This restricted form is all that is needed for the Uvarov factor
`4 P(h)`. -/
theorem fiveNode_divByMonic_quintic_C_mul
    {D G : ℝ[X]} (scalar : ℝ)
    (hD : D.IsMonicOfDegree 5)
    (hG : G.natDegree ≤ 6) :
    (C scalar * G) /ₘ D = C scalar * (G /ₘ D) := by
  have hscaled : (C scalar * G).natDegree ≤ 6 :=
    (Polynomial.natDegree_C_mul_le scalar G).trans hG
  rw [fiveNode_divByMonic_quintic_eq_topQuotient hD hscaled,
    fiveNode_divByMonic_quintic_eq_topQuotient hD hG]
  simp only [fiveNodeMonicQuinticTopQuotient,
    Polynomial.coeff_C_mul]
  simp only [map_mul, map_sub]
  ring

/-- The normalized common second-kind polynomial is monic quadratic. -/
theorem fiveNodeNormalizedSecondKind_isMonicOfDegree :
    fiveNodeNormalizedSecondKind.IsMonicOfDegree 2 := by
  exact (Polynomial.isMonicOfDegree_X ℝ).mul
    (Polynomial.isMonicOfDegree_X_sub_one 1)

/-- Every normalized phase chart is monic cubic, independently of its
Jacobi parameters. -/
theorem fiveNodeNormalizedPhaseCubic_isMonicOfDegree
    (a b c : ℝ) :
    (fiveNodeNormalizedPhaseCubic a b c).IsMonicOfDegree 3 := by
  apply ((Polynomial.isMonicOfDegree_X_sub_one a).mul
    fiveNodeNormalizedSecondKind_isMonicOfDegree).sub
  calc
    (C b * (X - C c)).natDegree ≤ (X - C c).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ = 1 := Polynomial.natDegree_X_sub_C c
    _ < 3 := by omega

/-- The preceding polynomial in the normalized chart is monic quadratic. -/
theorem fiveNodeNormalizedPrecedingQuadratic_isMonicOfDegree
    (a b c : ℝ) :
    (fiveNodeNormalizedPrecedingQuadratic a b c).IsMonicOfDegree 2 := by
  apply ((Polynomial.isMonicOfDegree_X_sub_one (1 - c)).mul
    (Polynomial.isMonicOfDegree_X_sub_one a)).sub
  rw [Polynomial.natDegree_C]
  omega

/-- Degree-five coefficient of a product of two monic cubics. -/
theorem fiveNode_monicCubic_mul_monicCubic_coeff_five
    {P Q : ℝ[X]}
    (hP : P.IsMonicOfDegree 3)
    (hQ : Q.IsMonicOfDegree 3) :
    (P * Q).coeff 5 = P.coeff 2 + Q.coeff 2 := by
  have hP3 : P.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
  have hQ3 : Q.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff Q 3).mp hQ |>.2
  have hPzero (n : ℕ) (hn : 3 < n) : P.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt hn)
  have hQzero (n : ℕ) (hn : 3 < n) : Q.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt hn)
  norm_num [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, hPzero, hQzero, hP3, hQ3]

/-- The completed-factor identity fixes the subleading coefficient of the
five-node monic nodal quintic. -/
theorem fiveNode_completedFactor_quintic_coeff_four
    {P Q D : ℝ[X]} {C0 alpha : ℝ}
    (hP : P.IsMonicOfDegree 3)
    (hQ : Q.IsMonicOfDegree 3)
    (hD : D.IsMonicOfDegree 5)
    (hfactor : P * Q - C C0 = D * (X - C alpha)) :
    D.coeff 4 = P.coeff 2 + Q.coeff 2 + alpha := by
  have hD5 : D.coeff 5 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 5).mp hD |>.2
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 5) hfactor
  rw [Polynomial.coeff_sub, Polynomial.coeff_C,
    if_neg (by omega : (5 : ℕ) ≠ 0), sub_zero,
    fiveNode_monicCubic_mul_monicCubic_coeff_five hP hQ,
    Polynomial.coeff_mul_X_sub_C, hD5] at hcoeff
  linarith

/-- Exact bridge in the normalized second-kind chart.

The result assumes only the cross-multiplied CD identities and the actual
completed-factor identity. It identifies the Mathlib monic quotient with
the affine response whose endpoint signs are proved in
`FiveNodeExternalKernelSigns`. The equation `theta + alpha = 1` includes
both choices of which normalized second-kind root is the moving pivot. -/
theorem fiveNode_normalizedExternalResponse_eq_kernelQuotient
    {a b c A B f h C0 theta alpha : ℝ}
    {D kP kQ : ℝ[X]}
    (hD : D.IsMonicOfDegree 5)
    (hHP : fiveNodeNormalizedPrecedingNorm b c ≠ 0)
    (hHQ : fiveNodeNormalizedPrecedingNorm B f ≠ 0)
    (hkP : kP.natDegree ≤ 2)
    (hkQ : kQ.natDegree ≤ 2)
    (hthetaAlpha : theta + alpha = 1)
    (hfactor :
      fiveNodeNormalizedPhaseCubic a b c *
            fiveNodeNormalizedPhaseCubic A B f - C C0 =
        D * (X - C alpha))
    (hCDP :
      C (fiveNodeNormalizedPrecedingNorm b c) * (X - C h) * kP =
        fiveNodeNormalizedPhaseCubic a b c *
            C ((fiveNodeNormalizedPrecedingQuadratic a b c).eval h) -
          fiveNodeNormalizedPrecedingQuadratic a b c *
            C ((fiveNodeNormalizedPhaseCubic a b c).eval h))
    (hCDQ :
      C (fiveNodeNormalizedPrecedingNorm B f) * (X - C h) * kQ =
        fiveNodeNormalizedPhaseCubic A B f *
            C ((fiveNodeNormalizedPrecedingQuadratic A B f).eval h) -
          fiveNodeNormalizedPrecedingQuadratic A B f *
            C ((fiveNodeNormalizedPhaseCubic A B f).eval h)) :
    C (4 * (fiveNodeNormalizedPhaseCubic a b c).eval h) *
        (((X - C theta) *
          (fiveNodeNormalizedPhaseCubic a b c * kQ -
            fiveNodeNormalizedPhaseCubic A B f * kP)) /ₘ D) =
      fiveNodeNormalizedExternalResponse a b c A B f h := by
  let P := fiveNodeNormalizedPhaseCubic a b c
  let Q := fiveNodeNormalizedPhaseCubic A B f
  let RP := fiveNodeNormalizedPrecedingQuadratic a b c
  let RQ := fiveNodeNormalizedPrecedingQuadratic A B f
  let HP := fiveNodeNormalizedPrecedingNorm b c
  let HQ := fiveNodeNormalizedPrecedingNorm B f
  let S := P * kQ - Q * kP
  let G := (X - C theta) * S
  let s5 := RQ.eval h / HQ - RP.eval h / HP
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using fiveNodeNormalizedPhaseCubic_isMonicOfDegree a b c
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using fiveNodeNormalizedPhaseCubic_isMonicOfDegree A B f
  have hRP : RP.IsMonicOfDegree 2 := by
    simpa [RP] using
      fiveNodeNormalizedPrecedingQuadratic_isMonicOfDegree a b c
  have hRQ : RQ.IsMonicOfDegree 2 := by
    simpa [RQ] using
      fiveNodeNormalizedPrecedingQuadratic_isMonicOfDegree A B f
  have htop :
      S.coeff 5 = s5 ∧
        S.coeff 4 =
          (h + P.coeff 2 + Q.coeff 2) * s5 +
            P.eval h / HP - Q.eval h / HQ := by
    exact fiveNode_cdDifference_top_coefficients
      hP hQ hRP hRQ hkP hkQ hHP hHQ
        (by simpa [P, RP, HP] using hCDP)
        (by simpa [Q, RQ, HQ] using hCDQ)
  have hSdeg : S.natDegree ≤ 5 := by
    have hPkQ : (P * kQ).natDegree ≤ 5 := by
      calc
        (P * kQ).natDegree ≤ P.natDegree + kQ.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 2 := Nat.add_le_add hP.natDegree_eq.le hkQ
        _ = 5 := by omega
    have hQkP : (Q * kP).natDegree ≤ 5 := by
      calc
        (Q * kP).natDegree ≤ Q.natDegree + kP.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 2 := Nat.add_le_add hQ.natDegree_eq.le hkP
        _ = 5 := by omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hPkQ hQkP)
  have hGdeg : G.natDegree ≤ 6 := by
    calc
      G.natDegree ≤ (X - C theta).natDegree + S.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 + 5 := by
        rw [Polynomial.natDegree_X_sub_C]
        omega
      _ = 6 := by omega
  have hS6 : S.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hSdeg.trans_lt (by omega))
  have hG6 : G.coeff 6 = S.coeff 5 := by
    have hcoeff := Polynomial.coeff_X_sub_C_mul
      (p := S) (r := theta) (a := 5)
    simpa [G, hS6] using hcoeff
  have hG5 : G.coeff 5 = S.coeff 4 - theta * S.coeff 5 := by
    simpa [G] using (Polynomial.coeff_X_sub_C_mul
      (p := S) (r := theta) (a := 4))
  have hD4 : D.coeff 4 = P.coeff 2 + Q.coeff 2 + alpha := by
    exact fiveNode_completedFactor_quintic_coeff_four hP hQ hD
      (by simpa [P, Q] using hfactor)
  rw [show (X - C theta) *
      (fiveNodeNormalizedPhaseCubic a b c * kQ -
        fiveNodeNormalizedPhaseCubic A B f * kP) = G by rfl,
    fiveNode_divByMonic_quintic_eq_topQuotient hD hGdeg]
  simp only [fiveNodeMonicQuinticTopQuotient]
  rw [hG6, hG5, htop.1, htop.2, hD4]
  dsimp [fiveNodeNormalizedExternalResponse,
    fiveNodeNormalizedExternalResponseSlope]
  change C (4 * P.eval h) *
      (C s5 * X +
        C (((h + P.coeff 2 + Q.coeff 2) * s5 +
              P.eval h / HP - Q.eval h / HQ) - theta * s5 -
            (P.coeff 2 + Q.coeff 2 + alpha) * s5)) =
    C (4 * P.eval h) *
      (C s5 * X +
        C ((h - 1) * s5 + P.eval h / HP - Q.eval h / HQ))
  congr 3
  rw [← hthetaAlpha]
  ring

/-- Composed return-jet bridge. Once `pOut,qOut` have the exact returned
kernel combination from kernel variation--e, their actual five-node completion
quotient is the normalized signed response. -/
theorem fiveNode_normalizedExternalResponse_eq_returnedKernelQuotient
    {a b c A B f h C0 theta alpha : ℝ}
    {D kP kQ pOut qOut : ℝ[X]}
    (hD : D.IsMonicOfDegree 5)
    (hHP : fiveNodeNormalizedPrecedingNorm b c ≠ 0)
    (hHQ : fiveNodeNormalizedPrecedingNorm B f ≠ 0)
    (hkP : kP.natDegree ≤ 2)
    (hkQ : kQ.natDegree ≤ 2)
    (hthetaAlpha : theta + alpha = 1)
    (hfactor :
      fiveNodeNormalizedPhaseCubic a b c *
            fiveNodeNormalizedPhaseCubic A B f - C C0 =
        D * (X - C alpha))
    (hCDP :
      C (fiveNodeNormalizedPrecedingNorm b c) * (X - C h) * kP =
        fiveNodeNormalizedPhaseCubic a b c *
            C ((fiveNodeNormalizedPrecedingQuadratic a b c).eval h) -
          fiveNodeNormalizedPrecedingQuadratic a b c *
            C ((fiveNodeNormalizedPhaseCubic a b c).eval h))
    (hCDQ :
      C (fiveNodeNormalizedPrecedingNorm B f) * (X - C h) * kQ =
        fiveNodeNormalizedPhaseCubic A B f *
            C ((fiveNodeNormalizedPrecedingQuadratic A B f).eval h) -
          fiveNodeNormalizedPrecedingQuadratic A B f *
            C ((fiveNodeNormalizedPhaseCubic A B f).eval h))
    (hreturned :
      fiveNodeNormalizedPhaseCubic a b c * qOut +
          fiveNodeNormalizedPhaseCubic A B f * pOut =
        C (4 * (fiveNodeNormalizedPhaseCubic a b c).eval h) *
          (fiveNodeNormalizedPhaseCubic a b c * kQ -
            fiveNodeNormalizedPhaseCubic A B f * kP)) :
    (((X - C theta) *
        (fiveNodeNormalizedPhaseCubic a b c * qOut +
          fiveNodeNormalizedPhaseCubic A B f * pOut)) /ₘ D) =
      fiveNodeNormalizedExternalResponse a b c A B f h := by
  let P := fiveNodeNormalizedPhaseCubic a b c
  let Q := fiveNodeNormalizedPhaseCubic A B f
  let S := P * kQ - Q * kP
  let G := (X - C theta) * S
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using fiveNodeNormalizedPhaseCubic_isMonicOfDegree a b c
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using fiveNodeNormalizedPhaseCubic_isMonicOfDegree A B f
  have hSdeg : S.natDegree ≤ 5 := by
    have hPkQ : (P * kQ).natDegree ≤ 5 := by
      calc
        (P * kQ).natDegree ≤ P.natDegree + kQ.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 2 := Nat.add_le_add hP.natDegree_eq.le hkQ
        _ = 5 := by omega
    have hQkP : (Q * kP).natDegree ≤ 5 := by
      calc
        (Q * kP).natDegree ≤ Q.natDegree + kP.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 2 := Nat.add_le_add hQ.natDegree_eq.le hkP
        _ = 5 := by omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hPkQ hQkP)
  have hGdeg : G.natDegree ≤ 6 := by
    calc
      G.natDegree ≤ (X - C theta).natDegree + S.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 + 5 := by
        rw [Polynomial.natDegree_X_sub_C]
        omega
      _ = 6 := by omega
  rw [hreturned]
  have hnum :
      (X - C theta) *
          (C (4 * P.eval h) * S) =
        C (4 * P.eval h) * G := by
    dsimp [G]
    ring
  change (((X - C theta) *
      (C (4 * P.eval h) * S)) /ₘ D) = _
  rw [hnum, fiveNode_divByMonic_quintic_C_mul
    (4 * P.eval h) hD hGdeg]
  exact fiveNode_normalizedExternalResponse_eq_kernelQuotient
    hD hHP hHQ hkP hkQ hthetaAlpha hfactor hCDP hCDQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orbit specialization of the preceding bridge. All Uvarov
hypotheses are the exact ones. The only additional local
inputs are the positive-Jacobi chart and its two cross-multiplied CD
identities. -/
theorem threeStep_externalReturnedCompletionResponse_eq_normalized
    {lam w : ι → ℝ} (e : ι)
    {C0 theta alpha a b c A B f : ℝ} {D : ℝ[X]}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwe : w e = 0)
    (hcore : ∀ i, i ≠ e →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam e) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam e) = -C0)
    (hD : D.IsMonicOfDegree 5)
    (hHP : fiveNodeNormalizedPrecedingNorm b c ≠ 0)
    (hHQ : fiveNodeNormalizedPrecedingNorm B f ≠ 0)
    (hthetaAlpha : theta + alpha = 1)
    (hPchart : threeStepWeightPolynomial lam w =
      fiveNodeNormalizedPhaseCubic a b c)
    (hQchart : threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) =
      fiveNodeNormalizedPhaseCubic A B f)
    (hfactor :
      threeStepWeightPolynomial lam w *
            threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) - C C0 =
        D * (X - C alpha))
    (hCDP :
      C (fiveNodeNormalizedPrecedingNorm b c) * (X - C (lam e)) *
          threeStepReproducingKernelPolynomial lam w (lam e) =
        threeStepWeightPolynomial lam w *
            C ((fiveNodeNormalizedPrecedingQuadratic a b c).eval (lam e)) -
          fiveNodeNormalizedPrecedingQuadratic a b c *
            C ((threeStepWeightPolynomial lam w).eval (lam e)))
    (hCDQ :
      C (fiveNodeNormalizedPrecedingNorm B f) * (X - C (lam e)) *
          threeStepNormalizedPartnerReproducingKernel lam w C0 (lam e) =
        threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) *
            C ((fiveNodeNormalizedPrecedingQuadratic A B f).eval (lam e)) -
          fiveNodeNormalizedPrecedingQuadratic A B f *
            C ((threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)).eval (lam e))) :
    let P := threeStepWeightPolynomial lam w
    let Q := threeStepWeightPolynomial lam
      (threeStepUnnormalizedNextWeight lam w)
    let pOut := threeStepWeightPolynomialVariation lam w
      (threeStepExternalReturnedCoreDirection lam w
        (threeStepExternalInsertionDirection w e) C0)
    let qOut := threeStepWeightPolynomialVariation lam
      (threeStepUnnormalizedNextWeight lam w)
      (threeStepExternalReturnedPartnerDirection lam w
        (threeStepExternalInsertionDirection w e) C0)
    (((X - C theta) * (P * qOut + Q * pOut)) /ₘ D) =
      fiveNodeNormalizedExternalResponse a b c A B f (lam e) := by
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam
    (threeStepUnnormalizedNextWeight lam w)
  let kP := threeStepReproducingKernelPolynomial lam w (lam e)
  let kQ := threeStepNormalizedPartnerReproducingKernel lam w C0 (lam e)
  let pOut := threeStepWeightPolynomialVariation lam w
    (threeStepExternalReturnedCoreDirection lam w
      (threeStepExternalInsertionDirection w e) C0)
  let qOut := threeStepWeightPolynomialVariation lam
    (threeStepUnnormalizedNextWeight lam w)
    (threeStepExternalReturnedPartnerDirection lam w
        (threeStepExternalInsertionDirection w e) C0)
  have hkP : kP.natDegree ≤ 2 := by
    exact threeStepReproducingKernelPolynomial_natDegree_le_two
      lam w (lam e)
  have hkQ : kQ.natDegree ≤ 2 := by
    dsimp [kQ, threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two
        lam (threeStepUnnormalizedNextWeight lam w) (lam e))
  have hfactor' :
      fiveNodeNormalizedPhaseCubic a b c *
            fiveNodeNormalizedPhaseCubic A B f - C C0 =
        D * (X - C alpha) := by
    rw [← hPchart, ← hQchart]
    exact hfactor
  have hCDP' :
      C (fiveNodeNormalizedPrecedingNorm b c) * (X - C (lam e)) * kP =
        fiveNodeNormalizedPhaseCubic a b c *
            C ((fiveNodeNormalizedPrecedingQuadratic a b c).eval (lam e)) -
          fiveNodeNormalizedPrecedingQuadratic a b c *
            C ((fiveNodeNormalizedPhaseCubic a b c).eval (lam e)) := by
    rw [← hPchart]
    exact hCDP
  have hCDQ' :
      C (fiveNodeNormalizedPrecedingNorm B f) * (X - C (lam e)) * kQ =
        fiveNodeNormalizedPhaseCubic A B f *
            C ((fiveNodeNormalizedPrecedingQuadratic A B f).eval (lam e)) -
          fiveNodeNormalizedPrecedingQuadratic A B f *
            C ((fiveNodeNormalizedPhaseCubic A B f).eval (lam e)) := by
    rw [← hQchart]
    exact hCDQ
  have hreturned :
      fiveNodeNormalizedPhaseCubic a b c * qOut +
          fiveNodeNormalizedPhaseCubic A B f * pOut =
        C (4 * (fiveNodeNormalizedPhaseCubic a b c).eval (lam e)) *
          (fiveNodeNormalizedPhaseCubic a b c * kQ -
            fiveNodeNormalizedPhaseCubic A B f * kP) := by
    have hjet := threeStep_externalReturnedKernelCombination
      e hC0 hdetP hdetQ hwe hcore hneutral
    simpa [P, Q, kP, kQ, pOut, qOut, hPchart, hQchart] using hjet
  have hquot := fiveNode_normalizedExternalResponse_eq_returnedKernelQuotient
    hD hHP hHQ hkP hkQ hthetaAlpha hfactor' hCDP' hCDQ' hreturned
  simpa [P, Q, pOut, qOut, hPchart, hQchart] using hquot

end

end ProofProject
