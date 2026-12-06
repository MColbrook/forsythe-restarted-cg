module

public import Mathlib

@[expose] public section


/-!
# Five-node second-kind order geometry

This module treats the precise output of the Jacobi-minor/second-kind
interlacing theorem needed in the five-node branch. Mathlib presently has no
theorem which turns positivity of a finite spectral measure into this strict
interlacing statement, so that implication is *not* asserted
here.

Instead, `FiveNodeSecondKindOrder` records just the two possible orders of the
two common second-kind zeros. `FiveNodeCubicLowerGapPattern` and
`FiveNodeCubicUpperGapPattern` record the corresponding strict root-gap
location of a monic cubic. Everything after those boundary hypotheses is
elementary exact algebra: a uniform separation of the two second-kind zeros,
the endpoint derivative signs of the completed nodal polynomial, positivity
of the product of the two cubics on the pivot interval, and exclusion of a
neutral external node from that interval.
-/

open scoped BigOperators
open Set Polynomial

namespace ProofProject

/-- Strict order of five real spectral nodes. -/
def FiveNodeStrictOrder (lam : Fin 5 → ℝ) : Prop :=
  lam 0 < lam 1 ∧ lam 1 < lam 2 ∧ lam 2 < lam 3 ∧ lam 3 < lam 4

/--
The exact two-way order conclusion supplied by strict second-kind
interlacing at a positive five-node fixed pair.

The `lower` branch has pivot interval `(lam 1, lam 2)` and the other
second-kind zero above it.  The `upper` branch has pivot interval
`(lam 2, lam 3)` and the other zero below it.
-/
inductive FiveNodeSecondKindOrder (lam : Fin 5 → ℝ) (theta alpha : ℝ) : Prop
  | lower
      (theta_left : lam 1 < theta)
      (theta_right : theta < lam 2)
      (alpha_left : lam 2 < alpha)
      (alpha_right : alpha < lam 4)
  | upper
      (theta_left : lam 2 < theta)
      (theta_right : theta < lam 3)
      (alpha_left : lam 0 < alpha)
      (alpha_right : alpha < lam 2)

namespace FiveNodeSecondKindOrder

theorem alpha_mem_extreme_interval
    {lam : Fin 5 → ℝ} {theta alpha : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (h : FiveNodeSecondKindOrder lam theta alpha) :
    alpha ∈ Ioo (lam 0) (lam 4) := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  cases h with
  | lower htl htr hal har => exact ⟨lt_trans (lt_trans h01 h12) hal, har⟩
  | upper htl htr hal har => exact ⟨hal, lt_trans har (lt_trans h23 h34)⟩

theorem theta_ne_alpha
    {lam : Fin 5 → ℝ} {theta alpha : ℝ}
    (h : FiveNodeSecondKindOrder lam theta alpha) : theta ≠ alpha := by
  cases h with
  | lower htl htr hal har => exact ne_of_lt (lt_trans htr hal)
  | upper htl htr hal har => exact ne_of_gt (lt_trans har htl)

/--
There is a positive separation, uniform over the *closed* pivot interval,
between `alpha` and every possible pivot value.  The explicit gap is the
distance from `alpha` to the adjacent pivot endpoint.
-/
theorem exists_uniform_closed_pivot_separation
    {lam : Fin 5 → ℝ} {theta alpha : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (h : FiveNodeSecondKindOrder lam theta alpha) :
    ∃ ell r g0 : ℝ,
      theta ∈ Ioo ell r ∧
      alpha ∈ Ioo (lam 0) (lam 4) ∧
      alpha ∉ Icc ell r ∧
      0 < g0 ∧
      ∀ x ∈ Icc ell r, g0 ≤ |alpha - x| := by
  have halpha := alpha_mem_extreme_interval hord h
  cases h with
  | lower htl htr hal har =>
      refine ⟨lam 1, lam 2, alpha - lam 2, ⟨htl, htr⟩, halpha, ?_,
        sub_pos.mpr hal, ?_⟩
      · intro hmem
        exact (not_le_of_gt hal) hmem.2
      · intro x hx
        rcases hx with ⟨hxl, hxr⟩
        rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hxr hal))]
        linarith
  | upper htl htr hal har =>
      refine ⟨lam 2, lam 3, lam 2 - alpha, ⟨htl, htr⟩, halpha, ?_,
        sub_pos.mpr har, ?_⟩
      · intro hmem
        exact (not_le_of_gt har) hmem.1
      · intro x hx
        rcases hx with ⟨hxl, hxr⟩
        rw [abs_of_neg (sub_neg.mpr (lt_of_lt_of_le har hxl))]
        linarith

end FiveNodeSecondKindOrder

/-- The monic polynomial whose roots are the five nodes and `alpha`. -/
noncomputable def fiveNodeCompletedNodalPolynomial (lam : Fin 5 → ℝ) (alpha : ℝ) : ℝ[X] :=
  (X - C (lam 0)) * (X - C (lam 1)) * (X - C (lam 2)) *
    (X - C (lam 3)) * (X - C (lam 4)) * (X - C alpha)

theorem fiveNodeCompletedNodalPolynomial_eq_lagrange
    (lam : Fin 5 → ℝ) (alpha : ℝ) :
    fiveNodeCompletedNodalPolynomial lam alpha =
      Lagrange.nodal Finset.univ lam * (X - C alpha) := by
  classical
  simp [fiveNodeCompletedNodalPolynomial, Lagrange.nodal, Fin.prod_univ_succ]
  ring_nf
  simp

theorem fiveNodeCompletedNodal_derivative_eval_one
    (lam : Fin 5 → ℝ) (alpha : ℝ) :
    (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval (lam 1) =
      (lam 1 - lam 0) * (lam 1 - lam 2) * (lam 1 - lam 3) *
        (lam 1 - lam 4) * (lam 1 - alpha) := by
  simp [fiveNodeCompletedNodalPolynomial, Polynomial.derivative_mul]

theorem fiveNodeCompletedNodal_derivative_eval_two
    (lam : Fin 5 → ℝ) (alpha : ℝ) :
    (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval (lam 2) =
      (lam 2 - lam 0) * (lam 2 - lam 1) * (lam 2 - lam 3) *
        (lam 2 - lam 4) * (lam 2 - alpha) := by
  simp [fiveNodeCompletedNodalPolynomial, Polynomial.derivative_mul]

theorem fiveNodeCompletedNodal_derivative_eval_three
    (lam : Fin 5 → ℝ) (alpha : ℝ) :
    (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval (lam 3) =
      (lam 3 - lam 0) * (lam 3 - lam 1) * (lam 3 - lam 2) *
        (lam 3 - lam 4) * (lam 3 - alpha) := by
  simp [fiveNodeCompletedNodalPolynomial, Polynomial.derivative_mul]

theorem fiveNodeCompletedNodal_lower_left_derivative_pos
    {lam : Fin 5 → ℝ} {alpha : ℝ}
    (hord : FiveNodeStrictOrder lam) (halpha : lam 2 < alpha) :
    0 < (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval (lam 1) := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rw [fiveNodeCompletedNodal_derivative_eval_one]
  have h10 : 0 < lam 1 - lam 0 := sub_pos.mpr h01
  have h12' : lam 1 - lam 2 < 0 := sub_neg.mpr h12
  have h13 : lam 1 - lam 3 < 0 := sub_neg.mpr (lt_trans h12 h23)
  have h14 : lam 1 - lam 4 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans h12 h23) h34)
  have h1a : lam 1 - alpha < 0 := sub_neg.mpr (lt_trans h12 halpha)
  have h₁ : (lam 1 - lam 0) * (lam 1 - lam 2) < 0 :=
    mul_neg_of_pos_of_neg h10 h12'
  have h₂ : 0 < (lam 1 - lam 0) * (lam 1 - lam 2) * (lam 1 - lam 3) :=
    mul_pos_of_neg_of_neg h₁ h13
  have h₃ :
      (lam 1 - lam 0) * (lam 1 - lam 2) * (lam 1 - lam 3) *
        (lam 1 - lam 4) < 0 := mul_neg_of_pos_of_neg h₂ h14
  exact mul_pos_of_neg_of_neg h₃ h1a

theorem fiveNodeCompletedNodal_lower_right_derivative_neg
    {lam : Fin 5 → ℝ} {alpha : ℝ}
    (hord : FiveNodeStrictOrder lam) (halpha : lam 2 < alpha) :
    (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval (lam 2) < 0 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rw [fiveNodeCompletedNodal_derivative_eval_two]
  have h20 : 0 < lam 2 - lam 0 := sub_pos.mpr (lt_trans h01 h12)
  have h21 : 0 < lam 2 - lam 1 := sub_pos.mpr h12
  have h23' : lam 2 - lam 3 < 0 := sub_neg.mpr h23
  have h24 : lam 2 - lam 4 < 0 := sub_neg.mpr (lt_trans h23 h34)
  have h2a : lam 2 - alpha < 0 := sub_neg.mpr halpha
  have h₁ : 0 < (lam 2 - lam 0) * (lam 2 - lam 1) := mul_pos h20 h21
  have h₂ :
      (lam 2 - lam 0) * (lam 2 - lam 1) * (lam 2 - lam 3) < 0 :=
    mul_neg_of_pos_of_neg h₁ h23'
  have h₃ : 0 <
      (lam 2 - lam 0) * (lam 2 - lam 1) * (lam 2 - lam 3) *
        (lam 2 - lam 4) := mul_pos_of_neg_of_neg h₂ h24
  exact mul_neg_of_pos_of_neg h₃ h2a

theorem fiveNodeCompletedNodal_upper_left_derivative_pos
    {lam : Fin 5 → ℝ} {alpha : ℝ}
    (hord : FiveNodeStrictOrder lam) (halpha : alpha < lam 2) :
    0 < (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval (lam 2) := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rw [fiveNodeCompletedNodal_derivative_eval_two]
  have h20 : 0 < lam 2 - lam 0 := sub_pos.mpr (lt_trans h01 h12)
  have h21 : 0 < lam 2 - lam 1 := sub_pos.mpr h12
  have h23' : lam 2 - lam 3 < 0 := sub_neg.mpr h23
  have h24 : lam 2 - lam 4 < 0 := sub_neg.mpr (lt_trans h23 h34)
  have h2a : 0 < lam 2 - alpha := sub_pos.mpr halpha
  have h₁ : 0 < (lam 2 - lam 0) * (lam 2 - lam 1) := mul_pos h20 h21
  have h₂ :
      (lam 2 - lam 0) * (lam 2 - lam 1) * (lam 2 - lam 3) < 0 :=
    mul_neg_of_pos_of_neg h₁ h23'
  have h₃ : 0 <
      (lam 2 - lam 0) * (lam 2 - lam 1) * (lam 2 - lam 3) *
        (lam 2 - lam 4) := mul_pos_of_neg_of_neg h₂ h24
  exact mul_pos h₃ h2a

theorem fiveNodeCompletedNodal_upper_right_derivative_neg
    {lam : Fin 5 → ℝ} {alpha : ℝ}
    (hord : FiveNodeStrictOrder lam) (halpha : alpha < lam 2) :
    (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval (lam 3) < 0 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rw [fiveNodeCompletedNodal_derivative_eval_three]
  have h30 : 0 < lam 3 - lam 0 :=
    sub_pos.mpr (lt_trans (lt_trans h01 h12) h23)
  have h31 : 0 < lam 3 - lam 1 := sub_pos.mpr (lt_trans h12 h23)
  have h32 : 0 < lam 3 - lam 2 := sub_pos.mpr h23
  have h34' : lam 3 - lam 4 < 0 := sub_neg.mpr h34
  have h3a : 0 < lam 3 - alpha := sub_pos.mpr (lt_trans halpha h23)
  have h₁ : 0 < (lam 3 - lam 0) * (lam 3 - lam 1) := mul_pos h30 h31
  have h₂ : 0 <
      (lam 3 - lam 0) * (lam 3 - lam 1) * (lam 3 - lam 2) := mul_pos h₁ h32
  have h₃ :
      (lam 3 - lam 0) * (lam 3 - lam 1) * (lam 3 - lam 2) *
        (lam 3 - lam 4) < 0 := mul_neg_of_pos_of_neg h₂ h34'
  exact mul_neg_of_neg_of_pos h₃ h3a

/-- The endpoint derivative signs selected by the interlacing branch. -/
theorem fiveNodeSecondKind_endpoint_derivative_signs
    {lam : Fin 5 → ℝ} {theta alpha : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (h : FiveNodeSecondKindOrder lam theta alpha) :
    ∃ ell r : ℝ,
      theta ∈ Ioo ell r ∧
      0 < (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval ell ∧
      (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval r < 0 := by
  cases h with
  | lower htl htr hal har =>
      exact ⟨lam 1, lam 2, ⟨htl, htr⟩,
        fiveNodeCompletedNodal_lower_left_derivative_pos hord hal,
        fiveNodeCompletedNodal_lower_right_derivative_neg hord hal⟩
  | upper htl htr hal har =>
      exact ⟨lam 2, lam 3, ⟨htl, htr⟩,
        fiveNodeCompletedNodal_upper_left_derivative_pos hord har,
        fiveNodeCompletedNodal_upper_right_derivative_neg hord har⟩

/-- A monic cubic with one root in each of the three lower-branch gaps. -/
def FiveNodeCubicLowerGapPattern (lam : Fin 5 → ℝ) (P : ℝ[X]) : Prop :=
  ∃ a b c : ℝ,
    P = (X - C a) * (X - C b) * (X - C c) ∧
    a ∈ Ioo (lam 0) (lam 1) ∧
    b ∈ Ioo (lam 2) (lam 3) ∧
    c ∈ Ioo (lam 3) (lam 4)

/-- A monic cubic with one root in each of the three upper-branch gaps. -/
def FiveNodeCubicUpperGapPattern (lam : Fin 5 → ℝ) (P : ℝ[X]) : Prop :=
  ∃ a b c : ℝ,
    P = (X - C a) * (X - C b) * (X - C c) ∧
    a ∈ Ioo (lam 0) (lam 1) ∧
    b ∈ Ioo (lam 1) (lam 2) ∧
    c ∈ Ioo (lam 3) (lam 4)

/-- In the lower branch, strict interlacing says that `alpha` lies between
the second and third roots of the cubic. -/
def FiveNodeCubicLowerSecondKindInterlacing
    (lam : Fin 5 → ℝ) (alpha : ℝ) (P : ℝ[X]) : Prop :=
  ∃ a b c : ℝ,
    P = (X - C a) * (X - C b) * (X - C c) ∧
    a ∈ Ioo (lam 0) (lam 1) ∧
    b ∈ Ioo (lam 2) (lam 3) ∧
    c ∈ Ioo (lam 3) (lam 4) ∧
    b < alpha ∧ alpha < c

/-- In the upper branch, strict interlacing says that `alpha` lies between
the first and second roots of the cubic. -/
def FiveNodeCubicUpperSecondKindInterlacing
    (lam : Fin 5 → ℝ) (alpha : ℝ) (P : ℝ[X]) : Prop :=
  ∃ a b c : ℝ,
    P = (X - C a) * (X - C b) * (X - C c) ∧
    a ∈ Ioo (lam 0) (lam 1) ∧
    b ∈ Ioo (lam 1) (lam 2) ∧
    c ∈ Ioo (lam 3) (lam 4) ∧
    a < alpha ∧ alpha < b

theorem lowerSecondKindInterlacing.toGapPattern
    {lam : Fin 5 → ℝ} {alpha : ℝ} {P : ℝ[X]}
    (hP : FiveNodeCubicLowerSecondKindInterlacing lam alpha P) :
    FiveNodeCubicLowerGapPattern lam P := by
  rcases hP with ⟨a, b, c, hfac, ha, hb, hc, hba, hac⟩
  exact ⟨a, b, c, hfac, ha, hb, hc⟩

theorem upperSecondKindInterlacing.toGapPattern
    {lam : Fin 5 → ℝ} {alpha : ℝ} {P : ℝ[X]}
    (hP : FiveNodeCubicUpperSecondKindInterlacing lam alpha P) :
    FiveNodeCubicUpperGapPattern lam P := by
  rcases hP with ⟨a, b, c, hfac, ha, hb, hc, hab, hab'⟩
  exact ⟨a, b, c, hfac, ha, hb, hc⟩

/--
The strict-interlacing predicate for the five-node Jacobi minor.
The declarations below derive their conclusions from this predicate.
-/
inductive FiveNodeCommonSecondKindInterlacing
    (lam : Fin 5 → ℝ) (theta alpha : ℝ) (P Q : ℝ[X]) : Prop
  | lower
      (theta_left : lam 1 < theta)
      (theta_right : theta < lam 2)
      (P_interlaces : FiveNodeCubicLowerSecondKindInterlacing lam alpha P)
      (Q_interlaces : FiveNodeCubicLowerSecondKindInterlacing lam alpha Q)
  | upper
      (theta_left : lam 2 < theta)
      (theta_right : theta < lam 3)
      (P_interlaces : FiveNodeCubicUpperSecondKindInterlacing lam alpha P)
      (Q_interlaces : FiveNodeCubicUpperSecondKindInterlacing lam alpha Q)

namespace FiveNodeCommonSecondKindInterlacing

theorem toSecondKindOrder
    {lam : Fin 5 → ℝ} {theta alpha : ℝ} {P Q : ℝ[X]}
    (h : FiveNodeCommonSecondKindInterlacing lam theta alpha P Q) :
    FiveNodeSecondKindOrder lam theta alpha := by
  cases h with
  | lower htl htr hP hQ =>
      rcases hP with ⟨a, b, c, hfac, ha, hb, hc, hba, hac⟩
      exact FiveNodeSecondKindOrder.lower htl htr (lt_trans hb.1 hba)
        (lt_trans hac hc.2)
  | upper htl htr hP hQ =>
      rcases hP with ⟨a, b, c, hfac, ha, hb, hc, hab, hab'⟩
      exact FiveNodeSecondKindOrder.upper htl htr (lt_trans ha.1 hab)
        (lt_trans hab' hb.2)

end FiveNodeCommonSecondKindInterlacing

theorem cubic_pos_on_lower_pivot
    {lam : Fin 5 → ℝ} {P : ℝ[X]}
    (hP : FiveNodeCubicLowerGapPattern lam P) :
    ∀ t ∈ Ioo (lam 1) (lam 2), 0 < P.eval t := by
  rintro t ht
  rcases hP with ⟨a, b, c, rfl, ha, hb, hc⟩
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hta : 0 < t - a := sub_pos.mpr (lt_trans ha.2 ht.1)
  have htb : t - b < 0 := sub_neg.mpr (lt_trans ht.2 hb.1)
  have htc : t - c < 0 :=
    sub_neg.mpr (lt_trans ht.2 (lt_trans hb.1 (lt_trans hb.2 hc.1)))
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hta htb) htc

theorem cubic_neg_on_upper_pivot
    {lam : Fin 5 → ℝ} {P : ℝ[X]}
    (hP : FiveNodeCubicUpperGapPattern lam P) :
    ∀ t ∈ Ioo (lam 2) (lam 3), P.eval t < 0 := by
  rintro t ht
  rcases hP with ⟨a, b, c, rfl, ha, hb, hc⟩
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hta : 0 < t - a :=
    sub_pos.mpr (lt_trans (lt_trans ha.2 hb.1) (lt_trans hb.2 ht.1))
  have htb : 0 < t - b := sub_pos.mpr (lt_trans hb.2 ht.1)
  have htc : t - c < 0 := sub_neg.mpr (lt_trans ht.2 hc.1)
  exact mul_neg_of_pos_of_neg (mul_pos hta htb) htc

theorem cubic_neg_at_alpha_of_lowerSecondKindInterlacing
    {lam : Fin 5 → ℝ} {alpha : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : FiveNodeCubicLowerSecondKindInterlacing lam alpha P) :
    P.eval alpha < 0 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rcases hP with ⟨a, b, c, rfl, ha, hb, hc, hba, hac⟩
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  have haa : 0 < alpha - a :=
    sub_pos.mpr (lt_trans ha.2 (lt_trans h12 (lt_trans hb.1 hba)))
  have hab : 0 < alpha - b := sub_pos.mpr hba
  have hac' : alpha - c < 0 := sub_neg.mpr hac
  exact mul_neg_of_pos_of_neg (mul_pos haa hab) hac'

theorem cubic_pos_at_alpha_of_upperSecondKindInterlacing
    {lam : Fin 5 → ℝ} {alpha : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : FiveNodeCubicUpperSecondKindInterlacing lam alpha P) :
    0 < P.eval alpha := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rcases hP with ⟨a, b, c, rfl, ha, hb, hc, haa, hab⟩
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  have haa' : 0 < alpha - a := sub_pos.mpr haa
  have hab' : alpha - b < 0 := sub_neg.mpr hab
  have hac : alpha - c < 0 :=
    sub_neg.mpr (lt_trans hab (lt_trans hb.2 (lt_trans h23 hc.1)))
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg haa' hab') hac

theorem cubic_product_pos_on_lower_pivot
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]}
    (hP : FiveNodeCubicLowerGapPattern lam P)
    (hQ : FiveNodeCubicLowerGapPattern lam Q) :
    ∀ t ∈ Ioo (lam 1) (lam 2), 0 < P.eval t * Q.eval t := by
  intro t ht
  exact mul_pos (cubic_pos_on_lower_pivot hP t ht)
    (cubic_pos_on_lower_pivot hQ t ht)

theorem cubic_product_pos_on_upper_pivot
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]}
    (hP : FiveNodeCubicUpperGapPattern lam P)
    (hQ : FiveNodeCubicUpperGapPattern lam Q) :
    ∀ t ∈ Ioo (lam 2) (lam 3), 0 < P.eval t * Q.eval t := by
  intro t ht
  exact mul_pos_of_neg_of_neg (cubic_neg_on_upper_pivot hP t ht)
    (cubic_neg_on_upper_pivot hQ t ht)

/-- A node satisfying `P(h) Q(h) = -C`, for `C > 0`, cannot lie where
the cubic product is positive. -/
theorem neutral_external_not_mem_of_product_pos
    {P Q : ℝ[X]} {ell r h C0 : ℝ}
    (hC0 : 0 < C0)
    (hprod : ∀ t ∈ Ioo ell r, 0 < P.eval t * Q.eval t)
    (hneutral : P.eval h * Q.eval h = -C0) :
    h ∉ Ioo ell r := by
  intro hh
  have hp := hprod h hh
  rw [hneutral] at hp
  linarith

theorem neutral_external_not_mem_lower_pivot
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]} {h C0 : ℝ}
    (hP : FiveNodeCubicLowerGapPattern lam P)
    (hQ : FiveNodeCubicLowerGapPattern lam Q)
    (hC0 : 0 < C0)
    (hneutral : P.eval h * Q.eval h = -C0) :
    h ∉ Ioo (lam 1) (lam 2) :=
  neutral_external_not_mem_of_product_pos hC0
    (cubic_product_pos_on_lower_pivot hP hQ) hneutral

theorem neutral_external_not_mem_upper_pivot
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]} {h C0 : ℝ}
    (hP : FiveNodeCubicUpperGapPattern lam P)
    (hQ : FiveNodeCubicUpperGapPattern lam Q)
    (hC0 : 0 < C0)
    (hneutral : P.eval h * Q.eval h = -C0) :
    h ∉ Ioo (lam 2) (lam 3) :=
  neutral_external_not_mem_of_product_pos hC0
    (cubic_product_pos_on_upper_pivot hP hQ) hneutral

theorem cubic_secondKind_ratio_neg_lower
    {lam : Fin 5 → ℝ} {theta alpha : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (htheta : theta ∈ Ioo (lam 1) (lam 2))
    (hP : FiveNodeCubicLowerSecondKindInterlacing lam alpha P) :
    P.eval theta / P.eval alpha < 0 :=
  div_neg_of_pos_of_neg
    (cubic_pos_on_lower_pivot
      (lowerSecondKindInterlacing.toGapPattern hP) theta htheta)
    (cubic_neg_at_alpha_of_lowerSecondKindInterlacing hord hP)

theorem cubic_secondKind_ratio_neg_upper
    {lam : Fin 5 → ℝ} {theta alpha : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (htheta : theta ∈ Ioo (lam 2) (lam 3))
    (hP : FiveNodeCubicUpperSecondKindInterlacing lam alpha P) :
    P.eval theta / P.eval alpha < 0 :=
  div_neg_of_neg_of_pos
    (cubic_neg_on_upper_pivot
      (upperSecondKindInterlacing.toGapPattern hP) theta htheta)
    (cubic_pos_at_alpha_of_upperSecondKindInterlacing hord hP)

namespace FiveNodeCommonSecondKindInterlacing

theorem uniform_closed_pivot_separation
    {lam : Fin 5 → ℝ} {theta alpha : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (h : FiveNodeCommonSecondKindInterlacing lam theta alpha P Q) :
    ∃ ell r g0 : ℝ,
      theta ∈ Ioo ell r ∧
      alpha ∈ Ioo (lam 0) (lam 4) ∧
      alpha ∉ Icc ell r ∧
      0 < g0 ∧
      ∀ x ∈ Icc ell r, g0 ≤ |alpha - x| :=
  FiveNodeSecondKindOrder.exists_uniform_closed_pivot_separation hord
    h.toSecondKindOrder

theorem endpoint_derivative_signs
    {lam : Fin 5 → ℝ} {theta alpha : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (h : FiveNodeCommonSecondKindInterlacing lam theta alpha P Q) :
    ∃ ell r : ℝ,
      theta ∈ Ioo ell r ∧
      0 < (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval ell ∧
      (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval r < 0 :=
  fiveNodeSecondKind_endpoint_derivative_signs hord h.toSecondKindOrder

theorem cubic_ratios_neg
    {lam : Fin 5 → ℝ} {theta alpha : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (h : FiveNodeCommonSecondKindInterlacing lam theta alpha P Q) :
    P.eval theta / P.eval alpha < 0 ∧ Q.eval theta / Q.eval alpha < 0 := by
  cases h with
  | lower htl htr hP hQ =>
      exact ⟨cubic_secondKind_ratio_neg_lower hord ⟨htl, htr⟩ hP,
        cubic_secondKind_ratio_neg_lower hord ⟨htl, htr⟩ hQ⟩
  | upper htl htr hP hQ =>
      exact ⟨cubic_secondKind_ratio_neg_upper hord ⟨htl, htr⟩ hP,
        cubic_secondKind_ratio_neg_upper hord ⟨htl, htr⟩ hQ⟩

/-- The neutral-node exclusion with the correct pivot interval selected by
the common strict-interlacing branch. -/
theorem neutral_external_not_mem_pivot
    {lam : Fin 5 → ℝ} {theta alpha h C0 : ℝ} {P Q : ℝ[X]}
    (hgeom : FiveNodeCommonSecondKindInterlacing lam theta alpha P Q)
    (hC0 : 0 < C0)
    (hneutral : P.eval h * Q.eval h = -C0) :
    ∃ ell r : ℝ, theta ∈ Ioo ell r ∧ h ∉ Ioo ell r := by
  cases hgeom with
  | lower htl htr hP hQ =>
      exact ⟨lam 1, lam 2, ⟨htl, htr⟩,
        neutral_external_not_mem_lower_pivot
          (lowerSecondKindInterlacing.toGapPattern hP)
          (lowerSecondKindInterlacing.toGapPattern hQ)
          hC0 hneutral⟩
  | upper htl htr hP hQ =>
      exact ⟨lam 2, lam 3, ⟨htl, htr⟩,
        neutral_external_not_mem_upper_pivot
          (upperSecondKindInterlacing.toGapPattern hP)
          (upperSecondKindInterlacing.toGapPattern hQ)
          hC0 hneutral⟩

end FiveNodeCommonSecondKindInterlacing

end ProofProject
