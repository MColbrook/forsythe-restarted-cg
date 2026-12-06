module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-!
# The scalar cone estimate in the five-node one-crossing argument

This module treats the elementary domination step in the barrier estimate. The
normal return has a positive coefficient in the old normal and a common
positive coefficient in the total one-sided neutral mass. Its remaining
terms have the anisotropic size

`A² + |A| E + E² + |zeta| E`.

On a sufficiently small cone this remainder cannot reverse the selected
half-line. Keeping this estimate separate means that the orbit
analytic work only has to identify the two first derivatives and establish
the displayed Taylor bound.
-/

namespace ProofProject

noncomputable section

/-- The anisotropic remainder is absorbed by the two positive linear
terms on a sufficiently small nonnegative cone. -/
theorem fiveNode_oneSidedNormal_nonneg_of_remainder_bound
    {A E zeta R kappa remainder returned r₀ k₀ C delta : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hAdelta : A ≤ delta) (hEdelta : E ≤ delta)
    (hzeta : |zeta| ≤ delta)
    (hR : r₀ ≤ R) (hkappa : k₀ ≤ kappa) (hC : 0 ≤ C)
    (hsmallR : 2 * C * delta ≤ r₀)
    (hsmallK : 2 * C * delta ≤ k₀)
    (hremainder :
      |remainder| ≤
        C * (A ^ 2 + |A| * E + E ^ 2 + |zeta| * E))
    (hreturned : returned = R * A + kappa * E + remainder) :
    0 ≤ returned := by
  have hdelta : 0 ≤ delta := hA.trans hAdelta
  have hAsq : A ^ 2 ≤ delta * A := by
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hAdelta)]
  have hAE : |A| * E ≤ delta * A := by
    rw [abs_of_nonneg hA]
    have := mul_le_mul_of_nonneg_left hEdelta hA
    nlinarith
  have hEsq : E ^ 2 ≤ delta * E := by
    nlinarith [mul_nonneg hE (sub_nonneg.mpr hEdelta)]
  have hzetaE : |zeta| * E ≤ delta * E :=
    mul_le_mul_of_nonneg_right hzeta hE
  have hshape :
      A ^ 2 + |A| * E + E ^ 2 + |zeta| * E ≤
        2 * delta * (A + E) := by
    calc
      A ^ 2 + |A| * E + E ^ 2 + |zeta| * E ≤
          delta * A + delta * A + delta * E + delta * E := by
        gcongr
      _ = 2 * delta * (A + E) := by ring
  have hremUpper : |remainder| ≤
      (2 * C * delta) * A + (2 * C * delta) * E := by
    calc
      |remainder| ≤
          C * (A ^ 2 + |A| * E + E ^ 2 + |zeta| * E) := hremainder
      _ ≤ C * (2 * delta * (A + E)) :=
        mul_le_mul_of_nonneg_left hshape hC
      _ = (2 * C * delta) * A + (2 * C * delta) * E := by ring
  have hremLower :
      -((2 * C * delta) * A + (2 * C * delta) * E) ≤ remainder :=
    neg_le_of_abs_le hremUpper
  have hlinearA : (2 * C * delta) * A ≤ R * A :=
    (mul_le_mul_of_nonneg_right (hsmallR.trans hR) hA)
  have hlinearE : (2 * C * delta) * E ≤ kappa * E :=
    (mul_le_mul_of_nonneg_right (hsmallK.trans hkappa) hE)
  rw [hreturned]
  linarith

/-- Strict form: if either selected normal or the total one-sided neutral
mass is positive, the returned normal lies strictly inside the same cone. -/
theorem fiveNode_oneSidedNormal_pos_of_remainder_bound
    {A E zeta R kappa remainder returned r₀ k₀ C delta : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hAdelta : A ≤ delta) (hEdelta : E ≤ delta)
    (hzeta : |zeta| ≤ delta)
    (hR : r₀ ≤ R) (hkappa : k₀ ≤ kappa) (hC : 0 ≤ C)
    (hsmallR : 2 * C * delta < r₀)
    (hsmallK : 2 * C * delta < k₀)
    (hremainder :
      |remainder| ≤
        C * (A ^ 2 + |A| * E + E ^ 2 + |zeta| * E))
    (hreturned : returned = R * A + kappa * E + remainder)
    (hnonzero : 0 < A ∨ 0 < E) :
    0 < returned := by
  have hdelta : 0 ≤ delta := hA.trans hAdelta
  have hAsq : A ^ 2 ≤ delta * A := by
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hAdelta)]
  have hAE : |A| * E ≤ delta * A := by
    rw [abs_of_nonneg hA]
    have := mul_le_mul_of_nonneg_left hEdelta hA
    nlinarith
  have hEsq : E ^ 2 ≤ delta * E := by
    nlinarith [mul_nonneg hE (sub_nonneg.mpr hEdelta)]
  have hzetaE : |zeta| * E ≤ delta * E :=
    mul_le_mul_of_nonneg_right hzeta hE
  have hshape :
      A ^ 2 + |A| * E + E ^ 2 + |zeta| * E ≤
        2 * delta * (A + E) := by
    calc
      A ^ 2 + |A| * E + E ^ 2 + |zeta| * E ≤
          delta * A + delta * A + delta * E + delta * E := by
        gcongr
      _ = 2 * delta * (A + E) := by ring
  have hremUpper : |remainder| ≤
      (2 * C * delta) * A + (2 * C * delta) * E := by
    calc
      |remainder| ≤
          C * (A ^ 2 + |A| * E + E ^ 2 + |zeta| * E) := hremainder
      _ ≤ C * (2 * delta * (A + E)) :=
        mul_le_mul_of_nonneg_left hshape hC
      _ = (2 * C * delta) * A + (2 * C * delta) * E := by ring
  have hremLower :
      -((2 * C * delta) * A + (2 * C * delta) * E) ≤ remainder :=
    neg_le_of_abs_le hremUpper
  have hRA : r₀ * A ≤ R * A :=
    mul_le_mul_of_nonneg_right hR hA
  have hkE : k₀ * E ≤ kappa * E :=
    mul_le_mul_of_nonneg_right hkappa hE
  have hstrictLinear :
      (2 * C * delta) * A + (2 * C * delta) * E <
        r₀ * A + k₀ * E := by
    rcases hnonzero with hApos | hEpos
    · have hAstrict := mul_lt_mul_of_pos_right hsmallR hApos
      have hEle := mul_le_mul_of_nonneg_right hsmallK.le hE
      linarith
    · have hAle := mul_le_mul_of_nonneg_right hsmallR.le hA
      have hEstrict := mul_lt_mul_of_pos_right hsmallK hEpos
      linarith
  rw [hreturned]
  linarith

/-- Finite-mode form of the closed half-line barrier.  It is the form used
for the actual external spectrum: every oriented coefficient has the same
positive lower bound, but the coefficients need not be equal. -/
theorem fiveNode_oneSidedNormal_nonneg_of_finite_forcing
    {ι : Type*} [Fintype ι]
    {A zeta R remainder returned r₀ k₀ C delta : ℝ}
    {E kappa : ι → ℝ}
    (hA : 0 ≤ A) (hE : ∀ i, 0 ≤ E i)
    (hAdelta : A ≤ delta) (hEdelta : (∑ i, E i) ≤ delta)
    (hzeta : |zeta| ≤ delta)
    (hR : r₀ ≤ R) (hkappa : ∀ i, k₀ ≤ kappa i) (hC : 0 ≤ C)
    (hsmallR : 2 * C * delta ≤ r₀)
    (hsmallK : 2 * C * delta ≤ k₀)
    (hremainder :
      |remainder| ≤ C *
        (A ^ 2 + |A| * (∑ i, E i) + (∑ i, E i) ^ 2 +
          |zeta| * (∑ i, E i)))
    (hreturned :
      returned = R * A + (∑ i, kappa i * E i) + remainder) :
    0 ≤ returned := by
  have hEtot : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ ↦ hE i
  have hforce : k₀ * (∑ i, E i) ≤ ∑ i, kappa i * E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hkappa i) (hE i)
  have hlower : 0 ≤ R * A + k₀ * (∑ i, E i) + remainder := by
    exact fiveNode_oneSidedNormal_nonneg_of_remainder_bound
      hA hEtot hAdelta hEdelta hzeta hR (le_refl k₀) hC
      hsmallR hsmallK hremainder rfl
  rw [hreturned]
  linarith

/-- Strict finite-mode barrier. -/
theorem fiveNode_oneSidedNormal_pos_of_finite_forcing
    {ι : Type*} [Fintype ι]
    {A zeta R remainder returned r₀ k₀ C delta : ℝ}
    {E kappa : ι → ℝ}
    (hA : 0 ≤ A) (hE : ∀ i, 0 ≤ E i)
    (hAdelta : A ≤ delta) (hEdelta : (∑ i, E i) ≤ delta)
    (hzeta : |zeta| ≤ delta)
    (hR : r₀ ≤ R) (hkappa : ∀ i, k₀ ≤ kappa i) (hC : 0 ≤ C)
    (hsmallR : 2 * C * delta < r₀)
    (hsmallK : 2 * C * delta < k₀)
    (hremainder :
      |remainder| ≤ C *
        (A ^ 2 + |A| * (∑ i, E i) + (∑ i, E i) ^ 2 +
          |zeta| * (∑ i, E i)))
    (hreturned :
      returned = R * A + (∑ i, kappa i * E i) + remainder)
    (hnonzero : 0 < A ∨ 0 < ∑ i, E i) :
    0 < returned := by
  have hEtot : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ ↦ hE i
  have hforce : k₀ * (∑ i, E i) ≤ ∑ i, kappa i * E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hkappa i) (hE i)
  have hlower : 0 < R * A + k₀ * (∑ i, E i) + remainder := by
    exact fiveNode_oneSidedNormal_pos_of_remainder_bound
      hA hEtot hAdelta hEdelta hzeta hR (le_refl k₀) hC
      hsmallR hsmallK hremainder rfl hnonzero
  rw [hreturned]
  linarith

end

end ProofProject
