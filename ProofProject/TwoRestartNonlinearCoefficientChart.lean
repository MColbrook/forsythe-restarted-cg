module

public import ProofProject.TwoRestartAffineCoordinateReconstruction
public import ProofProject.GeneralSquaredWeightJointAnalyticity

@[expose] public section


/-!
# The arbitrary-restart nonlinear coefficient-to-weight chart

This is the form of the affine nodal identity. A recovery root and a monic
degree-`r` incoming phase polynomial determine normalized weights on the
`r+2` core nodes. On the regular locus the displayed polynomial is exactly
the canonical monic polynomial of those weights. This is the nonlinear
recognition layer needed before constructing the local factor-coordinate
inverse.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- The unnormalised summand in the degree-uniform version of the affine nodal identity. -/
def twoRestartPhaseCoefficientRawWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (A : ℝ[X]) (i : Fin (r + 2)) : ℝ :=
  (source.germ.coreRoot q i - a) /
    (A.eval (source.germ.coreRoot q i) *
      (scalarHopfDelta source.germ.coreRoot q).derivative.eval
        (source.germ.coreRoot q i))

/-- The normalising scalar `nu` in the affine nodal identity. -/
def twoRestartPhaseCoefficientNormalizer
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (A : ℝ[X]) : ℝ :=
  (∑ i : Fin (r + 2),
    twoRestartPhaseCoefficientRawWeight source q a A i)⁻¹

/-- The normalized coefficient-to-weight map on the source's core nodes. -/
def twoRestartPhaseCoefficientWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (A : ℝ[X]) (i : Fin (r + 2)) : ℝ :=
  twoRestartPhaseCoefficientNormalizer source q a A *
    twoRestartPhaseCoefficientRawWeight source q a A i

/-- Every regular coefficient weight has total mass one. -/
theorem twoRestartPhaseCoefficientWeight_sum_eq_one
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]}
    (hraw : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q a A i) ≠ 0) :
    ∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientWeight source q a A i = 1 := by
  rw [show (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientWeight source q a A i) =
      twoRestartPhaseCoefficientNormalizer source q a A *
        ∑ i : Fin (r + 2),
          twoRestartPhaseCoefficientRawWeight source q a A i by
    rw [Finset.mul_sum]
    rfl]
  exact inv_mul_cancel₀ hraw

/-- The affine nodal identity really has `A` as its incoming canonical phase
polynomial. This holds at every restart length on the regular locus. -/
theorem twoRestartPhaseCoefficientPolynomial_eq_canonical
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]}
    (hq : q ∈ source.parameterDomain)
    (hA : IsMonicOfDegree A r)
    (hAeval : ∀ i : Fin (r + 2),
      A.eval (source.germ.coreRoot q i) ≠ 0)
    (hdet : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientWeight source q a A)).det ≠ 0) :
    A = canonicalMonicPolynomial r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientWeight source q a A) := by
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (lt_of_lt_of_le (by norm_num) source.restart_ge_four) hdet hA
  intro j
  let R : ℝ[X] := (X - C a) * X ^ (j : ℕ)
  have hRdegree : R.natDegree < r + 1 := by
    calc
      R.natDegree ≤ (X - C a : ℝ[X]).natDegree +
          (X ^ (j : ℕ) : ℝ[X]).natDegree := by
        dsimp only [R]
        exact natDegree_mul_le
      _ = 1 + (j : ℕ) := by
        rw [natDegree_X_sub_C, natDegree_X_pow]
      _ < r + 1 := by omega
  have hlag := sum_eval_div_nodal_derivative_eq_zero
    (source.germ.coreRoot q) (source.coreRoot_injective_on q hq) hRdegree
  have hlag' :
      (∑ i : Fin (r + 2),
        (source.germ.coreRoot q i - a) *
            source.germ.coreRoot q i ^ (j : ℕ) /
          (scalarHopfDelta source.germ.coreRoot q).derivative.eval
            (source.germ.coreRoot q i)) = 0 := by
    simpa [R, scalarHopfDelta, Lagrange.nodal, eval_mul, eval_sub,
      eval_X, eval_C, eval_pow] using hlag
  rw [show (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientWeight source q a A i *
        A.eval (source.germ.coreRoot q i) *
          source.germ.coreRoot q i ^ (j : ℕ)) =
      twoRestartPhaseCoefficientNormalizer source q a A *
        ∑ i : Fin (r + 2),
          (source.germ.coreRoot q i - a) *
              source.germ.coreRoot q i ^ (j : ℕ) /
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [twoRestartPhaseCoefficientWeight,
      twoRestartPhaseCoefficientRawWeight]
    field_simp [hAeval i]]
  rw [hlag', mul_zero]

/-- On the exact `P` sheet, the nonlinear coefficient chart is the phase weight and its normalizer is `C0`. -/
theorem twoRestartPhaseCoefficientWeight_P_eq_phaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    twoRestartPhaseCoefficientNormalizer source q a (source.P q) =
        source.C0 ∧
      twoRestartPhaseCoefficientWeight source q a (source.P q) =
        twoRestartPhasePWeight source q a := by
  have hC0 : source.C0 ≠ 0 := source.C0_pos.ne'
  have hprod (i : Fin (r + 2)) :
      (source.P q).eval (source.germ.coreRoot q i) *
          (source.Q q).eval (source.germ.coreRoot q i) = source.C0 := by
    let x := source.germ.coreRoot q i
    have heval := congrArg (fun p : ℝ[X] ↦ p.eval x)
      (source.factorization_on q hq)
    have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval x = 0 := by
      unfold scalarHopfDelta
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [x]
    simp only [eval_sub, eval_mul, eval_C, hdelta, zero_mul] at heval
    simpa only [x] using sub_eq_zero.mp heval
  have hPne (i : Fin (r + 2)) :
      (source.P q).eval (source.germ.coreRoot q i) ≠ 0 := by
    intro hzero
    have hp := hprod i
    rw [hzero, zero_mul] at hp
    exact hC0 hp.symm
  have hraw (i : Fin (r + 2)) :
      source.C0 *
          twoRestartPhaseCoefficientRawWeight source q a
            (source.P q) i =
        twoRestartPhasePWeight source q a i := by
    simp only [twoRestartPhaseCoefficientRawWeight,
      twoRestartPhasePWeight, scalarHopfPhaseWeightP]
    rw [← hprod i]
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      ((source.P q).eval (source.germ.coreRoot q i) *
            (source.Q q).eval (source.germ.coreRoot q i)) *
          ((source.germ.coreRoot q i - a) *
            (((scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i))⁻¹ *
              ((source.P q).eval (source.germ.coreRoot q i))⁻¹)) =
        ((source.P q).eval (source.germ.coreRoot q i) *
            ((source.P q).eval (source.germ.coreRoot q i))⁻¹) *
          ((source.germ.coreRoot q i - a) *
            (source.Q q).eval (source.germ.coreRoot q i) *
              ((scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i))⁻¹) := by ring
      _ = (source.germ.coreRoot q i - a) *
          (source.Q q).eval (source.germ.coreRoot q i) *
            ((scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i))⁻¹ := by
        rw [mul_inv_cancel₀ (hPne i), one_mul]
  have hsumP := twoRestartPhasePWeight_sum source hq a
  have hsumRaw : source.C0 *
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q a
          (source.P q) i) = 1 := by
    rw [Finset.mul_sum]
    simpa only [hraw] using hsumP
  have hsumRawValue :
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q a
          (source.P q) i) = source.C0⁻¹ := by
    apply mul_left_cancel₀ hC0
    rw [hsumRaw]
    exact (mul_inv_cancel₀ hC0).symm
  have hnormalizer :
      twoRestartPhaseCoefficientNormalizer source q a (source.P q) =
        source.C0 := by
    rw [twoRestartPhaseCoefficientNormalizer, hsumRawValue]
    exact inv_inv source.C0
  refine ⟨hnormalizer, ?_⟩
  funext i
  rw [twoRestartPhaseCoefficientWeight, hnormalizer]
  exact hraw i

/-- The symmetric `Q`-sheet specialization of the nonlinear coefficient
chart. -/
theorem twoRestartPhaseCoefficientWeight_Q_eq_phaseQ
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    twoRestartPhaseCoefficientNormalizer source q a (source.Q q) =
        source.C0 ∧
      twoRestartPhaseCoefficientWeight source q a (source.Q q) =
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
  have hC0 : source.C0 ≠ 0 := source.C0_pos.ne'
  have hprod (i : Fin (r + 2)) :
      (source.P q).eval (source.germ.coreRoot q i) *
          (source.Q q).eval (source.germ.coreRoot q i) = source.C0 := by
    let x := source.germ.coreRoot q i
    have heval := congrArg (fun p : ℝ[X] ↦ p.eval x)
      (source.factorization_on q hq)
    have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval x = 0 := by
      unfold scalarHopfDelta
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [x]
    simp only [eval_sub, eval_mul, eval_C, hdelta, zero_mul] at heval
    simpa only [x] using sub_eq_zero.mp heval
  have hQne (i : Fin (r + 2)) :
      (source.Q q).eval (source.germ.coreRoot q i) ≠ 0 := by
    intro hzero
    have hp := hprod i
    rw [hzero, mul_zero] at hp
    exact hC0 hp.symm
  have hraw (i : Fin (r + 2)) :
      source.C0 *
          twoRestartPhaseCoefficientRawWeight source q a
            (source.Q q) i =
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i := by
    simp only [twoRestartPhaseCoefficientRawWeight,
      scalarHopfPhaseWeightQ]
    rw [← hprod i]
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      ((source.P q).eval (source.germ.coreRoot q i) *
            (source.Q q).eval (source.germ.coreRoot q i)) *
          ((source.germ.coreRoot q i - a) *
            (((scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i))⁻¹ *
              ((source.Q q).eval (source.germ.coreRoot q i))⁻¹)) =
        ((source.Q q).eval (source.germ.coreRoot q i) *
            ((source.Q q).eval (source.germ.coreRoot q i))⁻¹) *
          ((source.germ.coreRoot q i - a) *
            (source.P q).eval (source.germ.coreRoot q i) *
              ((scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i))⁻¹) := by ring
      _ = (source.germ.coreRoot q i - a) *
          (source.P q).eval (source.germ.coreRoot q i) *
            ((scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i))⁻¹ := by
        rw [mul_inv_cancel₀ (hQne i), one_mul]
  have hsumQ :
      ∑ i : Fin (r + 2),
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i = 1 := by
    let factor := twoRestartScalarFactorAt source q hq
    rw [show (∑ i : Fin (r + 2),
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i) =
        ∑ i : Fin (r + 2),
          factor.phaseWeightQ source.restart_ge_two a i by
      apply Finset.sum_congr rfl
      intro i _
      simp only [factor, ScalarEqualityFactorConfiguration.phaseWeightQ,
        scalarHopfPhaseWeightQ]
      rw [twoRestartScalarFactorAt_coreRoot source hq i,
        twoRestartScalarFactorAt_delta source hq]
      rfl]
    exact factor.phaseWeightQ_sum_eq_one source.restart_ge_two a
  have hsumRaw : source.C0 *
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q a
          (source.Q q) i) = 1 := by
    rw [Finset.mul_sum]
    simpa only [hraw] using hsumQ
  have hsumRawValue :
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q a
          (source.Q q) i) = source.C0⁻¹ := by
    apply mul_left_cancel₀ hC0
    rw [hsumRaw]
    exact (mul_inv_cancel₀ hC0).symm
  have hnormalizer :
      twoRestartPhaseCoefficientNormalizer source q a (source.Q q) =
        source.C0 := by
    rw [twoRestartPhaseCoefficientNormalizer, hsumRawValue]
    exact inv_inv source.C0
  refine ⟨hnormalizer, ?_⟩
  funext i
  rw [twoRestartPhaseCoefficientWeight, hnormalizer]
  exact hraw i

/-! ## An explicit inverse on the regular coefficient locus -/

/-- The weighted nodal ordinate occurring in the affine recovery formula. -/
def twoRestartWeightedPhaseOrdinate
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : Fin (r + 2) → ℝ) (A : ℝ[X])
    (i : Fin (r + 2)) : ℝ :=
  w i * A.eval (source.germ.coreRoot q i) *
    (scalarHopfDelta source.germ.coreRoot q).derivative.eval
      (source.germ.coreRoot q i)

/-- Recover the normalizer as the slope through the first two nodal
ordinates.  The source has at least six core nodes, so these pivots exist. -/
def twoRestartRecoveredCoefficientScale
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : Fin (r + 2) → ℝ) (A : ℝ[X]) : ℝ :=
  (twoRestartWeightedPhaseOrdinate source q w A 1 -
      twoRestartWeightedPhaseOrdinate source q w A 0) /
    (source.germ.coreRoot q 1 - source.germ.coreRoot q 0)

/-- Recover the root from the intercept of the same affine nodal law. -/
def twoRestartRecoveredCoefficientRoot
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : Fin (r + 2) → ℝ) (A : ℝ[X]) : ℝ :=
  source.germ.coreRoot q 0 -
    twoRestartWeightedPhaseOrdinate source q w A 0 /
      twoRestartRecoveredCoefficientScale source q w A

/-- Clearing the displayed denominators gives an exact affine nodal
law. -/
theorem twoRestartPhaseCoefficientWeight_ordinate
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]} (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      A.eval (source.germ.coreRoot q i) ≠ 0)
    (i : Fin (r + 2)) :
    twoRestartWeightedPhaseOrdinate source q
        (twoRestartPhaseCoefficientWeight source q a A) A i =
      twoRestartPhaseCoefficientNormalizer source q a A *
        (source.germ.coreRoot q i - a) := by
  have hdelta := source.core_delta_derivative_ne_zero hq i
  unfold twoRestartWeightedPhaseOrdinate
    twoRestartPhaseCoefficientWeight
    twoRestartPhaseCoefficientRawWeight
  field_simp [hAeval i, hdelta]

/-- The explicit slope formula recovers the coefficient normalizer. -/
theorem twoRestartRecoveredCoefficientScale_coefficientWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]} (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      A.eval (source.germ.coreRoot q i) ≠ 0) :
    twoRestartRecoveredCoefficientScale source q
        (twoRestartPhaseCoefficientWeight source q a A) A =
      twoRestartPhaseCoefficientNormalizer source q a A := by
  have hroot : source.germ.coreRoot q (1 : Fin (r + 2)) ≠
      source.germ.coreRoot q (0 : Fin (r + 2)) := by
    apply (source.coreRoot_injective_on q hq).ne
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  rw [twoRestartRecoveredCoefficientScale,
    twoRestartPhaseCoefficientWeight_ordinate hq hAeval 1,
    twoRestartPhaseCoefficientWeight_ordinate hq hAeval 0]
  field_simp [sub_ne_zero.mpr hroot]
  ring

/-- On the regular normalized locus, the explicit intercept formula recovers
the original recovery root. -/
theorem twoRestartRecoveredCoefficientRoot_coefficientWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]} (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      A.eval (source.germ.coreRoot q i) ≠ 0)
    (hraw : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q a A i) ≠ 0) :
    twoRestartRecoveredCoefficientRoot source q
        (twoRestartPhaseCoefficientWeight source q a A) A = a := by
  have hnormalizer :
      twoRestartPhaseCoefficientNormalizer source q a A ≠ 0 :=
    inv_ne_zero hraw
  rw [twoRestartRecoveredCoefficientRoot,
    twoRestartPhaseCoefficientWeight_ordinate hq hAeval 0,
    twoRestartRecoveredCoefficientScale_coefficientWeight hq hAeval]
  field_simp [hnormalizer]
  ring

/-- Lower coefficients of the canonical monic encoding are literal. -/
@[simp] theorem twoRestart_generalMonicPolynomial_coeff_fin
    {r : ℕ} (c : Fin r → ℝ) (j : Fin r) :
    (generalMonicPolynomial r c).coeff (j : ℕ) = c j := by
  rw [generalMonicPolynomial, coeff_add]
  have hj : (X ^ r : ℝ[X]).coeff (j : ℕ) = 0 := by
    rw [coeff_X_pow, if_neg]
    exact Nat.ne_of_lt j.isLt
  rw [hj, zero_add, finsetSum_coeff]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp only [coeff_C_mul, coeff_X_pow]
    rw [if_neg]
    · ring
    · intro hcoe
      apply hkj
      exact Fin.ext hcoe.symm
  · simp

/-- Recovery root together with the lower coefficients of the incoming
monic phase polynomial. -/
abbrev TwoRestartPhaseCoefficientState (r : ℕ) :=
  ℝ × (Fin r → ℝ)

/-- The coefficient state of the displayed `P` phase at a chosen recovery
root. -/
def twoRestartPhaseCoefficientBase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) : TwoRestartPhaseCoefficientState r :=
  (a, fun j : Fin r ↦ (source.P q).coeff (j : ℕ))

/-- A monic polynomial is recovered from its lower coefficient vector in
every positive degree. -/
theorem twoRestart_generalMonicPolynomial_lowerCoefficients_eq
    {r : ℕ} {P : ℝ[X]} (hr : 0 < r) (hP : IsMonicOfDegree P r) :
    generalMonicPolynomial r (fun j : Fin r ↦ P.coeff (j : ℕ)) = P := by
  have hG := generalMonicPolynomial_isMonicOfDegree hr
    (fun j : Fin r ↦ P.coeff (j : ℕ))
  apply Polynomial.ext
  intro n
  by_cases hn : n < r
  · let j : Fin r := ⟨n, hn⟩
    change (generalMonicPolynomial r
      (fun j : Fin r ↦ P.coeff (j : ℕ))).coeff (j : ℕ) =
        P.coeff (j : ℕ)
    exact twoRestart_generalMonicPolynomial_coeff_fin _ _
  by_cases heq : n = r
  · subst n
    exact ((isMonicOfDegree_iff _ r).mp hG).2.trans
      ((isMonicOfDegree_iff _ r).mp hP).2.symm
  · have hrn : r < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq.trans_lt hrn),
      coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt hrn)]

/-- The nonlinear coefficient chart in finite-dimensional state
coordinates. -/
def twoRestartPhaseCoefficientChartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) :
    Fin (r + 2) → ℝ :=
  twoRestartPhaseCoefficientWeight source q c.1
    (generalMonicPolynomial r c.2)

/-- Explicit inverse of the coefficient chart on its regular image. -/
def twoRestartPhaseWeightToCoefficientChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : Fin (r + 2) → ℝ) :
    TwoRestartPhaseCoefficientState r :=
  let A := canonicalMonicPolynomial r (source.germ.coreRoot q) w
  (twoRestartRecoveredCoefficientRoot source q w A,
    generalMonicCoefficients r (source.germ.coreRoot q) w)

/-- The nonlinear coefficient chart reconstructs the exact displayed
`P`-phase weight at every regular source parameter. -/
theorem twoRestartPhaseCoefficientChartToWeight_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    twoRestartPhaseCoefficientChartToWeight source q
        (twoRestartPhaseCoefficientBase source q a) =
      twoRestartPhasePWeight source q a := by
  unfold twoRestartPhaseCoefficientChartToWeight
    twoRestartPhaseCoefficientBase
  rw [twoRestart_generalMonicPolynomial_lowerCoefficients_eq
    (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
    (source.P_monic_on q hq)]
  exact (twoRestartPhaseCoefficientWeight_P_eq_phaseP source hq a).2

/-- The source's retained positive phase is a positive point of the nonlinear coefficient chart. -/
theorem twoRestartPhaseCoefficientChartToWeight_base_pos
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) :
    0 < twoRestartPhaseCoefficientChartToWeight source source.parameter
      (twoRestartPhaseCoefficientBase source source.parameter
        (source.germ.recovery source.parameter)) i := by
  rw [twoRestartPhaseCoefficientChartToWeight_base source
    source.parameter_mem]
  exact source.phaseP_pos i

/-- The positive coefficient-chart base has a nonsingular degree-`r`
moment Gram matrix. -/
theorem twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (finiteMomentGram r (source.germ.coreRoot source.parameter)
      (twoRestartPhaseCoefficientChartToWeight source source.parameter
        (twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter)))).det ≠ 0 := by
  rw [twoRestartPhaseCoefficientChartToWeight_base source
    source.parameter_mem]
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (source.germ.coreRoot source.parameter)
    (twoRestartPhasePWeight source source.parameter
      (source.germ.recovery source.parameter))
    (Fin.castAdd 2)
  · exact (source.coreRoot_injective_on source.parameter source.parameter_mem).comp
      (Fin.castAdd_injective r 2)
  · exact fun i ↦ (source.phaseP_pos i).le
  · exact fun j ↦ source.phaseP_pos _

/-- The source `P` polynomial does not vanish at a regular core node. -/
theorem SpectralElevatableHopfConfiguration.core_P_eval_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    (source.P q).eval (source.germ.coreRoot q i) ≠ 0 := by
  have hprod :
      (source.P q).eval (source.germ.coreRoot q i) *
          (source.Q q).eval (source.germ.coreRoot q i) = source.C0 := by
    let x := source.germ.coreRoot q i
    have heval := congrArg (fun p : ℝ[X] ↦ p.eval x)
      (source.factorization_on q hq)
    have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval x = 0 := by
      unfold scalarHopfDelta
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [x]
    simp only [eval_sub, eval_mul, eval_C, hdelta, zero_mul] at heval
    simpa only [x] using sub_eq_zero.mp heval
  intro hzero
  rw [hzero, zero_mul] at hprod
  exact source.C0_pos.ne' hprod.symm

/-- The raw normalizer denominator is nonzero on the exact `P` sheet. -/
theorem twoRestartPhaseCoefficientRawWeight_P_sum_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q a
        (source.P q) i) ≠ 0 := by
  have hn :=
    (twoRestartPhaseCoefficientWeight_P_eq_phaseP source hq a).1
  unfold twoRestartPhaseCoefficientNormalizer at hn
  intro hzero
  have hinv :
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q a
          (source.P q) i)⁻¹ = 0 := by simp [hzero]
  rw [hn] at hinv
  exact source.C0_pos.ne' hinv

/-- The explicit inverse is a left inverse of the nonlinear coefficient
chart on every regular coefficient point. -/
theorem twoRestartPhaseWeightToCoefficientChart_chartToWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {c : TwoRestartPhaseCoefficientState r}
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hraw : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c.1
        (generalMonicPolynomial r c.2) i) ≠ 0)
    (hdet : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0) :
    twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartPhaseCoefficientChartToWeight source q c) = c := by
  let A := generalMonicPolynomial r c.2
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  have hA : IsMonicOfDegree A r :=
    generalMonicPolynomial_isMonicOfDegree
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2
  have hpoly : A = canonicalMonicPolynomial r (source.germ.coreRoot q) w :=
    twoRestartPhaseCoefficientPolynomial_eq_canonical
      hq hA hAeval hdet
  have hroot :
      twoRestartRecoveredCoefficientRoot source q w
          (canonicalMonicPolynomial r (source.germ.coreRoot q) w) = c.1 := by
    rw [← hpoly]
    exact twoRestartRecoveredCoefficientRoot_coefficientWeight
      hq hAeval hraw
  have hcoeff :
      generalMonicCoefficients r (source.germ.coreRoot q) w = c.2 := by
    funext j
    have hp := congrArg (fun p : ℝ[X] ↦ p.coeff (j : ℕ)) hpoly
    simpa only [A, canonicalMonicPolynomial,
      twoRestart_generalMonicPolynomial_coeff_fin] using hp.symm
  exact Prod.ext hroot hcoeff

/-- At the retained positive `P` phase, the explicit nonlinear decoder and
encoder are an exact inverse pair. -/
theorem twoRestartPhaseWeightToCoefficientChart_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartPhaseWeightToCoefficientChart source source.parameter
        (twoRestartPhaseCoefficientChartToWeight source source.parameter
          (twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter))) =
      twoRestartPhaseCoefficientBase source source.parameter
        (source.germ.recovery source.parameter) := by
  apply twoRestartPhaseWeightToCoefficientChart_chartToWeight
    source.parameter_mem
  · intro i
    change (generalMonicPolynomial r
      (fun j : Fin r ↦ (source.P source.parameter).coeff (j : ℕ))).eval
        (source.germ.coreRoot source.parameter i) ≠ 0
    rw [twoRestart_generalMonicPolynomial_lowerCoefficients_eq
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (source.P_monic_on source.parameter source.parameter_mem)]
    exact source.core_P_eval_ne_zero source.parameter_mem i
  · change (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source source.parameter
        (source.germ.recovery source.parameter)
        (generalMonicPolynomial r
          (fun j : Fin r ↦ (source.P source.parameter).coeff (j : ℕ))) i) ≠ 0
    rw [twoRestart_generalMonicPolynomial_lowerCoefficients_eq
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (source.P_monic_on source.parameter source.parameter_mem)]
    exact twoRestartPhaseCoefficientRawWeight_P_sum_ne_zero source
      source.parameter_mem (source.germ.recovery source.parameter)
  · exact twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero source

/-! ## Analyticity of both explicit directions -/

/-- The forward nonlinear coefficient chart is analytic at every point where
its displayed evaluation and normalization denominators are nonzero. -/
theorem twoRestartPhaseCoefficientChartToWeight_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {c : TwoRestartPhaseCoefficientState r}
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hraw : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c.1
        (generalMonicPolynomial r c.2) i) ≠ 0) :
    AnalyticAt ℝ (twoRestartPhaseCoefficientChartToWeight source q) c := by
  have hdelta (i : Fin (r + 2)) :
      (scalarHopfDelta source.germ.coreRoot q).derivative.eval
        (source.germ.coreRoot q i) ≠ 0 :=
    source.core_delta_derivative_ne_zero hq i
  have heval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun x : TwoRestartPhaseCoefficientState r ↦
        (generalMonicPolynomial r x.2).eval
          (source.germ.coreRoot q i)) c := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun x : TwoRestartPhaseCoefficientState r ↦ x.2 j) c := by
      change AnalyticAt ℝ (proj ∘ fun x ↦ x.2) c
      exact (proj.analyticAt c.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  have hrawAnalytic (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun x : TwoRestartPhaseCoefficientState r ↦
        twoRestartPhaseCoefficientRawWeight source q x.1
          (generalMonicPolynomial r x.2) i) c := by
    unfold twoRestartPhaseCoefficientRawWeight
    exact (analyticAt_const.sub analyticAt_fst).div
      ((heval i).mul analyticAt_const)
      (mul_ne_zero (hAeval i) (hdelta i))
  have hsumAnalytic : AnalyticAt ℝ
      (fun x : TwoRestartPhaseCoefficientState r ↦
        ∑ i : Fin (r + 2),
          twoRestartPhaseCoefficientRawWeight source q x.1
            (generalMonicPolynomial r x.2) i) c :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hrawAnalytic i
  have hnormalizer : AnalyticAt ℝ
      (fun x : TwoRestartPhaseCoefficientState r ↦
        twoRestartPhaseCoefficientNormalizer source q x.1
          (generalMonicPolynomial r x.2)) c := by
    unfold twoRestartPhaseCoefficientNormalizer
    exact hsumAnalytic.inv hraw
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℝ
    (fun x : TwoRestartPhaseCoefficientState r ↦
      twoRestartPhaseCoefficientNormalizer source q x.1
          (generalMonicPolynomial r x.2) *
        twoRestartPhaseCoefficientRawWeight source q x.1
          (generalMonicPolynomial r x.2) i) c
  exact hnormalizer.mul (hrawAnalytic i)

/-- The explicit coefficient decoder is analytic wherever the moment solve
and recovered slope are nonsingular. -/
theorem twoRestartPhaseWeightToCoefficientChart_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {w : Fin (r + 2) → ℝ}
    (hdet : (finiteMomentGram r (source.germ.coreRoot q) w).det ≠ 0)
    (hscale : twoRestartRecoveredCoefficientScale source q w
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w) ≠ 0) :
    AnalyticAt ℝ (twoRestartPhaseWeightToCoefficientChart source q) w := by
  let lam := source.germ.coreRoot q
  have hlam (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun _ : (Fin (r + 2) → ℝ) ↦ lam i) w := analyticAt_const
  have hw (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun v : Fin (r + 2) → ℝ ↦ v i) w := by
    let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact proj.analyticAt w
  have hcoeff : AnalyticAt ℝ
      (fun v : Fin (r + 2) → ℝ ↦
        generalMonicCoefficients r lam v) w :=
    analyticAt_generalMonicCoefficients_comp r
      (fun _ : (Fin (r + 2) → ℝ) ↦ lam) (fun v ↦ v)
      hlam hw hdet
  have heval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun v : Fin (r + 2) → ℝ ↦
        (canonicalMonicPolynomial r lam v).eval (lam i)) w :=
    analyticAt_canonicalMonicPolynomial_comp_eval r
      (fun _ : (Fin (r + 2) → ℝ) ↦ lam) (fun v ↦ v)
      (fun _ ↦ lam i) hlam hw analyticAt_const hdet
  have hord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun v : Fin (r + 2) → ℝ ↦
        twoRestartWeightedPhaseOrdinate source q v
          (canonicalMonicPolynomial r lam v) i) w := by
    unfold twoRestartWeightedPhaseOrdinate
    exact ((hw i).mul (heval i)).mul analyticAt_const
  have hscaleAnalytic : AnalyticAt ℝ
      (fun v : Fin (r + 2) → ℝ ↦
        twoRestartRecoveredCoefficientScale source q v
          (canonicalMonicPolynomial r lam v)) w := by
    unfold twoRestartRecoveredCoefficientScale
    exact ((hord 1).sub (hord 0)).div_const
  have hrootAnalytic : AnalyticAt ℝ
      (fun v : Fin (r + 2) → ℝ ↦
        twoRestartRecoveredCoefficientRoot source q v
          (canonicalMonicPolynomial r lam v)) w := by
    unfold twoRestartRecoveredCoefficientRoot
    exact analyticAt_const.sub ((hord 0).div hscaleAnalytic hscale)
  exact hrootAnalytic.prod hcoeff

end

end ProofProject
