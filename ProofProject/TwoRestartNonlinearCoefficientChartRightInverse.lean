module

public import ProofProject.TwoRestartNonlinearCoefficientChart

@[expose] public section


/-!
# Right inverse for the nonlinear coefficient chart

The canonical degree-`r` phase polynomial is orthogonal to the first `r`
monomials. After multiplication by the nodal derivative, its weighted
ordinates therefore lie on one affine line. The two explicit pivot formulas
recover that line's slope and root, and mass one recovers the normalizer.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "CoreWeight" => (fun r : ℕ ↦ (Fin (r + 2) → ℝ))

/-- The canonical weighted ordinates lie on the affine line recovered from
the first two nodes. -/
theorem twoRestartWeightedPhaseOrdinate_eq_recovered_affine
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : CoreWeight r}
    (hdet : (finiteMomentGram r (source.germ.coreRoot q) w).det ≠ 0)
    (hscale : twoRestartRecoveredCoefficientScale source q w
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w) ≠ 0) :
    ∀ i : Fin (r + 2),
      twoRestartWeightedPhaseOrdinate source q w
          (canonicalMonicPolynomial r (source.germ.coreRoot q) w) i =
        twoRestartRecoveredCoefficientScale source q w
            (canonicalMonicPolynomial r (source.germ.coreRoot q) w) *
          (source.germ.coreRoot q i -
            twoRestartRecoveredCoefficientRoot source q w
              (canonicalMonicPolynomial r (source.germ.coreRoot q) w)) := by
  let lam : Fin (r + 2) → ℝ := source.germ.coreRoot q
  let A : ℝ[X] := canonicalMonicPolynomial r lam w
  let ordinate : Fin (r + 2) → ℝ := fun i ↦
    twoRestartWeightedPhaseOrdinate source q w A i
  let scale : ℝ :=
    twoRestartRecoveredCoefficientScale source q w A
  let a : ℝ := twoRestartRecoveredCoefficientRoot source q w A
  let D : ℝ[X] := scalarHopfDelta source.germ.coreRoot q
  let defect : Fin (r + 2) → ℝ := fun i ↦
    ordinate i - scale * (lam i - a)
  have hlam : Function.Injective lam := source.coreRoot_injective_on q hq
  have hdelta (i : Fin (r + 2)) : D.derivative.eval (lam i) ≠ 0 := by
    simpa only [D, lam] using source.core_delta_derivative_ne_zero hq i
  have h01 : lam (1 : Fin (r + 2)) - lam (0 : Fin (r + 2)) ≠ 0 := by
    rw [sub_ne_zero]
    apply hlam.ne
    intro h
    have := congrArg Fin.val h
    norm_num at this
  have hscale' : scale ≠ 0 := by
    simpa only [scale, A, lam] using hscale
  have hdefect0 : defect (0 : Fin (r + 2)) = 0 := by
    dsimp only [defect, a, twoRestartRecoveredCoefficientRoot]
    change ordinate 0 - scale *
      (lam 0 - (lam 0 - ordinate 0 / scale)) = 0
    field_simp [hscale']
    ring
  have hdefect1 : defect (1 : Fin (r + 2)) = 0 := by
    have hscaleFormula :
        scale = (ordinate 1 - ordinate 0) / (lam 1 - lam 0) := by
      rfl
    have hslope : scale * (lam 1 - lam 0) = ordinate 1 - ordinate 0 := by
      rw [hscaleFormula]
      field_simp [h01]
    have hbase : scale * (lam 0 - a) = ordinate 0 := by
      have h := hdefect0
      dsimp only [defect] at h
      exact (sub_eq_zero.mp h).symm
    dsimp only [defect]
    calc
      ordinate 1 - scale * (lam 1 - a) =
          ordinate 1 -
            (scale * (lam 1 - lam 0) + scale * (lam 0 - a)) := by ring
      _ = 0 := by rw [hslope, hbase]; ring
  have hmoment (j : Fin r) :
      ∑ i : Fin (r + 2),
          defect i / D.derivative.eval (lam i) * lam i ^ (j : ℕ) = 0 := by
    have horth := canonicalMonicPolynomial_orthogonal_polynomial
      hdet (q := X ^ (j : ℕ)) (by simpa using j.isLt)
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
    have hlag := sum_eval_div_nodal_derivative_eq_zero lam hlam hRdegree
    have hlag' :
        (∑ i : Fin (r + 2),
          (lam i - a) * lam i ^ (j : ℕ) /
            D.derivative.eval (lam i)) = 0 := by
      simpa [R, D, lam, scalarHopfDelta, Lagrange.nodal, eval_mul,
        eval_sub, eval_X, eval_C, eval_pow] using hlag
    calc
      (∑ i : Fin (r + 2),
          defect i / D.derivative.eval (lam i) * lam i ^ (j : ℕ)) =
          ∑ i : Fin (r + 2),
            (w i * A.eval (lam i) * lam i ^ (j : ℕ) -
              scale * ((lam i - a) * lam i ^ (j : ℕ) /
                D.derivative.eval (lam i))) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [defect, ordinate,
          twoRestartWeightedPhaseOrdinate]
        field_simp [hdelta i]
        ring
      _ = (∑ i : Fin (r + 2),
            w i * A.eval (lam i) * lam i ^ (j : ℕ)) -
          scale * (∑ i : Fin (r + 2),
            (lam i - a) * lam i ^ (j : ℕ) /
              D.derivative.eval (lam i)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 0 := by
        rw [show (∑ i : Fin (r + 2),
              w i * A.eval (lam i) * lam i ^ (j : ℕ)) = 0 by
            simpa only [A, lam, eval_pow, eval_X] using horth,
          hlag']
        ring
  let tailLam : Fin r → ℝ := fun i ↦ lam i.succ.succ
  let tailDefect : Fin r → ℝ := fun i ↦
    defect i.succ.succ / D.derivative.eval (lam i.succ.succ)
  have htailLam : Function.Injective tailLam := by
    intro i j hij
    apply Fin.succ_injective
    apply Fin.succ_injective
    exact hlam hij
  have htailMoment (j : Fin r) :
      ∑ i : Fin r, tailDefect i * tailLam i ^ (j : ℕ) = 0 := by
    have h := hmoment j
    have hdefectSucc0 : defect (Fin.succ 0) = 0 := by
      simpa using hdefect1
    simp only [Fin.sum_univ_succ, hdefect0, hdefectSucc0, zero_div,
      zero_mul, zero_add] at h
    simpa only [tailDefect, tailLam] using h
  have htailZero : tailDefect = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero htailLam
    exact htailMoment
  have hdefect : ∀ i, defect i = 0 := by
    intro i
    refine Fin.cases hdefect0 (fun i ↦ ?_) i
    refine Fin.cases hdefect1 (fun j ↦ ?_) i
    have hj := congrFun htailZero j
    change defect j.succ.succ /
      D.derivative.eval (lam j.succ.succ) = 0 at hj
    field_simp [hdelta j.succ.succ] at hj
    simpa using hj
  intro i
  have hi := hdefect i
  rw [sub_eq_zero] at hi
  simpa only [ordinate, scale, a, A, lam] using hi

/-- The recovered scale cancels the raw denominator pointwise. -/
theorem twoRestartRecoveredCoefficientScale_mul_rawWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : CoreWeight r}
    (hdet : (finiteMomentGram r (source.germ.coreRoot q) w).det ≠ 0)
    (hscale : twoRestartRecoveredCoefficientScale source q w
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w) ≠ 0)
    (hAeval : ∀ i,
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w).eval
        (source.germ.coreRoot q i) ≠ 0)
    (i : Fin (r + 2)) :
    twoRestartRecoveredCoefficientScale source q w
          (canonicalMonicPolynomial r (source.germ.coreRoot q) w) *
        twoRestartPhaseCoefficientRawWeight source q
          (twoRestartRecoveredCoefficientRoot source q w
            (canonicalMonicPolynomial r (source.germ.coreRoot q) w))
          (canonicalMonicPolynomial r (source.germ.coreRoot q) w) i =
      w i := by
  have hdelta := source.core_delta_derivative_ne_zero hq i
  have hord := twoRestartWeightedPhaseOrdinate_eq_recovered_affine
    hq hdet hscale i
  unfold twoRestartWeightedPhaseOrdinate at hord
  unfold twoRestartPhaseCoefficientRawWeight
  rw [div_eq_mul_inv]
  calc
    twoRestartRecoveredCoefficientScale source q w
          (canonicalMonicPolynomial r (source.germ.coreRoot q) w) *
        ((source.germ.coreRoot q i -
            twoRestartRecoveredCoefficientRoot source q w
              (canonicalMonicPolynomial r (source.germ.coreRoot q) w)) *
          ((canonicalMonicPolynomial r (source.germ.coreRoot q) w).eval
              (source.germ.coreRoot q i) *
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i))⁻¹) =
        (twoRestartRecoveredCoefficientScale source q w
            (canonicalMonicPolynomial r (source.germ.coreRoot q) w) *
          (source.germ.coreRoot q i -
            twoRestartRecoveredCoefficientRoot source q w
              (canonicalMonicPolynomial r (source.germ.coreRoot q) w))) *
          ((canonicalMonicPolynomial r (source.germ.coreRoot q) w).eval
              (source.germ.coreRoot q i) *
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i))⁻¹ := by ring
    _ = (w i *
          (canonicalMonicPolynomial r (source.germ.coreRoot q) w).eval
            (source.germ.coreRoot q i) *
          (scalarHopfDelta source.germ.coreRoot q).derivative.eval
            (source.germ.coreRoot q i)) *
        ((canonicalMonicPolynomial r (source.germ.coreRoot q) w).eval
            (source.germ.coreRoot q i) *
          (scalarHopfDelta source.germ.coreRoot q).derivative.eval
            (source.germ.coreRoot q i))⁻¹ := by rw [← hord]
    _ = w i := by
      field_simp [hAeval i, hdelta]
      exact mul_div_cancel_right₀ (w i) (hAeval i)

/-- Mass one identifies the nonlinear coefficient normalizer with the
recovered affine slope. -/
theorem twoRestartRecoveredCoefficientNormalizer_eq_scale
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : CoreWeight r}
    (hdet : (finiteMomentGram r (source.germ.coreRoot q) w).det ≠ 0)
    (hscale : twoRestartRecoveredCoefficientScale source q w
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w) ≠ 0)
    (hAeval : ∀ i,
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hsum : ∑ i, w i = 1) :
    twoRestartPhaseCoefficientNormalizer source q
        (twoRestartRecoveredCoefficientRoot source q w
          (canonicalMonicPolynomial r (source.germ.coreRoot q) w))
        (canonicalMonicPolynomial r (source.germ.coreRoot q) w) =
      twoRestartRecoveredCoefficientScale source q w
        (canonicalMonicPolynomial r (source.germ.coreRoot q) w) := by
  let A := canonicalMonicPolynomial r (source.germ.coreRoot q) w
  let scale := twoRestartRecoveredCoefficientScale source q w A
  let a := twoRestartRecoveredCoefficientRoot source q w A
  have hpoint (i : Fin (r + 2)) :
      scale * twoRestartPhaseCoefficientRawWeight source q a A i =
        w i := by
    simpa only [scale, a, A] using
      twoRestartRecoveredCoefficientScale_mul_rawWeight
        hq hdet hscale hAeval i
  have hsumRaw : scale * (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q a A i) = 1 := by
    rw [Finset.mul_sum]
    simpa only [hpoint] using hsum
  have hsumRawValue :
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q a A i) =
          scale⁻¹ := by
    apply mul_left_cancel₀ (by simpa only [scale, A] using hscale)
    rw [hsumRaw]
    exact (mul_inv_cancel₀ (by simpa only [scale, A] using hscale)).symm
  rw [twoRestartPhaseCoefficientNormalizer]
  change (∑ i : Fin (r + 2),
    twoRestartPhaseCoefficientRawWeight source q a A i)⁻¹ = scale
  rw [hsumRawValue, inv_inv]

/-- Exact right inverse for every regular mass-one core weight. -/
theorem twoRestartPhaseCoefficientChartToWeight_weightToChart
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : Fin (r + 2) → ℝ}
    (hdet : (finiteMomentGram r (source.germ.coreRoot q) w).det ≠ 0)
    (hscale : twoRestartRecoveredCoefficientScale source q w
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w) ≠ 0)
    (hAeval : ∀ i,
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hsum : ∑ i, w i = 1) :
    twoRestartPhaseCoefficientChartToWeight source q
        (twoRestartPhaseWeightToCoefficientChart source q w) = w := by
  have hnormalizer := twoRestartRecoveredCoefficientNormalizer_eq_scale
    hq hdet hscale hAeval hsum
  funext i
  unfold twoRestartPhaseCoefficientChartToWeight
    twoRestartPhaseWeightToCoefficientChart
  rw [show generalMonicPolynomial r
      (generalMonicCoefficients r (source.germ.coreRoot q) w) =
        canonicalMonicPolynomial r (source.germ.coreRoot q) w by rfl]
  rw [twoRestartPhaseCoefficientWeight, hnormalizer]
  exact twoRestartRecoveredCoefficientScale_mul_rawWeight
    hq hdet hscale hAeval i

end

end ProofProject
