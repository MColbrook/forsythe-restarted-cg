module

public import ProofProject.RestartFourCertifiedFixedSheet
public import ProofProject.RestartFourTangentAlgebra
public import ProofProject.CanonicalTranslation

@[expose] public section


/-!
# Moment characterization of the restart-four external kernels

This file supplies the exact algebraic bridge between the displayed
Christoffel--Darboux quotients `restartFourKP`, `restartFourKQ` and the
four-moment Uvarov first jet.  It is independent of the numerical
certificates except for the hypotheses passed to its public lemmas.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

private theorem restartFour_weightP_mul_UP_eq
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hPa : restartFourP.eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (i : Fin 6) :
    restartFourWeightP d q a i *
        (restartFourUP d q a).eval (restartFourCoreRoot d q i) =
      (((restartFourBP d q).eval a / restartFourP.eval a) +
          (restartFourAP d q).eval (restartFourCoreRoot d q i)) /
        (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i) := by
  let x := restartFourCoreRoot d q i
  let pv := restartFourP.eval x
  let qv := (restartFourQ q).eval x
  let dp := (restartFourDelta d q).derivative.eval x
  let s := (restartFourBP d q).eval a / restartFourP.eval a
  have hdp : dp ≠ 0 := by
    exact restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hpq : pv * qv = restartFourC := by
    simpa [x, pv, qv] using restartFour_coreRoot_product_eq_C hfactor i
  have hdelta : (restartFourDelta d q).eval x = 0 := by
    exact restartFourDelta_eval_coreRoot d q i
  have hBP : (restartFourBP d q).eval x =
      -(restartFourAP d q).eval x * pv := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
      (restartFourDelta_eq_AP_mul_P_add_BP d q)
    simp only [eval_add, eval_mul] at h
    change (restartFourDelta d q).eval x =
      (restartFourAP d q).eval x * pv + (restartFourBP d q).eval x at h
    rw [hdelta] at h
    linarith
  have hUP := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
    (restartFourUP_identity (d := d) (q := q) (a := a) hPa)
  simp only [eval_mul, eval_C, eval_sub, eval_X] at hUP
  change restartFourC * (x - a) * (restartFourUP d q a).eval x =
    s * pv - (restartFourBP d q).eval x at hUP
  rw [hBP] at hUP
  change ((x - a) * qv / dp) * (restartFourUP d q a).eval x =
    (s + (restartFourAP d q).eval x) / dp
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hxa' : x - a ≠ 0 := sub_ne_zero.mpr (hxa i)
  field_simp [hdp, hC, hxa'] at hUP ⊢
  apply mul_left_cancel₀ hC
  calc
    restartFourC * ((x - a) * (restartFourUP d q a).eval x * qv) =
        qv * (restartFourC * (x - a) *
          (restartFourUP d q a).eval x) := by ring
    _ = qv * (pv * (s - -(restartFourAP d q).eval x)) := by rw [hUP]
    _ = restartFourC * (s + (restartFourAP d q).eval x) := by
      rw [← hpq]
      ring

private theorem restartFour_weightQ_mul_UQ_eq
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (i : Fin 6) :
    restartFourWeightQ d q a i *
        (restartFourUQ d q a).eval (restartFourCoreRoot d q i) =
      (((restartFourBQ d q).eval a / (restartFourQ q).eval a) +
          (restartFourAQ d q).eval (restartFourCoreRoot d q i)) /
        (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i) := by
  let x := restartFourCoreRoot d q i
  let pv := restartFourP.eval x
  let qv := (restartFourQ q).eval x
  let dp := (restartFourDelta d q).derivative.eval x
  let s := (restartFourBQ d q).eval a / (restartFourQ q).eval a
  have hdp : dp ≠ 0 := by
    exact restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hpq : pv * qv = restartFourC := by
    simpa [x, pv, qv] using restartFour_coreRoot_product_eq_C hfactor i
  have hdelta : (restartFourDelta d q).eval x = 0 := by
    exact restartFourDelta_eval_coreRoot d q i
  have hBQ : (restartFourBQ d q).eval x =
      -(restartFourAQ d q).eval x * qv := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
      (restartFourDelta_eq_AQ_mul_Q_add_BQ d q)
    simp only [eval_add, eval_mul] at h
    change (restartFourDelta d q).eval x =
      (restartFourAQ d q).eval x * qv + (restartFourBQ d q).eval x at h
    rw [hdelta] at h
    linarith
  have hUQ := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
    (restartFourUQ_identity (d := d) (q := q) (a := a) hQa)
  simp only [eval_mul, eval_C, eval_sub, eval_X] at hUQ
  change restartFourC * (x - a) * (restartFourUQ d q a).eval x =
    s * qv - (restartFourBQ d q).eval x at hUQ
  rw [hBQ] at hUQ
  change ((x - a) * pv / dp) * (restartFourUQ d q a).eval x =
    (s + (restartFourAQ d q).eval x) / dp
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hxa' : x - a ≠ 0 := sub_ne_zero.mpr (hxa i)
  field_simp [hdp, hC, hxa'] at hUQ ⊢
  apply mul_left_cancel₀ hC
  calc
    restartFourC * ((x - a) * (restartFourUQ d q a).eval x * pv) =
        pv * (restartFourC * (x - a) *
          (restartFourUQ d q a).eval x) := by ring
    _ = pv * (qv * (s - -(restartFourAQ d q).eval x)) := by rw [hUQ]
    _ = restartFourC * (s + (restartFourAQ d q).eval x) := by
      rw [← hpq]
      ring

/-- The auxiliary polynomial `UP` is the top dual basis vector for the
four monomial moments of the `P`-phase measure. -/
theorem restartFourUP_moment
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hPa : restartFourP.eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (j : Fin 4) :
    ∑ i : Fin 8, restartFourEmbeddedWeightP d q a i *
        (restartFourUP d q a).eval (restartFourSelectedSpectrum d q i) *
        restartFourSelectedSpectrum d q i ^ (j : ℕ) =
      if j = 3 then 1 else 0 := by
  have hpoint (i : Fin 6) := restartFour_weightP_mul_UP_eq
    hfactor hcore hPa hxa i
  let s := (restartFourBP d q).eval a / restartFourP.eval a
  have hreduce :
      (∑ i : Fin 8, restartFourEmbeddedWeightP d q a i *
          (restartFourUP d q a).eval (restartFourSelectedSpectrum d q i) *
          restartFourSelectedSpectrum d q i ^ (j : ℕ)) =
        ∑ i : Fin 6,
          ((s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i)) *
            restartFourCoreRoot d q i ^ (j : ℕ) := by
    simp [restartFourEmbeddedWeightP, restartFourSelectedSpectrum,
      Fin.sum_univ_succ]
    rw [hpoint 0, hpoint 1, hpoint 2, hpoint 3, hpoint 4, hpoint 5]
  rw [hreduce]
  let R (j : ℕ) : Polynomial ℝ :=
    (C s + restartFourAP d q) * X ^ j
  have hR_eval (k : ℕ) (i : Fin 6) :
      (R k).eval (restartFourCoreRoot d q i) =
        (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
          restartFourCoreRoot d q i ^ k := by
    simp [R]
  fin_cases j
  · have hdeg : (R 0).natDegree < 5 := by
      calc
        (R 0).natDegree ≤ (C s + restartFourAP d q).natDegree +
            (X ^ 0 : Polynomial ℝ).natDegree := natDegree_mul_le
        _ ≤ 2 + 0 := Nat.add_le_add
          ((natDegree_add_le _ _).trans (max_le (by simp)
            (restartFourAP_isMonicOfDegree d q).natDegree_eq.le)) (by simp)
        _ = 2 := by norm_num
        _ < 5 := by omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hcore hdeg
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 0 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 0 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 0 = 0 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 0 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hlag'
    simpa using hsum
  · have hdeg : (R 1).natDegree < 5 := by
      calc
        (R 1).natDegree ≤ 2 + 1 := by
          exact (natDegree_mul_le.trans (Nat.add_le_add
            ((natDegree_add_le _ _).trans (max_le (by simp)
              (restartFourAP_isMonicOfDegree d q).natDegree_eq.le))
            (by simp)))
        _ < 5 := by omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hcore hdeg
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 1 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 0 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 1 = 0 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 1 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hlag'
    simpa using hsum
  · have hdeg : (R 2).natDegree < 5 := by
      calc
        (R 2).natDegree ≤ 2 + 2 := by
          exact (natDegree_mul_le.trans (Nat.add_le_add
            ((natDegree_add_le _ _).trans (max_le (by simp)
              (restartFourAP_isMonicOfDegree d q).natDegree_eq.le))
            (by simp)))
        _ < 5 := by omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hcore hdeg
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 2 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 0 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 2 = 0 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 2 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hlag'
    simpa using hsum
  · have hmonic : IsMonicOfDegree (R 3) 5 := by
      exact (Polynomial.IsMonicOfDegree.add_left
        (by simp : (C s).natDegree < 2)
        (restartFourAP_isMonicOfDegree d q)).mul
          (isMonicOfDegree_X_pow ℝ 3)
    have hlag := sum_eval_div_nodal_derivative_eq_one
      (restartFourCoreRoot d q) hcore hmonic.monic hmonic.natDegree_eq
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 3 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 1 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 3 = 1 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAP d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 3 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 1 := hlag'
    simpa using hsum

/-- The auxiliary polynomial `UQ` is the top dual basis vector for the
four monomial moments of the `Q`-phase measure. -/
theorem restartFourUQ_moment
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (j : Fin 4) :
    ∑ i : Fin 8, restartFourEmbeddedWeightQ d q a i *
        (restartFourUQ d q a).eval (restartFourSelectedSpectrum d q i) *
        restartFourSelectedSpectrum d q i ^ (j : ℕ) =
      if j = 3 then 1 else 0 := by
  have hpoint (i : Fin 6) := restartFour_weightQ_mul_UQ_eq
    hfactor hcore hQa hxa i
  let s := (restartFourBQ d q).eval a / (restartFourQ q).eval a
  have hreduce :
      (∑ i : Fin 8, restartFourEmbeddedWeightQ d q a i *
          (restartFourUQ d q a).eval (restartFourSelectedSpectrum d q i) *
          restartFourSelectedSpectrum d q i ^ (j : ℕ)) =
        ∑ i : Fin 6,
          ((s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i)) *
            restartFourCoreRoot d q i ^ (j : ℕ) := by
    simp [restartFourEmbeddedWeightQ, restartFourSelectedSpectrum,
      Fin.sum_univ_succ]
    rw [hpoint 0, hpoint 1, hpoint 2, hpoint 3, hpoint 4, hpoint 5]
  rw [hreduce]
  let R (j : ℕ) : Polynomial ℝ :=
    (C s + restartFourAQ d q) * X ^ j
  have hR_eval (k : ℕ) (i : Fin 6) :
      (R k).eval (restartFourCoreRoot d q i) =
        (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
          restartFourCoreRoot d q i ^ k := by
    simp [R]
  fin_cases j
  · have hdeg : (R 0).natDegree < 5 := by
      calc
        (R 0).natDegree ≤ (C s + restartFourAQ d q).natDegree +
            (X ^ 0 : Polynomial ℝ).natDegree := natDegree_mul_le
        _ ≤ 2 + 0 := Nat.add_le_add
          ((natDegree_add_le _ _).trans (max_le (by simp)
            (restartFourAQ_isMonicOfDegree d q).natDegree_eq.le)) (by simp)
        _ = 2 := by norm_num
        _ < 5 := by omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hcore hdeg
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 0 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 0 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 0 = 0 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 0 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hlag'
    simpa using hsum
  · have hdeg : (R 1).natDegree < 5 := by
      calc
        (R 1).natDegree ≤ 2 + 1 := by
          exact (natDegree_mul_le.trans (Nat.add_le_add
            ((natDegree_add_le _ _).trans (max_le (by simp)
              (restartFourAQ_isMonicOfDegree d q).natDegree_eq.le))
            (by simp)))
        _ < 5 := by omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hcore hdeg
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 1 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 0 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 1 = 0 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 1 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hlag'
    simpa using hsum
  · have hdeg : (R 2).natDegree < 5 := by
      calc
        (R 2).natDegree ≤ 2 + 2 := by
          exact (natDegree_mul_le.trans (Nat.add_le_add
            ((natDegree_add_le _ _).trans (max_le (by simp)
              (restartFourAQ_isMonicOfDegree d q).natDegree_eq.le))
            (by simp)))
        _ < 5 := by omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hcore hdeg
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 2 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 0 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 2 = 0 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 2 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hlag'
    simpa using hsum
  · have hmonic : IsMonicOfDegree (R 3) 5 := by
      exact (Polynomial.IsMonicOfDegree.add_left
        (by simp : (C s).natDegree < 2)
        (restartFourAQ_isMonicOfDegree d q)).mul
          (isMonicOfDegree_X_pow ℝ 3)
    have hlag := sum_eval_div_nodal_derivative_eq_one
      (restartFourCoreRoot d q) hcore hmonic.monic hmonic.natDegree_eq
    simp only [hR_eval] at hlag
    have hlag' :
        ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 3 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) = 1 := by
      simpa [restartFourDelta, Lagrange.nodal] using hlag
    have hsum :
        ∑ i : Fin 6,
            ((s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) /
                (restartFourDelta d q).derivative.eval
                  (restartFourCoreRoot d q i)) *
              restartFourCoreRoot d q i ^ 3 = 1 := by
      calc
        _ = ∑ i : Fin 6,
            (s + (restartFourAQ d q).eval (restartFourCoreRoot d q i)) *
                restartFourCoreRoot d q i ^ 3 /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 1 := hlag'
    simpa using hsum

/-! ## The displayed quotient kernels are the reproducing kernels -/

private theorem degreeFourKernel_moment_of_topDual
    {ι : Type*} [Fintype ι]
    (lam w : ι → ℝ) (P U K : Polynomial ℝ) (x : ℝ)
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0)
    (hPcanonical : P = canonicalMonicPolynomial 4 lam w)
    (hPdegree : IsMonicOfDegree P 4)
    (hU : ∀ j : Fin 4,
      ∑ i, w i * U.eval (lam i) * lam i ^ (j : ℕ) =
        if j = 3 then 1 else 0)
    (hKdegree : K.natDegree ≤ 3)
    (hidentity : (X - C x) * K = C (U.eval x) * P - C (P.eval x) * U)
    (hPx : P.eval x ≠ 0) (j : Fin 4) :
    ∑ i, w i * K.eval (lam i) * lam i ^ (j : ℕ) =
      x ^ (j : ℕ) := by
  let m (n : ℕ) : ℝ := ∑ i, w i * K.eval (lam i) * lam i ^ n
  have hPmoment (k : Fin 4) :
      ∑ i, w i * P.eval (lam i) * lam i ^ (k : ℕ) = 0 := by
    rw [hPcanonical]
    simpa [canonicalMonicPolynomial_eval] using
      (generalMonicCoefficients_orthogonal 4 lam w hdet k)
  have hrec (k : Fin 4) :
      m ((k : ℕ) + 1) - x * m (k : ℕ) =
        -(P.eval x) * (if k = 3 then 1 else 0) := by
    have heval (i : ι) := congrArg (fun p : Polynomial ℝ ↦ p.eval (lam i))
      hidentity
    simp only [eval_mul, eval_sub, eval_X, eval_C] at heval
    calc
      m ((k : ℕ) + 1) - x * m (k : ℕ) =
          ∑ i, w i * ((lam i - x) * K.eval (lam i)) *
            lam i ^ (k : ℕ) := by
        simp only [m, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      _ = ∑ i, w i *
          (U.eval x * P.eval (lam i) - P.eval x * U.eval (lam i)) *
            lam i ^ (k : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [heval i]
      _ = U.eval x *
            (∑ i, w i * P.eval (lam i) * lam i ^ (k : ℕ)) -
          P.eval x *
            (∑ i, w i * U.eval (lam i) * lam i ^ (k : ℕ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = -(P.eval x) * (if k = 3 then 1 else 0) := by
        rw [hPmoment, hU]
        ring
  have hm1 : m 1 = x * m 0 := by
    have h := hrec (0 : Fin 4)
    rw [if_neg (by decide : (0 : Fin 4) ≠ 3)] at h
    norm_num at h
    linarith
  have hm2 : m 2 = x ^ 2 * m 0 := by
    have h := hrec (1 : Fin 4)
    rw [if_neg (by decide : (1 : Fin 4) ≠ 3)] at h
    norm_num at h
    rw [hm1] at h
    ring_nf at h ⊢
    linarith
  have hm3 : m 3 = x ^ 3 * m 0 := by
    have h := hrec (2 : Fin 4)
    rw [if_neg (by decide : (2 : Fin 4) ≠ 3)] at h
    norm_num at h
    rw [hm2] at h
    ring_nf at h ⊢
    linarith
  have hmom (k : Fin 4) : m (k : ℕ) = x ^ (k : ℕ) * m 0 := by
    fin_cases k
    · simp
    · simpa using hm1
    · simpa using hm2
    · simpa using hm3
  have hrec3 := hrec (3 : Fin 4)
  rw [if_pos rfl] at hrec3
  norm_num at hrec3
  obtain ⟨R, hPform, hRdegree⟩ := hPdegree.exists_natDegree_lt (by omega)
  let c : Fin 4 → ℝ := fun k ↦ R.coeff (k : ℕ)
  have hReval (t : ℝ) : lowerPolynomialEval c t = R.eval t := by
    unfold lowerPolynomialEval c
    rw [R.eval_eq_sum_range' hRdegree]
    exact Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ R.coeff k * t ^ k) 4
  have hRmoment :
      ∑ i, w i * K.eval (lam i) * R.eval (lam i) = R.eval x * m 0 := by
    calc
      (∑ i, w i * K.eval (lam i) * R.eval (lam i)) =
          ∑ i, ∑ k : Fin 4,
            c k * (w i * K.eval (lam i) * lam i ^ (k : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hReval]
        unfold lowerPolynomialEval
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = ∑ k : Fin 4, ∑ i,
          c k * (w i * K.eval (lam i) * lam i ^ (k : ℕ)) := by
        rw [Finset.sum_comm]
      _ = ∑ k : Fin 4, c k * m (k : ℕ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _ = ∑ k : Fin 4, c k * (x ^ (k : ℕ) * m 0) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hmom]
      _ = lowerPolynomialEval c x * m 0 := by
        unfold lowerPolynomialEval
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = R.eval x * m 0 := by rw [hReval]
  have horth : ∑ i, w i * P.eval (lam i) * K.eval (lam i) = 0 := by
    rw [hPcanonical]
    exact canonicalMonicPolynomial_orthogonal_polynomial hdet (by omega)
  have horth' : m 4 + R.eval x * m 0 = 0 := by
    rw [hPform] at horth
    simp only [eval_add, eval_pow, eval_X] at horth
    have hsplit :
        (∑ i, w i * (lam i ^ 4 + R.eval (lam i)) * K.eval (lam i)) =
          m 4 + ∑ i, w i * K.eval (lam i) * R.eval (lam i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit, hRmoment] at horth
    exact horth
  have hm4 : m 4 = x ^ 4 * m 0 - P.eval x := by
    rw [hm3] at hrec3
    ring_nf at hrec3 ⊢
    linarith
  have hPeval : P.eval x = x ^ 4 + R.eval x := by
    rw [hPform]
    simp
  have hcancel : P.eval x * m 0 = P.eval x := by
    rw [hm4] at horth'
    rw [hPeval]
    ring_nf at horth' ⊢
    linarith
  have hm0 : m 0 = 1 := by
    apply mul_left_cancel₀ hPx
    simpa using hcancel
  change m (j : ℕ) = x ^ (j : ℕ)
  rw [hmom, hm0, mul_one]

/-- The displayed `P`-phase quotient kernel has the exact four reproducing
moments at the selected external root. -/
theorem restartFourKP_moment
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hPa : restartFourP.eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (g : Fin 2) (j : Fin 4) :
    ∑ i : Fin 8, restartFourEmbeddedWeightP d q a i *
        (restartFourKP d q a g).eval (restartFourSelectedSpectrum d q i) *
        restartFourSelectedSpectrum d q i ^ (j : ℕ) =
      restartFourExternalRoot d q g ^ (j : ℕ) := by
  have hPx : restartFourP.eval (restartFourExternalRoot d q g) ≠ 0 := by
    have hpq := restartFour_externalRoot_product_eq_neg_C hplus g
    intro hp
    rw [hp, zero_mul] at hpq
    norm_num [restartFourC] at hpq
  exact degreeFourKernel_moment_of_topDual
    (restartFourSelectedSpectrum d q) (restartFourEmbeddedWeightP d q a)
    restartFourP (restartFourUP d q a) (restartFourKP d q a g)
    (restartFourExternalRoot d q g) hdetP
    (restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP)
    restartFourP_isMonicOfDegree
    (restartFourUP_moment hfactor hcore hPa hxa)
    (restartFourKP_natDegree_le_three d q a g)
    (restartFourKP_identity d q a g) hPx j

/-- The displayed `Q`-phase quotient kernel has the exact four reproducing
moments at the selected external root. -/
theorem restartFourKQ_moment
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (g : Fin 2) (j : Fin 4) :
    ∑ i : Fin 8, restartFourEmbeddedWeightQ d q a i *
        (restartFourKQ d q a g).eval (restartFourSelectedSpectrum d q i) *
        restartFourSelectedSpectrum d q i ^ (j : ℕ) =
      restartFourExternalRoot d q g ^ (j : ℕ) := by
  have hQx : (restartFourQ q).eval (restartFourExternalRoot d q g) ≠ 0 := by
    have hpq := restartFour_externalRoot_product_eq_neg_C hplus g
    intro hq0
    rw [hq0, mul_zero] at hpq
    norm_num [restartFourC] at hpq
  exact degreeFourKernel_moment_of_topDual
    (restartFourSelectedSpectrum d q) (restartFourEmbeddedWeightQ d q a)
    (restartFourQ q) (restartFourUQ d q a) (restartFourKQ d q a g)
    (restartFourExternalRoot d q g) hdetQ
    (restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdetQ)
    (restartFourQ_isMonicOfDegree q)
    (restartFourUQ_moment hfactor hcore hQa hxa)
    (restartFourKQ_natDegree_le_three d q a g)
    (restartFourKQ_identity d q a g) hQx j

end

end ProofProject
