module

public import ProofProject.FiveNodeExternalUvarovFirstJet

@[expose] public section


/-!
# The normalization-free returned Uvarov jet

This file continues. Instead of differentiating the normalizing
monic norm after each squared-weight step, we use the unnormalized next
measure `w_i P(lambda_i)^2`. Multiplying a measure by a common nonzero
constant does not change its monic orthogonal polynomial, and the common
first-order normalization term is orthogonal to that polynomial. Thus this
is exactly the shortest form of the calculation in the kernel variation.

The three main theorems give the moment characterizations

* `q_h = 3 P(h) k_Q`, with the unnormalized measure contributing the factor
 `C0`;
* `p_out = -4 P(h) k_P`;
* `q_out = 4 P(h) k_Q`.

No factor resultant, root separation, or division by a completion-root gap
is used. In particular these identities remain valid at confluent factor
allocations.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unnormalized measure after one squared-weight block. -/
def threeStepUnnormalizedNextWeight
    (lam w : ι → ℝ) : ι → ℝ := fun i ↦
  w i * (threeStepWeightPolynomial lam w).eval (lam i) ^ 2

/-- Its first variation in a weight direction `z`. -/
def threeStepUnnormalizedNextWeightVariation
    (lam w z : ι → ℝ) : ι → ℝ := fun i ↦
  z i * (threeStepWeightPolynomial lam w).eval (lam i) ^ 2 +
    2 * w i * (threeStepWeightPolynomial lam w).eval (lam i) *
      (threeStepWeightPolynomialVariation lam w z).eval (lam i)

/-- The core direction after the two squared-weight factors, modulo a common
normalization constant. -/
def threeStepExternalReturnedCoreDirection
    (lam w z : ι → ℝ) (C0 : ℝ) : ι → ℝ :=
  let P := threeStepWeightPolynomial lam w
  let p := threeStepWeightPolynomialVariation lam w z
  let nu := threeStepUnnormalizedNextWeight lam w
  let znu := threeStepUnnormalizedNextWeightVariation lam w z
  let Q := threeStepWeightPolynomial lam nu
  let q := threeStepWeightPolynomialVariation lam nu znu
  fun i ↦ 2 / C0 * w i *
    (p.eval (lam i) * Q.eval (lam i) + P.eval (lam i) * q.eval (lam i))

/-- The induced first variation of the unnormalized partner measure at the
returned phase. -/
def threeStepExternalReturnedPartnerDirection
    (lam w z : ι → ℝ) (C0 : ℝ) : ι → ℝ :=
  let P := threeStepWeightPolynomial lam w
  let pOut := threeStepWeightPolynomialVariation lam w
    (threeStepExternalReturnedCoreDirection lam w z C0)
  let zOut := threeStepExternalReturnedCoreDirection lam w z C0
  fun i ↦ zOut i * P.eval (lam i) ^ 2 +
    2 * w i * P.eval (lam i) * pOut.eval (lam i)

/-- Kernel variation in its three moment equations. The measure on the left is
`C0 * mu_Q`, hence the factor `C0` on the right. -/
theorem threeStepWeightPolynomialVariation_next_externalInsertion
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, i ≠ h →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam h) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    ∀ j : Fin 3,
      ∑ i, threeStepUnnormalizedNextWeight lam w i *
          (threeStepWeightPolynomialVariation lam
            (threeStepUnnormalizedNextWeight lam w)
            (threeStepUnnormalizedNextWeightVariation lam w
              (threeStepExternalInsertionDirection w h))).eval (lam i) *
          lam i ^ (j : ℕ) =
        3 * C0 * (threeStepWeightPolynomial lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := threeStepWeightPolynomial lam w
  let z := threeStepExternalInsertionDirection w h
  let p := threeStepWeightPolynomialVariation lam w z
  let nu := threeStepUnnormalizedNextWeight lam w
  let znu := threeStepUnnormalizedNextWeightVariation lam w z
  let Q := threeStepWeightPolynomial lam nu
  let q := threeStepWeightPolynomialVariation lam nu znu
  have hPorth := generalMonicCoefficients_orthogonal 3 lam w hdetP j
  have hpMoment :=
    threeStepWeightPolynomialVariation_externalInsertion h hdetP j
  have hweightedProduct :
      ∑ i, w i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ) = 0 := by
    calc
      (∑ i, w i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ)) =
          C0 * ∑ i, w i * P.eval (lam i) * lam i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = h
        · subst i
          simp [hwh]
        · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hi
          calc
            w i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
                lam i ^ (j : ℕ) =
              w i * P.eval (lam i) *
                (P.eval (lam i) * Q.eval (lam i)) * lam i ^ (j : ℕ) := by
                ring
            _ = C0 * (w i * P.eval (lam i) * lam i ^ (j : ℕ)) := by
              rw [hprod]
              ring
      _ = 0 := by
        have hPorth' : ∑ i, w i * P.eval (lam i) *
            lam i ^ (j : ℕ) = 0 := by
          simpa [P, threeStepWeightPolynomial_eval, threeStepWeightEval]
            using hPorth
        rw [hPorth', mul_zero]
  have hzPart :
      ∑ i, z i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ) =
        -C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    have hins := sum_threeStepExternalInsertionDirection_mul w
      (fun i ↦ P.eval (lam i) ^ 2 * Q.eval (lam i) *
        lam i ^ (j : ℕ)) h
    change (∑ i, z i * (P.eval (lam i) ^ 2 * Q.eval (lam i) *
      lam i ^ (j : ℕ))) = _ at hins
    have hweightedProductGrouped :
        ∑ i, w i * (P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ)) = 0 := by
      calc
        (∑ i, w i * (P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ))) =
            ∑ i, w i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
              lam i ^ (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hweightedProduct
    rw [hweightedProductGrouped, sub_zero] at hins
    calc
      (∑ i, z i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ)) =
          ∑ i, z i * (P.eval (lam i) ^ 2 * Q.eval (lam i) *
            lam i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = P.eval (lam h) ^ 2 * Q.eval (lam h) *
          lam h ^ (j : ℕ) := hins
      _ = -C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
        have hprod : P.eval (lam h) * Q.eval (lam h) = -C0 := by
          simpa [P, Q, nu] using hneutral
        calc
          P.eval (lam h) ^ 2 * Q.eval (lam h) * lam h ^ (j : ℕ) =
              P.eval (lam h) * (P.eval (lam h) * Q.eval (lam h)) *
                lam h ^ (j : ℕ) := by ring
          _ = -C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
            rw [hprod]
            ring
  have hpMoment' :
      ∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ) =
        -P.eval (lam h) * lam h ^ (j : ℕ) := by
    simpa [p, z, P] using hpMoment
  have hpPart :
      ∑ i, 2 * w i * P.eval (lam i) * p.eval (lam i) *
          Q.eval (lam i) * lam i ^ (j : ℕ) =
        -2 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    calc
      (∑ i, 2 * w i * P.eval (lam i) * p.eval (lam i) *
          Q.eval (lam i) * lam i ^ (j : ℕ)) =
          2 * C0 * ∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = h
        · subst i
          simp [hwh]
        · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hi
          calc
            2 * w i * P.eval (lam i) * p.eval (lam i) *
                Q.eval (lam i) * lam i ^ (j : ℕ) =
              2 * w i * p.eval (lam i) *
                (P.eval (lam i) * Q.eval (lam i)) * lam i ^ (j : ℕ) := by
                ring
            _ = 2 * C0 * (w i * p.eval (lam i) *
                lam i ^ (j : ℕ)) := by
              rw [hprod]
              ring
      _ = -2 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
        rw [hpMoment']
        ring
  have hznuPart :
      ∑ i, znu i * Q.eval (lam i) * lam i ^ (j : ℕ) =
        -3 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    rw [show (∑ i, znu i * Q.eval (lam i) * lam i ^ (j : ℕ)) =
        (∑ i, z i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ)) +
        ∑ i, 2 * w i * P.eval (lam i) * p.eval (lam i) *
          Q.eval (lam i) * lam i ^ (j : ℕ) by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [znu, threeStepUnnormalizedNextWeightVariation, P, p, z]
      ring]
    rw [hzPart, hpPart]
    ring
  have hqMoment := threeStepWeightPolynomialVariation_orthogonality
    (lam := lam) (w := nu) (z := znu) hdetQ j
  change (∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hqMoment, hznuPart]
  ring

/-- The returned first cubic has reproducing coefficient `-4`. -/
theorem threeStepWeightPolynomialVariation_returnedCore_externalInsertion
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, i ≠ h →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam h) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    ∀ j : Fin 3,
      ∑ i, w i *
          (threeStepWeightPolynomialVariation lam w
            (threeStepExternalReturnedCoreDirection lam w
              (threeStepExternalInsertionDirection w h) C0)).eval (lam i) *
          lam i ^ (j : ℕ) =
        -4 * (threeStepWeightPolynomial lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := threeStepWeightPolynomial lam w
  let z := threeStepExternalInsertionDirection w h
  let p := threeStepWeightPolynomialVariation lam w z
  let nu := threeStepUnnormalizedNextWeight lam w
  let znu := threeStepUnnormalizedNextWeightVariation lam w z
  let Q := threeStepWeightPolynomial lam nu
  let q := threeStepWeightPolynomialVariation lam nu znu
  let zOut := threeStepExternalReturnedCoreDirection lam w z C0
  let pOut := threeStepWeightPolynomialVariation lam w zOut
  have hpMoment :=
    threeStepWeightPolynomialVariation_externalInsertion h hdetP j
  have hqMoment :=
    threeStepWeightPolynomialVariation_next_externalInsertion
      h hdetP hdetQ hwh hcore hneutral j
  have hpMoment' : ∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ) =
      -P.eval (lam h) * lam h ^ (j : ℕ) := by
    simpa [p, z, P] using hpMoment
  have hqMoment' : ∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ) =
      3 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    simpa [nu, q, znu, z, P] using hqMoment
  have hzOutMoment :
      ∑ i, zOut i * P.eval (lam i) * lam i ^ (j : ℕ) =
        4 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    have hpoint (i : ι) :
        zOut i * P.eval (lam i) * lam i ^ (j : ℕ) =
          (2 / C0) *
            (C0 * (w i * p.eval (lam i) * lam i ^ (j : ℕ)) +
              nu i * q.eval (lam i) * lam i ^ (j : ℕ)) := by
      by_cases hi : i = h
      · subst i
        simp [zOut, threeStepExternalReturnedCoreDirection, nu,
          threeStepUnnormalizedNextWeight, hwh]
      · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
          simpa [P, Q, nu] using hcore i hi
        have hnu : nu i = w i * P.eval (lam i) ^ 2 := by
          rfl
        change
          (2 / C0 * w i *
              (p.eval (lam i) * Q.eval (lam i) +
                P.eval (lam i) * q.eval (lam i))) *
              P.eval (lam i) * lam i ^ (j : ℕ) = _
        calc
          (2 / C0 * w i *
              (p.eval (lam i) * Q.eval (lam i) +
                P.eval (lam i) * q.eval (lam i))) *
              P.eval (lam i) * lam i ^ (j : ℕ) =
            (2 / C0) *
              ((w i * p.eval (lam i) * lam i ^ (j : ℕ)) *
                  (P.eval (lam i) * Q.eval (lam i)) +
                (w i * P.eval (lam i) ^ 2) * q.eval (lam i) *
                  lam i ^ (j : ℕ)) := by ring
          _ = (2 / C0) *
              (C0 * (w i * p.eval (lam i) * lam i ^ (j : ℕ)) +
                nu i * q.eval (lam i) * lam i ^ (j : ℕ)) := by
            rw [hprod, ← hnu]
            ring
    calc
      (∑ i, zOut i * P.eval (lam i) * lam i ^ (j : ℕ)) =
          ∑ i, (2 / C0) *
            (C0 * (w i * p.eval (lam i) * lam i ^ (j : ℕ)) +
              nu i * q.eval (lam i) * lam i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hpoint i
      _ =
          (2 / C0) *
            ((C0 * ∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ)) +
              ∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * P.eval (lam h) * lam h ^ (j : ℕ) := by
        rw [hpMoment', hqMoment']
        field_simp [hC0]
        ring
  have hpOutMoment := threeStepWeightPolynomialVariation_orthogonality
    (lam := lam) (w := w) (z := zOut) hdetP j
  change (∑ i, w i * pOut.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hpOutMoment, hzOutMoment]
  ring

/-- The returned partner cubic has reproducing coefficient `+4`. -/
theorem threeStepWeightPolynomialVariation_returnedPartner_externalInsertion
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, i ≠ h →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam h) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    ∀ j : Fin 3,
      ∑ i, threeStepUnnormalizedNextWeight lam w i *
          (threeStepWeightPolynomialVariation lam
            (threeStepUnnormalizedNextWeight lam w)
            (threeStepExternalReturnedPartnerDirection lam w
              (threeStepExternalInsertionDirection w h) C0)).eval (lam i) *
          lam i ^ (j : ℕ) =
        4 * C0 * (threeStepWeightPolynomial lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := threeStepWeightPolynomial lam w
  let z := threeStepExternalInsertionDirection w h
  let p := threeStepWeightPolynomialVariation lam w z
  let nu := threeStepUnnormalizedNextWeight lam w
  let znu := threeStepUnnormalizedNextWeightVariation lam w z
  let Q := threeStepWeightPolynomial lam nu
  let q := threeStepWeightPolynomialVariation lam nu znu
  let zOut := threeStepExternalReturnedCoreDirection lam w z C0
  let pOut := threeStepWeightPolynomialVariation lam w zOut
  let zPartner := threeStepExternalReturnedPartnerDirection lam w z C0
  let qOut := threeStepWeightPolynomialVariation lam nu zPartner
  have hpMoment :=
    threeStepWeightPolynomialVariation_externalInsertion h hdetP j
  have hqMoment :=
    threeStepWeightPolynomialVariation_next_externalInsertion
      h hdetP hdetQ hwh hcore hneutral j
  have hpOutMoment :=
    threeStepWeightPolynomialVariation_returnedCore_externalInsertion
      h hC0 hdetP hdetQ hwh hcore hneutral j
  have hpMoment' : ∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ) =
      -P.eval (lam h) * lam h ^ (j : ℕ) := by
    simpa [p, z, P] using hpMoment
  have hqMoment' : ∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ) =
      3 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    simpa [nu, q, znu, z, P] using hqMoment
  have hpOutMoment' :
      ∑ i, w i * pOut.eval (lam i) * lam i ^ (j : ℕ) =
        -4 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    simpa [pOut, zOut, z, P] using hpOutMoment
  have hzOutMoment :
      ∑ i, zOut i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ) =
        4 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    have hpoint (i : ι) :
        zOut i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
            lam i ^ (j : ℕ) =
          2 * C0 *
            (w i * p.eval (lam i) * lam i ^ (j : ℕ) +
              (1 / C0) * (nu i * q.eval (lam i) * lam i ^ (j : ℕ))) := by
      by_cases hi : i = h
      · subst i
        simp [zOut, threeStepExternalReturnedCoreDirection, nu,
          threeStepUnnormalizedNextWeight, hwh]
      · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
          simpa [P, Q, nu] using hcore i hi
        have hnu : nu i = w i * P.eval (lam i) ^ 2 := by
          rfl
        change
          (2 / C0 * w i *
              (p.eval (lam i) * Q.eval (lam i) +
                P.eval (lam i) * q.eval (lam i))) *
              P.eval (lam i) ^ 2 * Q.eval (lam i) *
                lam i ^ (j : ℕ) = _
        calc
          (2 / C0 * w i *
              (p.eval (lam i) * Q.eval (lam i) +
                P.eval (lam i) * q.eval (lam i))) *
              P.eval (lam i) ^ 2 * Q.eval (lam i) *
                lam i ^ (j : ℕ) =
            (2 / C0) *
              (w i * p.eval (lam i) * lam i ^ (j : ℕ) *
                  (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
                (w i * P.eval (lam i) ^ 2) * q.eval (lam i) *
                  lam i ^ (j : ℕ) *
                    (P.eval (lam i) * Q.eval (lam i))) := by ring
          _ = 2 * C0 *
              (w i * p.eval (lam i) * lam i ^ (j : ℕ) +
                (1 / C0) *
                  (nu i * q.eval (lam i) * lam i ^ (j : ℕ))) := by
            rw [hprod, ← hnu]
            field_simp [hC0]
    calc
      (∑ i, zOut i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ)) =
          ∑ i, 2 * C0 *
            (w i * p.eval (lam i) * lam i ^ (j : ℕ) +
              (1 / C0) *
                (nu i * q.eval (lam i) * lam i ^ (j : ℕ))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hpoint i
      _ =
          2 * C0 *
            ((∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ)) +
              (1 / C0) *
                ∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
        rw [hpMoment', hqMoment']
        field_simp [hC0]
        ring
  have hpOutPart :
      ∑ i, 2 * w i * P.eval (lam i) * pOut.eval (lam i) *
          Q.eval (lam i) * lam i ^ (j : ℕ) =
        -8 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    calc
      (∑ i, 2 * w i * P.eval (lam i) * pOut.eval (lam i) *
          Q.eval (lam i) * lam i ^ (j : ℕ)) =
          2 * C0 * ∑ i, w i * pOut.eval (lam i) *
            lam i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = h
        · subst i
          simp [hwh]
        · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hi
          calc
            2 * w i * P.eval (lam i) * pOut.eval (lam i) *
                Q.eval (lam i) * lam i ^ (j : ℕ) =
              2 * w i * pOut.eval (lam i) *
                (P.eval (lam i) * Q.eval (lam i)) * lam i ^ (j : ℕ) := by
                ring
            _ = 2 * C0 * (w i * pOut.eval (lam i) *
                lam i ^ (j : ℕ)) := by
              rw [hprod]
              ring
      _ = -8 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
        rw [hpOutMoment']
        ring
  have hzPartnerMoment :
      ∑ i, zPartner i * Q.eval (lam i) * lam i ^ (j : ℕ) =
        -4 * C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    rw [show (∑ i, zPartner i * Q.eval (lam i) * lam i ^ (j : ℕ)) =
        (∑ i, zOut i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ)) +
        ∑ i, 2 * w i * P.eval (lam i) * pOut.eval (lam i) *
          Q.eval (lam i) * lam i ^ (j : ℕ) by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [zPartner, threeStepExternalReturnedPartnerDirection,
        P, pOut, zOut, z]
      ring]
    rw [hzOutMoment, hpOutPart]
    ring
  have hqOutMoment := threeStepWeightPolynomialVariation_orthogonality
    (lam := lam) (w := nu) (z := zPartner) hdetQ j
  change (∑ i, nu i * qOut.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hqOutMoment, hzPartnerMoment]
  ring

end

end ProofProject
