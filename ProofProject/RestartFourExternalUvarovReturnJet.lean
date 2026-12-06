module

public import ProofProject.RestartFourExternalCoefficientFirstJet

@[expose] public section


/-!
# The normalization-free degree-four external return jet

This is the degree-four specialization of the Uvarov calculation needed by
the restart-four external columns. Zero-weight indices other than the
chosen external source are allowed; the fixed-sheet product identity is only
required on the support.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unnormalized measure after one degree-four squared-weight block. -/
def degreeFourUnnormalizedNextWeight
    (lam w : ι → ℝ) : ι → ℝ := fun i ↦
  w i * (canonicalMonicPolynomial 4 lam w).eval (lam i) ^ 2

/-- Its first variation in a weight direction. -/
def degreeFourUnnormalizedNextWeightVariation
    (lam w z : ι → ℝ) : ι → ℝ := fun i ↦
  z i * (canonicalMonicPolynomial 4 lam w).eval (lam i) ^ 2 +
    2 * w i * (canonicalMonicPolynomial 4 lam w).eval (lam i) *
      (degreeFourMonicVariation lam w z).eval (lam i)

/-- The returned core direction after the two squared-weight factors,
modulo the common normalization. -/
def degreeFourExternalReturnedCoreDirection
    (lam w z : ι → ℝ) (C0 : ℝ) : ι → ℝ :=
  let P := canonicalMonicPolynomial 4 lam w
  let p := degreeFourMonicVariation lam w z
  let nu := degreeFourUnnormalizedNextWeight lam w
  let znu := degreeFourUnnormalizedNextWeightVariation lam w z
  let Q := canonicalMonicPolynomial 4 lam nu
  let q := degreeFourMonicVariation lam nu znu
  fun i ↦ 2 / C0 * w i *
    (p.eval (lam i) * Q.eval (lam i) + P.eval (lam i) * q.eval (lam i))

/-- The induced first variation of the unnormalized partner measure at the
returned phase. -/
def degreeFourExternalReturnedPartnerDirection
    (lam w z : ι → ℝ) (C0 : ℝ) : ι → ℝ :=
  let P := canonicalMonicPolynomial 4 lam w
  let pOut := degreeFourMonicVariation lam w
    (degreeFourExternalReturnedCoreDirection lam w z C0)
  let zOut := degreeFourExternalReturnedCoreDirection lam w z C0
  fun i ↦ zOut i * P.eval (lam i) ^ 2 +
    2 * w i * P.eval (lam i) * pOut.eval (lam i)

/-- The partner quartic variation has Uvarov coefficient `3 C0 P(h)`. -/
theorem degreeFourMonicVariation_next_externalInsertion
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hdetP : (finiteMomentGram 4 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial 4 lam w).eval (lam h) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    ∀ j : Fin 4,
      ∑ i, degreeFourUnnormalizedNextWeight lam w i *
          (degreeFourMonicVariation lam
            (degreeFourUnnormalizedNextWeight lam w)
            (degreeFourUnnormalizedNextWeightVariation lam w
              (degreeFourExternalInsertionDirection w h))).eval (lam i) *
          lam i ^ (j : ℕ) =
        3 * C0 * (canonicalMonicPolynomial 4 lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := canonicalMonicPolynomial 4 lam w
  let z := degreeFourExternalInsertionDirection w h
  let p := degreeFourMonicVariation lam w z
  let nu := degreeFourUnnormalizedNextWeight lam w
  let znu := degreeFourUnnormalizedNextWeightVariation lam w z
  let Q := canonicalMonicPolynomial 4 lam nu
  let q := degreeFourMonicVariation lam nu znu
  have hPorth := generalMonicCoefficients_orthogonal 4 lam w hdetP j
  have hpMoment := degreeFourMonicVariation_externalInsertion h hdetP j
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
        by_cases hwi : w i = 0
        · simp [hwi]
        · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hwi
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
          simpa [P, canonicalMonicPolynomial_eval] using hPorth
        rw [hPorth', mul_zero]
  have hzPart :
      ∑ i, z i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
          lam i ^ (j : ℕ) =
        -C0 * P.eval (lam h) * lam h ^ (j : ℕ) := by
    have hins := sum_degreeFourExternalInsertionDirection_mul w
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
        rw [show P.eval (lam h) ^ 2 * Q.eval (lam h) *
            lam h ^ (j : ℕ) =
          P.eval (lam h) * (P.eval (lam h) * Q.eval (lam h)) *
            lam h ^ (j : ℕ) by ring,
          hprod]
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
        by_cases hwi : w i = 0
        · simp [hwi]
        · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hwi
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
      simp only [znu, degreeFourUnnormalizedNextWeightVariation, P, p, z]
      ring]
    rw [hzPart, hpPart]
    ring
  have hqMoment := degreeFourMonicVariation_orthogonality
    (lam := lam) (w := nu) (z := znu) hdetQ j
  change (∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hqMoment, hznuPart]
  ring

/-- The returned core quartic has reproducing coefficient `-4 P(h)`. -/
theorem degreeFourMonicVariation_returnedCore_externalInsertion
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 4 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial 4 lam w).eval (lam h) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    ∀ j : Fin 4,
      ∑ i, w i *
          (degreeFourMonicVariation lam w
            (degreeFourExternalReturnedCoreDirection lam w
              (degreeFourExternalInsertionDirection w h) C0)).eval (lam i) *
          lam i ^ (j : ℕ) =
        -4 * (canonicalMonicPolynomial 4 lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := canonicalMonicPolynomial 4 lam w
  let z := degreeFourExternalInsertionDirection w h
  let p := degreeFourMonicVariation lam w z
  let nu := degreeFourUnnormalizedNextWeight lam w
  let znu := degreeFourUnnormalizedNextWeightVariation lam w z
  let Q := canonicalMonicPolynomial 4 lam nu
  let q := degreeFourMonicVariation lam nu znu
  let zOut := degreeFourExternalReturnedCoreDirection lam w z C0
  let pOut := degreeFourMonicVariation lam w zOut
  have hpMoment := degreeFourMonicVariation_externalInsertion h hdetP j
  have hqMoment := degreeFourMonicVariation_next_externalInsertion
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
      by_cases hwi : w i = 0
      · simp [zOut, degreeFourExternalReturnedCoreDirection,
          nu, degreeFourUnnormalizedNextWeight, hwi]
      · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
          simpa [P, Q, nu] using hcore i hwi
        have hnu : nu i = w i * P.eval (lam i) ^ 2 := rfl
        change
          (2 / C0 * w i *
              (p.eval (lam i) * Q.eval (lam i) +
                P.eval (lam i) * q.eval (lam i))) *
              P.eval (lam i) * lam i ^ (j : ℕ) = _
        calc
          _ = (2 / C0) *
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
      _ = (2 / C0) *
          (C0 * ∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ) +
            ∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * P.eval (lam h) * lam h ^ (j : ℕ) := by
        rw [hpMoment', hqMoment']
        field_simp [hC0]
        ring
  have hpOutMoment := degreeFourMonicVariation_orthogonality
    (lam := lam) (w := w) (z := zOut) hdetP j
  change (∑ i, w i * pOut.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hpOutMoment, hzOutMoment]
  ring

/-- The returned partner quartic has reproducing coefficient `4 C0 P(h)`. -/
theorem degreeFourMonicVariation_returnedPartner_externalInsertion
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 4 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial 4 lam w).eval (lam h) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    ∀ j : Fin 4,
      ∑ i, degreeFourUnnormalizedNextWeight lam w i *
          (degreeFourMonicVariation lam
            (degreeFourUnnormalizedNextWeight lam w)
            (degreeFourExternalReturnedPartnerDirection lam w
              (degreeFourExternalInsertionDirection w h) C0)).eval (lam i) *
          lam i ^ (j : ℕ) =
        4 * C0 * (canonicalMonicPolynomial 4 lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := canonicalMonicPolynomial 4 lam w
  let z := degreeFourExternalInsertionDirection w h
  let p := degreeFourMonicVariation lam w z
  let nu := degreeFourUnnormalizedNextWeight lam w
  let znu := degreeFourUnnormalizedNextWeightVariation lam w z
  let Q := canonicalMonicPolynomial 4 lam nu
  let q := degreeFourMonicVariation lam nu znu
  let zOut := degreeFourExternalReturnedCoreDirection lam w z C0
  let pOut := degreeFourMonicVariation lam w zOut
  let zPartner := degreeFourExternalReturnedPartnerDirection lam w z C0
  let qOut := degreeFourMonicVariation lam nu zPartner
  have hpMoment := degreeFourMonicVariation_externalInsertion h hdetP j
  have hqMoment := degreeFourMonicVariation_next_externalInsertion
    h hdetP hdetQ hwh hcore hneutral j
  have hpOutMoment := degreeFourMonicVariation_returnedCore_externalInsertion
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
      by_cases hwi : w i = 0
      · simp [zOut, degreeFourExternalReturnedCoreDirection,
          nu, degreeFourUnnormalizedNextWeight, hwi]
      · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
          simpa [P, Q, nu] using hcore i hwi
        have hnu : nu i = w i * P.eval (lam i) ^ 2 := rfl
        change
          (2 / C0 * w i *
              (p.eval (lam i) * Q.eval (lam i) +
                P.eval (lam i) * q.eval (lam i))) *
              P.eval (lam i) ^ 2 * Q.eval (lam i) *
                lam i ^ (j : ℕ) = _
        calc
          _ = (2 / C0) *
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
      _ = 2 * C0 *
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
        by_cases hwi : w i = 0
        · simp [hwi]
        · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hwi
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
      simp only [zPartner, degreeFourExternalReturnedPartnerDirection,
        P, pOut, zOut, z]
      ring]
    rw [hzOutMoment, hpOutPart]
    ring
  have hqOutMoment := degreeFourMonicVariation_orthogonality
    (lam := lam) (w := nu) (z := zPartner) hdetQ j
  change (∑ i, nu i * qOut.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hqOutMoment, hzPartnerMoment]
  ring

end

end ProofProject
