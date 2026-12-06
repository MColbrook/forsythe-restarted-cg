module

public import ProofProject.FiveNodeActualExternalMonotonicity

@[expose] public section


namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The next-polynomial Uvarov moment calculation only needs the fixed
product on the support of the base measure. -/
theorem threeStepWeightPolynomialVariation_next_externalInsertion_of_support
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, w i ≠ 0 → i ≠ h →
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
        · by_cases hwi : w i = 0
          · simp [hwi]
          · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
              simpa [P, Q, nu] using hcore i hwi hi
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
        · by_cases hwi : w i = 0
          · simp [hwi]
          · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
              simpa [P, Q, nu] using hcore i hwi hi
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

/-- The returned-core Uvarov moment calculation likewise only needs the
fixed product on the support of the base measure. -/
theorem threeStepWeightPolynomialVariation_returnedCore_externalInsertion_of_support
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, w i ≠ 0 → i ≠ h →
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
    threeStepWeightPolynomialVariation_next_externalInsertion_of_support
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
      · by_cases hwi : w i = 0
        · simp [zOut, threeStepExternalReturnedCoreDirection, nu,
            threeStepUnnormalizedNextWeight, hwi]
        · have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hwi hi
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

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- In the full finite external family, the actual returned-core cubic jet
in one selected coordinate is the core reproducing-kernel jet.  Unused
zero-weight external nodes require no fixed-product assertion. -/
theorem fiveNodeActualExternalReturnedCorePolynomialVariation_eq_kernel
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0) :
    fiveNodeActualExternalReturnedCorePolynomialVariation lam eta w C0 k =
      C (-4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        threeStepReproducingKernelPolynomial lam w (eta k) := by
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
  let pOut := threeStepWeightPolynomialVariation lam w zOut
  have hdetPA : (finiteMomentGram 3 lamA wA).det ≠ 0 := by
    simpa [lamA, wA, finiteMomentGram_fiveNodeExternalAmbientWeight_zero]
      using hdetP
  have hdetQA : (finiteMomentGram 3 lamA
      (threeStepUnnormalizedNextWeight lamA wA)).det ≠ 0 := by
    simpa [lamA, wA, finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero]
      using hdetQ
  have hPA : threeStepWeightPolynomial lamA wA =
      threeStepWeightPolynomial lam w := by
    simpa [lamA, wA] using
      threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero
        (κ := κ) lam eta w
  have hQA : threeStepWeightPolynomial lamA
      (threeStepUnnormalizedNextWeight lamA wA) =
        threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) := by
    simpa [lamA, wA] using
      threeStepWeightPolynomial_raw_fiveNodeExternalAmbientWeight_zero
        (κ := κ) lam eta w
  have hsupport (x : Sum (Fin 5) κ) (hx : wA x ≠ 0)
      (hxk : x ≠ Sum.inr k) :
      (threeStepWeightPolynomial lamA wA).eval (lamA x) *
        (threeStepWeightPolynomial lamA
          (threeStepUnnormalizedNextWeight lamA wA)).eval (lamA x) = C0 := by
    cases x with
    | inl i =>
        simpa [hPA, hQA, lamA, fiveNodeExternalAmbientSpectrum] using hproduct i
    | inr j =>
        exact (hx (by simp [wA])).elim
  have hneutralA :
      (threeStepWeightPolynomial lamA wA).eval (lamA (Sum.inr k)) *
        (threeStepWeightPolynomial lamA
          (threeStepUnnormalizedNextWeight lamA wA)).eval
            (lamA (Sum.inr k)) = -C0 := by
    simpa [hPA, hQA, lamA, fiveNodeExternalAmbientSpectrum] using hneutral
  have hmomentA :=
    threeStepWeightPolynomialVariation_returnedCore_externalInsertion_of_support
      (lam := lamA) (w := wA) (Sum.inr k) hC0 hdetPA hdetQA
      (by simp [wA]) hsupport hneutralA
  have hzOutExt : zOutA = fiveNodeExternalAmbientWeight (κ := κ) zOut 0 := by
    funext x
    cases x with
    | inl i => simp [zOut, fiveNodeExternalAmbientWeight]
    | inr j =>
        simp [zOutA, threeStepExternalReturnedCoreDirection, wA,
          fiveNodeExternalAmbientWeight]
  have hpAmbient :
      threeStepWeightPolynomialVariation lamA wA zOutA = pOut := by
    rw [hzOutExt]
    simpa [lamA, wA, pOut, zOut] using
      threeStepWeightPolynomialVariation_fiveNodeExternalAmbientWeight_zero
        (κ := κ) eta hdetP (z := zOut)
  have hmoment : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * pOut.eval (lam i) * lam i ^ (j : ℕ) =
        (-4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
          (eta k) ^ (j : ℕ) := by
    intro j
    have h := hmomentA j
    rw [hpAmbient, hPA] at h
    simpa [wA, lamA, Fintype.sum_sum_type,
      fiveNodeExternalAmbientSpectrum] using h
  have hkernel :=
    threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
      lam w zOut (eta k)
        (-4 * (threeStepWeightPolynomial lam w).eval (eta k)) hdetP hmoment
  simpa [fiveNodeActualExternalReturnedCorePolynomialVariation,
    lamA, wA, insertion, zOutA, zOut, pOut] using hkernel

end

end ProofProject
