module

public import ProofProject.GeneralSquaredWeightFirstJet
public import ProofProject.TwoRestartFactorCoordinateJacobian

@[expose] public section


/-!
# Degree-uniform external Uvarov jets

This file develops the normalization-free first variation of two successive
canonical squared-weight steps in arbitrary degree.  It is the generic
counterpart of the degree-four calculation used by the original restart-four
chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι]

/-- The lower polynomial obtained by differentiating the canonical monic
degree-`r` coefficient vector in a weight direction. -/
def twoRestartGeneralMonicVariation
    (r : ℕ) (lam w z : ι → ℝ) : ℝ[X] :=
  twoRestartLowerVariationPolynomial
    ((fderiv ℝ (fun v : ι → ℝ ↦ generalMonicCoefficients r lam v) w) z)

@[simp] theorem twoRestartGeneralMonicVariation_eval
    (r : ℕ) (lam w z : ι → ℝ) (t : ℝ) :
    (twoRestartGeneralMonicVariation r lam w z).eval t =
      lowerPolynomialEval
        ((fderiv ℝ (fun v : ι → ℝ ↦
          generalMonicCoefficients r lam v) w) z) t := by
  simp [twoRestartGeneralMonicVariation,
    twoRestartLowerVariationPolynomial_eval, lowerPolynomialEval]

theorem twoRestartGeneralMonicVariation_natDegree_lt
    {r : ℕ} (hr : 0 < r) (lam w z : ι → ℝ) :
    (twoRestartGeneralMonicVariation r lam w z).natDegree < r := by
  exact twoRestartLowerVariationPolynomial_natDegree_lt hr _

/-- The polynomial representation agrees with the derivative of every
evaluation of the canonical monic polynomial. -/
theorem fderiv_canonicalMonicPolynomial_eval_apply_eq_generalVariation
    (r : ℕ) (lam : ι → ℝ) {w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (t : ℝ) :
    (fderiv ℝ
      (fun v : ι → ℝ ↦ (canonicalMonicPolynomial r lam v).eval t)
      w) z =
      (twoRestartGeneralMonicVariation r lam w z).eval t := by
  rw [fderiv_canonicalMonicPolynomial_eval_apply r lam hdet t]
  exact (twoRestartGeneralMonicVariation_eval r lam w z t).symm

/-- Differentiating canonical orthogonality gives the moment equations for
the monic coefficient variation, uniformly in the degree. -/
theorem twoRestartGeneralMonicVariation_orthogonality
    {r : ℕ} {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (j : Fin r) :
    ∑ i, w i *
          (twoRestartGeneralMonicVariation r lam w z).eval (lam i) *
          lam i ^ (j : ℕ) =
      -(∑ i, z i * (canonicalMonicPolynomial r lam w).eval (lam i) *
        lam i ^ (j : ℕ)) := by
  let W : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  let F : ℝ → ℝ := fun s ↦
    ∑ i, W s i * (canonicalMonicPolynomial r lam (W s)).eval (lam i) *
      lam i ^ (j : ℕ)
  have hW : HasDerivAt W z 0 := by
    apply hasDerivAt_pi.2
    intro i
    simpa [W] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  have hdetTendsto : Tendsto
      (fun s ↦ (finiteMomentGram r lam (W s)).det) (nhds 0)
      (nhds (finiteMomentGram r lam w).det) := by
    have hWtendsto : Tendsto W (nhds 0) (nhds w) := by
      simpa [W] using hW.continuousAt.tendsto
    exact (contDiff_finiteMomentGram_det r lam).continuous.continuousAt.tendsto.comp
      hWtendsto
  have hdetEventually : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram r lam (W s)).det ≠ 0 :=
    hdetTendsto.eventually (eventually_ne_nhds hdet)
  have hFzero : F =ᶠ[nhds 0] fun _ ↦ 0 := by
    filter_upwards [hdetEventually] with s hs
    simpa [F, W, canonicalMonicPolynomial_eval] using
      generalMonicCoefficients_orthogonal r lam (W s) hs j
  have hterm (i : ι) : HasDerivAt
      (fun s ↦ W s i *
        (canonicalMonicPolynomial r lam (W s)).eval (lam i) *
          lam i ^ (j : ℕ))
      ((z i * (canonicalMonicPolynomial r lam w).eval (lam i) +
          w i * (twoRestartGeneralMonicVariation r lam w z).eval
            (lam i)) * lam i ^ (j : ℕ)) 0 := by
    have hwline : HasDerivAt (fun s ↦ W s i) (z i) 0 := by
      have hi := hasFDerivAt_pi'.1 hW.hasFDerivAt i
      simpa using hi.hasDerivAt
    have hpDiff : DifferentiableAt ℝ
        (fun v : ι → ℝ ↦
          (canonicalMonicPolynomial r lam v).eval (lam i)) w :=
      (analyticAt_canonicalMonicPolynomial_eval r lam hdet
        (lam i)).differentiableAt
    have hpLine : HasDerivAt
        (fun s ↦ (canonicalMonicPolynomial r lam (W s)).eval (lam i))
        ((twoRestartGeneralMonicVariation r lam w z).eval (lam i)) 0 := by
      have hraw := hpDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hW (by simp [W])
      rw [fderiv_canonicalMonicPolynomial_eval_apply_eq_generalVariation
        r lam hdet (lam i)] at hraw
      exact hraw
    convert (hwline.mul hpLine).mul_const (lam i ^ (j : ℕ)) using 1 <;>
      first | subsingleton | rfl | simp [W]
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset ι))
    (fun i _ ↦ hterm i)
  have hFderiv : HasDerivAt F
      (∑ i,
        (z i * (canonicalMonicPolynomial r lam w).eval (lam i) +
          w i * (twoRestartGeneralMonicVariation r lam w z).eval
            (lam i)) * lam i ^ (j : ℕ)) 0 := by
    have hfunEq : F =ᶠ[nhds 0]
        (∑ i, fun s ↦
          W s i * (canonicalMonicPolynomial r lam (W s)).eval (lam i) *
            lam i ^ (j : ℕ)) := by
      filter_upwards [] with s
      simp only [F, Finset.sum_apply]
    exact hsum.congr_of_eventuallyEq hfunEq
  have hzeroDeriv : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) 0
  have heqDeriv :=
    (hFderiv.congr_of_eventuallyEq hFzero.symm).unique hzeroDeriv
  have hsplit :
      (∑ i,
        (z i * (canonicalMonicPolynomial r lam w).eval (lam i) +
          w i * (twoRestartGeneralMonicVariation r lam w z).eval
            (lam i)) * lam i ^ (j : ℕ)) =
        (∑ i, z i * (canonicalMonicPolynomial r lam w).eval (lam i) *
          lam i ^ (j : ℕ)) +
        ∑ i, w i *
          (twoRestartGeneralMonicVariation r lam w z).eval (lam i) *
          lam i ^ (j : ℕ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit] at heqDeriv
  linarith

/-- The probability-preserving direction from `w` toward a point mass at
the selected external index. -/
def twoRestartExternalInsertionDirection [DecidableEq ι]
    (w : ι → ℝ) (h : ι) : ι → ℝ :=
  fun i ↦ if i = h then 1 - w i else -w i

theorem sum_twoRestartExternalInsertionDirection_mul [DecidableEq ι]
    (w f : ι → ℝ) (h : ι) :
    ∑ i, twoRestartExternalInsertionDirection w h i * f i =
      f h - ∑ i, w i * f i := by
  classical
  rw [show (∑ i, twoRestartExternalInsertionDirection w h i * f i) =
      (twoRestartExternalInsertionDirection w h h * f h) +
        ∑ i ∈ (Finset.univ.erase h),
          twoRestartExternalInsertionDirection w h i * f i by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ h)]
    ring]
  simp only [twoRestartExternalInsertionDirection, if_pos]
  have hsumErase :
      ∑ i ∈ Finset.univ.erase h, w i * f i =
        (∑ i, w i * f i) - w h * f h := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ h)]
    ring
  have hsumDirection : (∑ i ∈ Finset.univ.erase h,
      (if i = h then 1 - w i else -w i) * f i) =
      -(∑ i ∈ Finset.univ.erase h, w i * f i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ h := (Finset.mem_erase.mp hi).1
    simp [hne]
  rw [hsumDirection, hsumErase]
  ring

/-- Uvarov's `r` moment equations for a probability insertion. -/
theorem twoRestartGeneralMonicVariation_externalInsertion
    [DecidableEq ι] {r : ℕ} {lam w : ι → ℝ} (h : ι)
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    ∀ j : Fin r,
      ∑ i, w i *
          (twoRestartGeneralMonicVariation r lam w
            (twoRestartExternalInsertionDirection w h)).eval (lam i) *
          lam i ^ (j : ℕ) =
        -(canonicalMonicPolynomial r lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  rw [twoRestartGeneralMonicVariation_orthogonality hdet j]
  have horth := generalMonicCoefficients_orthogonal r lam w hdet j
  have hins := sum_twoRestartExternalInsertionDirection_mul w
    (fun i ↦ (canonicalMonicPolynomial r lam w).eval (lam i) *
      lam i ^ (j : ℕ)) h
  have hzero : ∑ i, w i *
      ((canonicalMonicPolynomial r lam w).eval (lam i) *
        lam i ^ (j : ℕ)) = 0 := by
    calc
      (∑ i, w i *
          ((canonicalMonicPolynomial r lam w).eval (lam i) *
            lam i ^ (j : ℕ))) =
          ∑ i, w i * (canonicalMonicPolynomial r lam w).eval (lam i) *
            lam i ^ (j : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by simpa [canonicalMonicPolynomial_eval] using horth
  calc
    -(∑ i, twoRestartExternalInsertionDirection w h i *
        (canonicalMonicPolynomial r lam w).eval (lam i) *
          lam i ^ (j : ℕ)) =
        -(∑ i, twoRestartExternalInsertionDirection w h i *
          ((canonicalMonicPolynomial r lam w).eval (lam i) *
            lam i ^ (j : ℕ))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = -((canonicalMonicPolynomial r lam w).eval (lam h) *
          lam h ^ (j : ℕ) -
        ∑ i, w i * ((canonicalMonicPolynomial r lam w).eval (lam i) *
          lam i ^ (j : ℕ))) := by rw [hins]
    _ = -(canonicalMonicPolynomial r lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by rw [hzero]; ring

/-- The unnormalized measure after one degree-`r` squared-weight block. -/
def twoRestartUnnormalizedNextWeight
    (r : ℕ) (lam w : ι → ℝ) : ι → ℝ := fun i ↦
  w i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2

/-- Its first variation in a weight direction. -/
def twoRestartUnnormalizedNextWeightVariation
    (r : ℕ) (lam w z : ι → ℝ) : ι → ℝ := fun i ↦
  z i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2 +
    2 * w i * (canonicalMonicPolynomial r lam w).eval (lam i) *
      (twoRestartGeneralMonicVariation r lam w z).eval (lam i)

/-- The core direction returned by two unnormalized squared blocks, after
removing the radial probability-insertion term. -/
def twoRestartExternalReturnedCoreDirection
    (r : ℕ) (lam w z : ι → ℝ) (C0 : ℝ) : ι → ℝ :=
  let P := canonicalMonicPolynomial r lam w
  let p := twoRestartGeneralMonicVariation r lam w z
  let nu := twoRestartUnnormalizedNextWeight r lam w
  let znu := twoRestartUnnormalizedNextWeightVariation r lam w z
  let Q := canonicalMonicPolynomial r lam nu
  let q := twoRestartGeneralMonicVariation r lam nu znu
  fun i ↦ 2 / C0 * w i *
    (p.eval (lam i) * Q.eval (lam i) + P.eval (lam i) * q.eval (lam i))

/-- The corresponding first variation of the unnormalized partner measure
at the returned phase. -/
def twoRestartExternalReturnedPartnerDirection
    (r : ℕ) (lam w z : ι → ℝ) (C0 : ℝ) : ι → ℝ :=
  let P := canonicalMonicPolynomial r lam w
  let zOut := twoRestartExternalReturnedCoreDirection r lam w z C0
  let pOut := twoRestartGeneralMonicVariation r lam w zOut
  fun i ↦ zOut i * P.eval (lam i) ^ 2 +
    2 * w i * P.eval (lam i) * pOut.eval (lam i)

/-- The partner monic variation produced by one external probability
insertion has reproducing coefficient `3*C0*P(h)`. -/
theorem twoRestartGeneralMonicVariation_next_externalInsertion
    [DecidableEq ι] {r : ℕ} {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hdetP : (finiteMomentGram r lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram r lam
      (twoRestartUnnormalizedNextWeight r lam w)).det ≠ 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial r lam w).eval (lam i) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial r lam w).eval (lam h) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam h) =
        -C0) :
    ∀ j : Fin r,
      ∑ i, twoRestartUnnormalizedNextWeight r lam w i *
          (twoRestartGeneralMonicVariation r lam
            (twoRestartUnnormalizedNextWeight r lam w)
            (twoRestartUnnormalizedNextWeightVariation r lam w
              (twoRestartExternalInsertionDirection w h))).eval (lam i) *
          lam i ^ (j : ℕ) =
        3 * C0 * (canonicalMonicPolynomial r lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := canonicalMonicPolynomial r lam w
  let z := twoRestartExternalInsertionDirection w h
  let p := twoRestartGeneralMonicVariation r lam w z
  let nu := twoRestartUnnormalizedNextWeight r lam w
  let znu := twoRestartUnnormalizedNextWeightVariation r lam w z
  let Q := canonicalMonicPolynomial r lam nu
  let q := twoRestartGeneralMonicVariation r lam nu znu
  have hPorth := generalMonicCoefficients_orthogonal r lam w hdetP j
  have hpMoment :=
    twoRestartGeneralMonicVariation_externalInsertion h hdetP j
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
    have hins := sum_twoRestartExternalInsertionDirection_mul w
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
      simp only [znu, twoRestartUnnormalizedNextWeightVariation,
        P, p, z]
      ring]
    rw [hzPart, hpPart]
    ring
  have hqMoment := twoRestartGeneralMonicVariation_orthogonality
    (lam := lam) (w := nu) (z := znu) hdetQ j
  change (∑ i, nu i * q.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hqMoment, hznuPart]
  ring

/-- The returned core monic variation has reproducing coefficient
`-4*P(h)`, uniformly in the degree. -/
theorem twoRestartGeneralMonicVariation_returnedCore_externalInsertion
    [DecidableEq ι] {r : ℕ} {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram r lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram r lam
      (twoRestartUnnormalizedNextWeight r lam w)).det ≠ 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial r lam w).eval (lam i) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial r lam w).eval (lam h) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam h) =
        -C0) :
    ∀ j : Fin r,
      ∑ i, w i *
          (twoRestartGeneralMonicVariation r lam w
            (twoRestartExternalReturnedCoreDirection r lam w
              (twoRestartExternalInsertionDirection w h) C0)).eval
              (lam i) * lam i ^ (j : ℕ) =
        -4 * (canonicalMonicPolynomial r lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := canonicalMonicPolynomial r lam w
  let z := twoRestartExternalInsertionDirection w h
  let p := twoRestartGeneralMonicVariation r lam w z
  let nu := twoRestartUnnormalizedNextWeight r lam w
  let znu := twoRestartUnnormalizedNextWeightVariation r lam w z
  let Q := canonicalMonicPolynomial r lam nu
  let q := twoRestartGeneralMonicVariation r lam nu znu
  let zOut := twoRestartExternalReturnedCoreDirection r lam w z C0
  let pOut := twoRestartGeneralMonicVariation r lam w zOut
  have hpMoment :=
    twoRestartGeneralMonicVariation_externalInsertion h hdetP j
  have hqMoment :=
    twoRestartGeneralMonicVariation_next_externalInsertion
      h hdetP hdetQ hcore hneutral j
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
      · simp [zOut, twoRestartExternalReturnedCoreDirection,
          nu, twoRestartUnnormalizedNextWeight, hwi]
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
  have hpOutMoment := twoRestartGeneralMonicVariation_orthogonality
    (lam := lam) (w := w) (z := zOut) hdetP j
  change (∑ i, w i * pOut.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hpOutMoment, hzOutMoment]
  ring

/-- The returned partner monic variation has reproducing coefficient
`4*C0*P(h)`, uniformly in the degree. -/
theorem twoRestartGeneralMonicVariation_returnedPartner_externalInsertion
    [DecidableEq ι] {r : ℕ} {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram r lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram r lam
      (twoRestartUnnormalizedNextWeight r lam w)).det ≠ 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial r lam w).eval (lam i) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial r lam w).eval (lam h) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam h) =
        -C0) :
    ∀ j : Fin r,
      ∑ i, twoRestartUnnormalizedNextWeight r lam w i *
          (twoRestartGeneralMonicVariation r lam
            (twoRestartUnnormalizedNextWeight r lam w)
            (twoRestartExternalReturnedPartnerDirection r lam w
              (twoRestartExternalInsertionDirection w h) C0)).eval
              (lam i) * lam i ^ (j : ℕ) =
        4 * C0 * (canonicalMonicPolynomial r lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  let P := canonicalMonicPolynomial r lam w
  let z := twoRestartExternalInsertionDirection w h
  let p := twoRestartGeneralMonicVariation r lam w z
  let nu := twoRestartUnnormalizedNextWeight r lam w
  let znu := twoRestartUnnormalizedNextWeightVariation r lam w z
  let Q := canonicalMonicPolynomial r lam nu
  let q := twoRestartGeneralMonicVariation r lam nu znu
  let zOut := twoRestartExternalReturnedCoreDirection r lam w z C0
  let pOut := twoRestartGeneralMonicVariation r lam w zOut
  let zPartner := twoRestartExternalReturnedPartnerDirection r lam w z C0
  let qOut := twoRestartGeneralMonicVariation r lam nu zPartner
  have hpMoment :=
    twoRestartGeneralMonicVariation_externalInsertion h hdetP j
  have hqMoment :=
    twoRestartGeneralMonicVariation_next_externalInsertion
      h hdetP hdetQ hcore hneutral j
  have hpOutMoment :=
    twoRestartGeneralMonicVariation_returnedCore_externalInsertion
      h hC0 hdetP hdetQ hcore hneutral j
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
      · simp [zOut, twoRestartExternalReturnedCoreDirection,
          nu, twoRestartUnnormalizedNextWeight, hwi]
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
      simp only [zPartner, twoRestartExternalReturnedPartnerDirection,
        P, pOut, zOut, z]
      ring]
    rw [hzOutMoment, hpOutPart]
    ring
  have hqOutMoment := twoRestartGeneralMonicVariation_orthogonality
    (lam := lam) (w := nu) (z := zPartner) hdetQ j
  change (∑ i, nu i * qOut.eval (lam i) * lam i ^ (j : ℕ)) = _
  rw [hqOutMoment, hzPartnerMoment]
  ring

/-! ## Moment uniqueness and reproducing-kernel identifications -/

/-- A nonsingular `r`-moment Gram system determines every polynomial of
degree strictly below `r`.  This is the degree-uniform replacement for the
old quartic-only uniqueness argument. -/
theorem twoRestartPolynomial_eq_smul_kernel_of_moments
    {r : ℕ} (lam w : ι → ℝ) (R K : ℝ[X]) (h scalar : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hRdegree : R.natDegree < r)
    (hKdegree : K.natDegree < r)
    (hRmoment : ∀ j : Fin r,
      ∑ i, w i * R.eval (lam i) * lam i ^ (j : ℕ) =
        scalar * h ^ (j : ℕ))
    (hKmoment : ∀ j : Fin r,
      ∑ i, w i * K.eval (lam i) * lam i ^ (j : ℕ) =
        h ^ (j : ℕ)) :
    R = C scalar * K := by
  let a : Fin r → ℝ := fun j ↦ R.coeff (j : ℕ)
  let k : Fin r → ℝ := fun j ↦ K.coeff (j : ℕ)
  let G := finiteMomentGram r lam w
  have hReval (t : ℝ) : lowerPolynomialEval a t = R.eval t := by
    unfold lowerPolynomialEval a
    rw [R.eval_eq_sum_range' hRdegree]
    exact Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ R.coeff n * t ^ n) r
  have hKeval (t : ℝ) : lowerPolynomialEval k t = K.eval t := by
    unfold lowerPolynomialEval k
    rw [K.eval_eq_sum_range' hKdegree]
    exact Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ K.coeff n * t ^ n) r
  have hGa : G.mulVec a = fun j : Fin r ↦ scalar * h ^ (j : ℕ) := by
    funext j
    rw [show G.mulVec a j =
        ∑ i, w i * lowerPolynomialEval a (lam i) *
          lam i ^ (j : ℕ) by
      exact finiteMomentGram_mulVec r lam w a j]
    simpa only [hReval] using hRmoment j
  have hGk : G.mulVec k = fun j : Fin r ↦ h ^ (j : ℕ) := by
    funext j
    rw [show G.mulVec k j =
        ∑ i, w i * lowerPolynomialEval k (lam i) *
          lam i ^ (j : ℕ) by
      exact finiteMomentGram_mulVec r lam w k j]
    simpa only [hKeval] using hKmoment j
  have hGscaled : G.mulVec (fun j ↦ scalar * k j) =
      fun j : Fin r ↦ scalar * h ^ (j : ℕ) := by
    funext j
    change (∑ m, G j m * (scalar * k m)) = scalar * h ^ (j : ℕ)
    calc
      (∑ m, G j m * (scalar * k m)) =
          scalar * ∑ m, G j m * k m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = scalar * h ^ (j : ℕ) := by
        rw [show (∑ m, G j m * k m) = h ^ (j : ℕ) by
          exact congrFun hGk j]
  have hak : a = fun j ↦ scalar * k j :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (hGa.trans hGscaled.symm)
  apply Polynomial.funext
  intro t
  calc
    R.eval t = lowerPolynomialEval a t := (hReval t).symm
    _ = lowerPolynomialEval (fun j ↦ scalar * k j) t := by rw [hak]
    _ = scalar * lowerPolynomialEval k t := by
      unfold lowerPolynomialEval
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = scalar * K.eval t := by rw [hKeval]
    _ = (C scalar * K).eval t := by simp

/-- The returned core monic variation is the reproducing polynomial for the
original phase measure, multiplied by the universal Uvarov coefficient. -/
theorem twoRestartGeneralMonicVariation_returnedCore_eq_kernel
    [DecidableEq ι] {r : ℕ} (hr : 0 < r) {lam w : ι → ℝ} (h : ι)
    {C0 : ℝ} (K : ℝ[X])
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram r lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram r lam
      (twoRestartUnnormalizedNextWeight r lam w)).det ≠ 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial r lam w).eval (lam i) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial r lam w).eval (lam h) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam h) =
        -C0)
    (hKdegree : K.natDegree < r)
    (hKmoment : ∀ j : Fin r,
      ∑ i, w i * K.eval (lam i) * lam i ^ (j : ℕ) =
        lam h ^ (j : ℕ)) :
    twoRestartGeneralMonicVariation r lam w
        (twoRestartExternalReturnedCoreDirection r lam w
          (twoRestartExternalInsertionDirection w h) C0) =
      C (-4 * (canonicalMonicPolynomial r lam w).eval (lam h)) * K := by
  apply twoRestartPolynomial_eq_smul_kernel_of_moments
    lam w _ K (lam h)
      (-4 * (canonicalMonicPolynomial r lam w).eval (lam h)) hdetP
    (twoRestartGeneralMonicVariation_natDegree_lt hr _ _ _) hKdegree
  · exact twoRestartGeneralMonicVariation_returnedCore_externalInsertion
      h hC0 hdetP hdetQ hcore hneutral
  · exact hKmoment

/-- The returned partner monic variation is the reproducing polynomial for
the unnormalized partner measure, with its corresponding Uvarov coefficient. -/
theorem twoRestartGeneralMonicVariation_returnedPartner_eq_kernel
    [DecidableEq ι] {r : ℕ} (hr : 0 < r) {lam w : ι → ℝ} (h : ι)
    {C0 : ℝ} (K : ℝ[X])
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram r lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram r lam
      (twoRestartUnnormalizedNextWeight r lam w)).det ≠ 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial r lam w).eval (lam i) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial r lam w).eval (lam h) *
        (canonicalMonicPolynomial r lam
          (twoRestartUnnormalizedNextWeight r lam w)).eval (lam h) =
        -C0)
    (hKdegree : K.natDegree < r)
    (hKmoment : ∀ j : Fin r,
      ∑ i, twoRestartUnnormalizedNextWeight r lam w i *
          K.eval (lam i) * lam i ^ (j : ℕ) = lam h ^ (j : ℕ)) :
    twoRestartGeneralMonicVariation r lam
        (twoRestartUnnormalizedNextWeight r lam w)
        (twoRestartExternalReturnedPartnerDirection r lam w
          (twoRestartExternalInsertionDirection w h) C0) =
      C (4 * C0 * (canonicalMonicPolynomial r lam w).eval (lam h)) * K := by
  apply twoRestartPolynomial_eq_smul_kernel_of_moments
    lam (twoRestartUnnormalizedNextWeight r lam w) _ K (lam h)
      (4 * C0 * (canonicalMonicPolynomial r lam w).eval (lam h)) hdetQ
    (twoRestartGeneralMonicVariation_natDegree_lt hr _ _ _) hKdegree
  · exact twoRestartGeneralMonicVariation_returnedPartner_externalInsertion
      h hC0 hdetP hdetQ hcore hneutral
  · exact hKmoment

end

end ProofProject
