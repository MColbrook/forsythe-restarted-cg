module

public import ProofProject.GeneralSquaredWeightFirstJet
public import ProofProject.RestartFourTangentAlgebra

@[expose] public section


/-!
# Degree-four coefficient jets for an external restart-four direction

This file keeps only the degree-four first-variation interface used by the
restart-four column calculation. The variation is represented as the
lower-degree polynomial obtained by differentiating the four lower
coefficients of the canonical monic quartic.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι]

/-- The lower-degree polynomial which is the directional variation of the
canonical monic quartic. -/
def degreeFourMonicVariation
    (lam w z : ι → ℝ) : ℝ[X] :=
  ∑ j : Fin 4,
    C (((fderiv ℝ
      (fun v : ι → ℝ ↦ generalMonicCoefficients 4 lam v) w) z) j) *
      X ^ (j : ℕ)

@[simp]
theorem degreeFourMonicVariation_eval
    (lam w z : ι → ℝ) (t : ℝ) :
    (degreeFourMonicVariation lam w z).eval t =
      lowerPolynomialEval
        ((fderiv ℝ
          (fun v : ι → ℝ ↦ generalMonicCoefficients 4 lam v) w) z) t := by
  simp only [degreeFourMonicVariation,
    eval_finsetSum Finset.univ
      (fun j : Fin 4 ↦
        C (((fderiv ℝ
          (fun v : ι → ℝ ↦ generalMonicCoefficients 4 lam v) w) z) j) *
          X ^ (j : ℕ)) t,
    eval_mul, eval_C, eval_pow, eval_X]
  rfl

theorem degreeFourMonicVariation_natDegree_le_three
    (lam w z : ι → ℝ) :
    (degreeFourMonicVariation lam w z).natDegree ≤ 3 := by
  unfold degreeFourMonicVariation
  apply natDegree_sum_le_of_forall_le
  intro j _hj
  exact (natDegree_C_mul_X_pow_le _ (j : ℕ)).trans
    (by omega)

/-- The polynomial representation agrees with the derivative of every
evaluation of the canonical monic quartic. -/
theorem fderiv_canonicalMonicQuartic_eval_apply
    (lam : ι → ℝ) {w z : ι → ℝ}
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0) (t : ℝ) :
    (fderiv ℝ
      (fun v : ι → ℝ ↦ (canonicalMonicPolynomial 4 lam v).eval t)
      w) z =
      (degreeFourMonicVariation lam w z).eval t := by
  rw [fderiv_canonicalMonicPolynomial_eval_apply 4 lam hdet t]
  exact (degreeFourMonicVariation_eval lam w z t).symm

/-- Differentiating the four canonical orthogonality equations gives the
moment characterization of the quartic coefficient variation. -/
theorem degreeFourMonicVariation_orthogonality
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0) (j : Fin 4) :
    ∑ i, w i * (degreeFourMonicVariation lam w z).eval (lam i) *
        lam i ^ (j : ℕ) =
      -(∑ i, z i * (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        lam i ^ (j : ℕ)) := by
  let W : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  let F : ℝ → ℝ := fun s ↦
    ∑ i, W s i * (canonicalMonicPolynomial 4 lam (W s)).eval (lam i) *
      lam i ^ (j : ℕ)
  have hW : HasDerivAt W z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1 <;> simp
  have hdetTendsto : Tendsto
      (fun s ↦ (finiteMomentGram 4 lam (W s)).det) (nhds 0)
      (nhds (finiteMomentGram 4 lam w).det) := by
    have hWtendsto : Tendsto W (nhds 0) (nhds w) := by
      simpa [W] using hW.continuousAt.tendsto
    exact (contDiff_finiteMomentGram_det 4 lam).continuous.continuousAt.tendsto.comp
      hWtendsto
  have hdetEventually : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 4 lam (W s)).det ≠ 0 :=
    hdetTendsto.eventually (eventually_ne_nhds hdet)
  have hFzero : F =ᶠ[nhds 0] fun _ ↦ 0 := by
    filter_upwards [hdetEventually] with s hs
    simpa [F, W, canonicalMonicPolynomial_eval] using
      generalMonicCoefficients_orthogonal 4 lam (W s) hs j
  have hterm (i : ι) : HasDerivAt
      (fun s ↦ W s i *
        (canonicalMonicPolynomial 4 lam (W s)).eval (lam i) *
          lam i ^ (j : ℕ))
      ((z i * (canonicalMonicPolynomial 4 lam w).eval (lam i) +
          w i * (degreeFourMonicVariation lam w z).eval (lam i)) *
        lam i ^ (j : ℕ)) 0 := by
    have hwline : HasDerivAt (fun s ↦ W s i) (z i) 0 := by
      have hi := hasFDerivAt_pi'.1 hW.hasFDerivAt i
      simpa using hi.hasDerivAt
    have hpDiff : DifferentiableAt ℝ
        (fun v : ι → ℝ ↦
          (canonicalMonicPolynomial 4 lam v).eval (lam i)) w :=
      (analyticAt_canonicalMonicPolynomial_eval 4 lam hdet
        (lam i)).differentiableAt
    have hpLine : HasDerivAt
        (fun s ↦ (canonicalMonicPolynomial 4 lam (W s)).eval (lam i))
        ((degreeFourMonicVariation lam w z).eval (lam i)) 0 := by
      have hraw := hpDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW (by simp [W])
      rw [fderiv_canonicalMonicQuartic_eval_apply lam hdet (lam i)] at hraw
      exact hraw
    convert (hwline.mul hpLine).mul_const (lam i ^ (j : ℕ)) using 1 <;>
      first | subsingleton | rfl | simp [W]
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset ι))
    (fun i _ ↦ hterm i)
  have hFderiv : HasDerivAt F
      (∑ i,
        (z i * (canonicalMonicPolynomial 4 lam w).eval (lam i) +
          w i * (degreeFourMonicVariation lam w z).eval (lam i)) *
            lam i ^ (j : ℕ)) 0 := by
    have hfunEq : F =ᶠ[nhds 0]
        (∑ i, fun s ↦
          W s i * (canonicalMonicPolynomial 4 lam (W s)).eval (lam i) *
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
        (z i * (canonicalMonicPolynomial 4 lam w).eval (lam i) +
          w i * (degreeFourMonicVariation lam w z).eval (lam i)) *
            lam i ^ (j : ℕ)) =
        (∑ i, z i * (canonicalMonicPolynomial 4 lam w).eval (lam i) *
          lam i ^ (j : ℕ)) +
        ∑ i, w i * (degreeFourMonicVariation lam w z).eval (lam i) *
          lam i ^ (j : ℕ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit] at heqDeriv
  linarith

/-- The probability-preserving direction from `w` toward a point mass at
`h`. -/
def degreeFourExternalInsertionDirection [DecidableEq ι]
    (w : ι → ℝ) (h : ι) : ι → ℝ :=
  fun i ↦ if i = h then 1 - w i else -w i

theorem sum_degreeFourExternalInsertionDirection_mul [DecidableEq ι]
    (w f : ι → ℝ) (h : ι) :
    ∑ i, degreeFourExternalInsertionDirection w h i * f i =
      f h - ∑ i, w i * f i := by
  classical
  rw [show (∑ i, degreeFourExternalInsertionDirection w h i * f i) =
      (degreeFourExternalInsertionDirection w h h * f h) +
        ∑ i ∈ (Finset.univ.erase h),
          degreeFourExternalInsertionDirection w h i * f i by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ h)]
    ring]
  simp only [degreeFourExternalInsertionDirection, if_pos]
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

/-- Uvarov's four moment equations for a probability insertion. -/
theorem degreeFourMonicVariation_externalInsertion [DecidableEq ι]
    {lam w : ι → ℝ} (h : ι)
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0) :
    ∀ j : Fin 4,
      ∑ i, w i *
          (degreeFourMonicVariation lam w
            (degreeFourExternalInsertionDirection w h)).eval (lam i) *
          lam i ^ (j : ℕ) =
        -(canonicalMonicPolynomial 4 lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  rw [degreeFourMonicVariation_orthogonality hdet j]
  have horth := generalMonicCoefficients_orthogonal 4 lam w hdet j
  have hins := sum_degreeFourExternalInsertionDirection_mul w
    (fun i ↦ (canonicalMonicPolynomial 4 lam w).eval (lam i) *
      lam i ^ (j : ℕ)) h
  have hzero : ∑ i, w i *
      ((canonicalMonicPolynomial 4 lam w).eval (lam i) *
        lam i ^ (j : ℕ)) = 0 := by
    calc
      (∑ i, w i *
          ((canonicalMonicPolynomial 4 lam w).eval (lam i) *
            lam i ^ (j : ℕ))) =
          ∑ i, w i * (canonicalMonicPolynomial 4 lam w).eval (lam i) *
            lam i ^ (j : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by simpa [canonicalMonicPolynomial_eval] using horth
  calc
    -(∑ i, degreeFourExternalInsertionDirection w h i *
        (canonicalMonicPolynomial 4 lam w).eval (lam i) *
          lam i ^ (j : ℕ)) =
        -(∑ i, degreeFourExternalInsertionDirection w h i *
          ((canonicalMonicPolynomial 4 lam w).eval (lam i) *
            lam i ^ (j : ℕ))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = -((canonicalMonicPolynomial 4 lam w).eval (lam h) *
          lam h ^ (j : ℕ) -
        ∑ i, w i * ((canonicalMonicPolynomial 4 lam w).eval (lam i) *
          lam i ^ (j : ℕ))) := by rw [hins]
    _ = -(canonicalMonicPolynomial 4 lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by rw [hzero]; ring

end

end ProofProject
