module

public import ProofProject.FiveNodeCompletionTransverseExternalJet

@[expose] public section


/-!
# The actual first jet of the collision-safe transverse coordinate

This module connects the ordinary-power continuation of the missing-root
normal to the finite-external returned-weight curve. The point of
the coefficient formulation is that no division by `alpha - mu i` occurs,
so the calculation remains valid when the missing root collides with a
retained completion node.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Radial cancellation for monic-cubic jets -/

theorem threeStepWeightPolynomialVariation_sub
    (lam w z u : ι → ℝ) :
    threeStepWeightPolynomialVariation lam w (z - u) =
      threeStepWeightPolynomialVariation lam w z -
        threeStepWeightPolynomialVariation lam w u := by
  unfold threeStepWeightPolynomialVariation
  simp only [map_sub]
  ring

/-- A common infinitesimal rescaling of a measure does not change its
canonical monic cubic. -/
theorem threeStepWeightPolynomialVariation_radial_eq_zero
    {lam w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepWeightPolynomialVariation lam w w = 0 := by
  have hresponse :=
    threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
      lam w w 0 0 hdet (by
        intro j
        rw [threeStepWeightPolynomialVariation_orthogonality hdet j]
        have horth := generalMonicCoefficients_orthogonal 3 lam w hdet j
        have horth' :
            ∑ i, w i * (threeStepWeightPolynomial lam w).eval (lam i) *
              lam i ^ (j : ℕ) = 0 := by
          simpa only [threeStepWeightPolynomial_eval,
            threeStepWeightEval] using horth
        rw [horth']
        simp)
  simpa using hresponse

theorem threeStepWeightPolynomialVariation_sub_radial
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepWeightPolynomialVariation lam w (z - w) =
      threeStepWeightPolynomialVariation lam w z := by
  rw [threeStepWeightPolynomialVariation_sub,
    threeStepWeightPolynomialVariation_radial_eq_zero hdet, sub_zero]

theorem threeStepUnnormalizedNextWeightVariation_radial
    {lam w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepUnnormalizedNextWeightVariation lam w w =
      threeStepUnnormalizedNextWeight lam w := by
  funext i
  unfold threeStepUnnormalizedNextWeightVariation
    threeStepUnnormalizedNextWeight
  rw [threeStepWeightPolynomialVariation_radial_eq_zero hdet]
  simp

theorem threeStepUnnormalizedNextWeightVariation_sub
    (lam w z u : ι → ℝ) :
    threeStepUnnormalizedNextWeightVariation lam w (z - u) =
      threeStepUnnormalizedNextWeightVariation lam w z -
        threeStepUnnormalizedNextWeightVariation lam w u := by
  funext i
  unfold threeStepUnnormalizedNextWeightVariation
  rw [threeStepWeightPolynomialVariation_sub]
  simp only [Pi.sub_apply, Polynomial.eval_sub]
  ring

theorem threeStepUnnormalizedNextWeightVariation_sub_radial
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepUnnormalizedNextWeightVariation lam w (z - w) =
      threeStepUnnormalizedNextWeightVariation lam w z -
        threeStepUnnormalizedNextWeight lam w := by
  rw [threeStepUnnormalizedNextWeightVariation_sub,
    threeStepUnnormalizedNextWeightVariation_radial hdet]

/-! ## Coefficientwise chain rule -/

/-- Chain rule for each of the three non-leading cubic coefficients. -/
theorem HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
    {lam w z : ι → ℝ} {W : ℝ → ι → ℝ}
    (hW : HasDerivAt W z 0) (hW0 : W 0 = w)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (j : Fin 3) :
    HasDerivAt
      (fun s ↦ (threeStepWeightPolynomial lam (W s)).coeff (j : ℕ))
      ((threeStepWeightPolynomialVariation lam w z).coeff (j : ℕ)) 0 := by
  have hcoeff_eq :
      (fun v : ι → ℝ ↦
        (threeStepWeightPolynomial lam v).coeff (j : ℕ)) =
      (fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v j) := by
    funext v
    fin_cases j <;>
      simp [threeStepWeightPolynomial, threeStepLimitPolynomial]
  have hdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦
        (threeStepWeightPolynomial lam v).coeff (j : ℕ)) w := by
    have hbase := (contDiffAt_apply ℝ (fun _ ↦ ℝ) j _).comp w
      (contDiffAt_generalMonicCoefficients_three lam hdet)
    rw [hcoeff_eq]
    change DifferentiableAt ℝ
      ((fun f : Fin 3 → ℝ ↦ f j) ∘
        fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v) w
    exact hbase.differentiableAt (by simp)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hW hW0.symm
  apply hcomp.congr_deriv
  fin_cases j <;>
    simp [threeStepWeightPolynomialVariation]

/-! ## Raw/normalised partner bridge on five positive nodes -/

theorem fiveNode_threeStepWeightPolynomial_map_eq_unnormalized
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0) :
    threeStepWeightPolynomial lam (threeStepWeightMap lam w) =
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let next := threeStepWeightMap lam w
  let H := threeStepWeightEnergy lam w
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hrawPos : ∀ i, 0 < raw i := by
    intro i
    dsimp [raw, threeStepUnnormalizedNextWeight]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (heval i))
  have hnextPos : ∀ i, 0 < next i := by
    intro i
    dsimp [next]
    exact threeStepWeightMap_pos (hw i)
      (by simpa [threeStepWeightPolynomial_eval] using heval i) hH
  have hdetRaw : (finiteMomentGram 3 lam raw).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hrawPos
  have hdetNext : (finiteMomentGram 3 lam next).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hnextPos
  have hscale : raw = fun i ↦ H * next i := by
    funext i
    dsimp [raw, next, H, threeStepUnnormalizedNextWeight,
      threeStepWeightMap]
    rw [threeStepWeightPolynomial_eval]
    change w i * threeStepWeightEval lam w (lam i) ^ 2 =
      threeStepWeightEnergy lam w *
        (w i * threeStepWeightEval lam w (lam i) ^ 2 /
          threeStepWeightEnergy lam w)
    rw [mul_comm (threeStepWeightEnergy lam w),
      div_mul_cancel₀ _ hH.ne']
  have hdetScaled :
      (finiteMomentGram 3 lam (fun i ↦ H * next i)).det ≠ 0 := by
    rw [← hscale]
    exact hdetRaw
  change threeStepWeightPolynomial lam next =
    threeStepWeightPolynomial lam raw
  rw [hscale]
  symm
  exact threeStepWeightPolynomial_const_mul
    hH.ne' hdetNext hdetScaled

/-! ## Support-aware returned-partner jet -/

/-- The returned-partner moment identity only uses the fixed
product on the support of the base measure. This is the form needed in a
finite ambient external family, where all unused external coordinates have
zero base mass. -/
theorem threeStepWeightPolynomialVariation_returnedPartner_externalInsertion_of_support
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
    threeStepWeightPolynomialVariation_next_externalInsertion_of_support
      h hdetP hdetQ hwh hcore hneutral j
  have hpOutMoment :=
    threeStepWeightPolynomialVariation_returnedCore_externalInsertion_of_support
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
      · simp [zOut, threeStepExternalReturnedCoreDirection, nu,
          threeStepUnnormalizedNextWeight, hwi]
      · have hih : i ≠ h := by
          intro hi
          subst i
          exact hwi hwh
        have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
          simpa [P, Q, nu] using hcore i hwi hih
        have hnu : nu i = w i * P.eval (lam i) ^ 2 := by rfl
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
        · have hih : i ≠ h := by
            intro hi
            subst i
            exact hwi hwh
          have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
            simpa [P, Q, nu] using hcore i hwi hih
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

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The selected-coordinate returned-partner cubic jet in the full finite
external family is the normalized partner-kernel jet. -/
theorem fiveNodeActualExternalReturnedPartnerPolynomialVariation_eq_kernel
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
    let lamA := fiveNodeExternalAmbientSpectrum lam eta
    let wA := fiveNodeExternalAmbientWeight w 0
    let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
    let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
    let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
    let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
    threeStepWeightPolynomialVariation lam
        (threeStepUnnormalizedNextWeight lam w) zPartner =
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k) := by
  dsimp only
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let raw := threeStepUnnormalizedNextWeight lam w
  let rawA := threeStepUnnormalizedNextWeight lamA wA
  let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
  let pOutA := threeStepWeightPolynomialVariation lamA wA zOutA
  let pOut := threeStepWeightPolynomialVariation lam w zOut
  let zPartnerA := threeStepExternalReturnedPartnerDirection
    lamA wA insertion C0
  let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
  let qOutA := threeStepWeightPolynomialVariation lamA rawA zPartnerA
  let qOut := threeStepWeightPolynomialVariation lam raw zPartner
  have hdetPA : (finiteMomentGram 3 lamA wA).det ≠ 0 := by
    simpa [lamA, wA, finiteMomentGram_fiveNodeExternalAmbientWeight_zero]
      using hdetP
  have hdetQA : (finiteMomentGram 3 lamA rawA).det ≠ 0 := by
    simpa [lamA, wA, rawA,
      finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero] using hdetQ
  have hPA : threeStepWeightPolynomial lamA wA =
      threeStepWeightPolynomial lam w := by
    simpa [lamA, wA] using
      threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero
        (κ := κ) lam eta w
  have hQA : threeStepWeightPolynomial lamA rawA =
      threeStepWeightPolynomial lam raw := by
    simpa [lamA, wA, rawA, raw] using
      threeStepWeightPolynomial_raw_fiveNodeExternalAmbientWeight_zero
        (κ := κ) lam eta w
  have hsupport (x : Sum (Fin 5) κ) (hx : wA x ≠ 0)
      (hxk : x ≠ Sum.inr k) :
      (threeStepWeightPolynomial lamA wA).eval (lamA x) *
        (threeStepWeightPolynomial lamA rawA).eval (lamA x) = C0 := by
    cases x with
    | inl i =>
        simpa [hPA, hQA, lamA, fiveNodeExternalAmbientSpectrum] using
          hproduct i
    | inr j => exact (hx (by simp [wA])).elim
  have hneutralA :
      (threeStepWeightPolynomial lamA wA).eval (lamA (Sum.inr k)) *
        (threeStepWeightPolynomial lamA rawA).eval (lamA (Sum.inr k)) =
          -C0 := by
    simpa [hPA, hQA, lamA, fiveNodeExternalAmbientSpectrum] using hneutral
  have hmomentA :=
    threeStepWeightPolynomialVariation_returnedPartner_externalInsertion_of_support
      (lam := lamA) (w := wA) (Sum.inr k) hC0 hdetPA hdetQA
      (by simp [wA]) hsupport hneutralA
  have hzOutExt : zOutA = fiveNodeExternalAmbientWeight (κ := κ) zOut 0 := by
    funext x
    cases x with
    | inl i => simp [zOut, fiveNodeExternalAmbientWeight]
    | inr j =>
        simp [zOutA, threeStepExternalReturnedCoreDirection, wA,
          fiveNodeExternalAmbientWeight]
  have hpOutEq : pOutA = pOut := by
    change threeStepWeightPolynomialVariation lamA wA zOutA =
      threeStepWeightPolynomialVariation lam w zOut
    rw [hzOutExt]
    simpa [lamA, wA] using
      threeStepWeightPolynomialVariation_fiveNodeExternalAmbientWeight_zero
        (κ := κ) eta hdetP (z := zOut)
  have hrawExt : rawA = fiveNodeExternalAmbientWeight (κ := κ) raw 0 := by
    funext x
    have hx := congrFun
      (threeStepUnnormalizedNextWeight_fiveNodeExternalAmbientWeight_zero
        (κ := κ) lam eta w) x
    change rawA x = fiveNodeExternalAmbientWeight (κ := κ) raw 0 x
    rw [show rawA x =
        threeStepUnnormalizedNextWeight
          (fiveNodeExternalAmbientSpectrum lam eta)
          (fiveNodeExternalAmbientWeight w 0) x by rfl,
      hx]
    cases x <;> simp [raw, fiveNodeExternalAmbientWeight]
  have hzPartnerExt :
      zPartnerA = fiveNodeExternalAmbientWeight (κ := κ) zPartner 0 := by
    funext x
    cases x with
    | inl i =>
        rw [show fiveNodeExternalAmbientWeight (κ := κ) zPartner 0
            (Sum.inl i) = zPartner i by
          simp [fiveNodeExternalAmbientWeight]]
        simp only [zPartnerA, threeStepExternalReturnedPartnerDirection,
          zPartner, threeStepUnnormalizedNextWeightVariation]
        rw [hPA]
        rw [show threeStepWeightPolynomialVariation lamA wA
            (threeStepExternalReturnedCoreDirection lamA wA insertion C0) =
              pOutA by rfl,
          hpOutEq]
        have hz :
            threeStepExternalReturnedCoreDirection lamA wA insertion C0
                (Sum.inl i) = zOut i := by rfl
        rw [hz]
        simp [lamA, wA, zOut, pOut, fiveNodeExternalAmbientSpectrum,
          fiveNodeExternalAmbientWeight]
    | inr j =>
        simp [zPartnerA, threeStepExternalReturnedPartnerDirection,
          zOutA, threeStepExternalReturnedCoreDirection, wA,
          fiveNodeExternalAmbientWeight]
  have hqOutEq : qOutA = qOut := by
    change threeStepWeightPolynomialVariation lamA rawA zPartnerA =
      threeStepWeightPolynomialVariation lam raw zPartner
    rw [hrawExt, hzPartnerExt]
    simpa [lamA] using
      threeStepWeightPolynomialVariation_fiveNodeExternalAmbientWeight_zero
        (κ := κ) eta hdetQ (z := zPartner)
  have hmoment : ∀ j : Fin 3,
      ∑ i, raw i * qOut.eval (lam i) * lam i ^ (j : ℕ) =
        4 * C0 * (threeStepWeightPolynomial lam w).eval (eta k) *
          (eta k) ^ (j : ℕ) := by
    intro j
    have h := hmomentA j
    change ∑ i, rawA i * qOutA.eval (lamA i) * lamA i ^ (j : ℕ) =
      4 * C0 * (threeStepWeightPolynomial lamA wA).eval
        (lamA (Sum.inr k)) * lamA (Sum.inr k) ^ (j : ℕ) at h
    rw [hqOutEq, hPA] at h
    simpa [rawA, hrawExt, raw, wA, lamA,
      Fintype.sum_sum_type, fiveNodeExternalAmbientSpectrum] using h
  have hkernel :=
    threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
      lam raw zPartner (eta k)
        (4 * C0 * (threeStepWeightPolynomial lam w).eval (eta k))
        hdetQ hmoment
  rw [hkernel]
  simp [threeStepNormalizedPartnerReproducingKernel]
  ring

/-- The returned cubic jets produce exactly the canonical numerator, without any assertion about unused zero-weight external nodes. -/
theorem fiveNodeActualExternalReturnedPolynomialCombination_eq_kernel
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
    let lamA := fiveNodeExternalAmbientSpectrum lam eta
    let wA := fiveNodeExternalAmbientWeight w 0
    let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
    let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
    let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
    let pOut := threeStepWeightPolynomialVariation lam w zOut
    let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
    let qOut := threeStepWeightPolynomialVariation
      lam (threeStepUnnormalizedNextWeight lam w) zPartner
    threeStepWeightPolynomial lam w * qOut +
        threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) * pOut =
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        (threeStepWeightPolynomial lam w *
            threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k) -
          threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) *
            threeStepReproducingKernelPolynomial lam w (eta k)) := by
  dsimp only
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
  let pOut := threeStepWeightPolynomialVariation lam w zOut
  let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
  let qOut := threeStepWeightPolynomialVariation
    lam (threeStepUnnormalizedNextWeight lam w) zPartner
  have hp : pOut =
      C (-4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        threeStepReproducingKernelPolynomial lam w (eta k) := by
    simpa [pOut, zOut, zOutA, lamA, wA, insertion,
      fiveNodeActualExternalReturnedCorePolynomialVariation] using
      fiveNodeActualExternalReturnedCorePolynomialVariation_eq_kernel
        (lam := lam) (w := w) (eta := eta) (C0 := C0) k
        hC0 hdetP hdetQ hproduct hneutral
  have hq : qOut =
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k) := by
    simpa [qOut, zPartner, zOut, zOutA, lamA, wA, insertion] using
      fiveNodeActualExternalReturnedPartnerPolynomialVariation_eq_kernel
        (lam := lam) (w := w) (eta := eta) (C0 := C0) k
        hC0 hdetP hdetQ hproduct hneutral
  change threeStepWeightPolynomial lam w * qOut +
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) * pOut = _
  rw [hp, hq]
  simp only [C_mul]
  norm_num
  ring

/-! ## Top-coefficient evaluation of the response quotient -/

/-- The linear functional used by the collision-safe normal is exactly
evaluation at the missing root of the returned affine quotient. -/
theorem fiveNode_continuedNormalLinearFunctional_eq_quotient_eval
    (lam : Fin 5 → ℝ) {alpha theta : ℝ} {S : ℝ[X]}
    (hS : S.natDegree ≤ 5) :
    S.coeff 4 +
        (-theta - (fiveNodeCompletedNodalPolynomial lam alpha).coeff 5) *
          S.coeff 5 =
      ((((X - C theta) * S) /ₘ Lagrange.nodal Finset.univ lam).eval
        alpha) := by
  let D := Lagrange.nodal Finset.univ lam
  let G := (X - C theta) * S
  have hD : D.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D, Lagrange.natDegree_nodal]
  have hGdeg : G.natDegree ≤ 6 := by
    dsimp [G]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (by rw [Polynomial.natDegree_X_sub_C]) hS |>.trans
        (by omega))
  have hS6 : S.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hS.trans_lt (by omega))
  have hG6 : G.coeff 6 = S.coeff 5 := by
    have hc := Polynomial.coeff_X_sub_C_mul
      (p := S) (r := theta) (a := 5)
    simpa [G, hS6] using hc
  have hG5 : G.coeff 5 = S.coeff 4 - theta * S.coeff 5 := by
    simpa [G] using (Polynomial.coeff_X_sub_C_mul
      (p := S) (r := theta) (a := 4))
  have hD5 :
      (fiveNodeCompletedNodalPolynomial lam alpha).coeff 5 =
        D.coeff 4 - alpha := by
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    have hc := Polynomial.coeff_mul_X_sub_C
      (p := D) (r := alpha) (a := 4)
    have hDlead : D.coeff 5 = 1 :=
      (Polynomial.isMonicOfDegree_iff D 5).mp hD |>.2
    simpa [D, hDlead] using hc
  rw [show (X - C theta) * S = G by rfl,
    fiveNode_divByMonic_quintic_eq_topQuotient hD hGdeg]
  simp [fiveNodeMonicQuinticTopQuotient, hG6, hG5, hD5]
  ring

/-! ## Derivative of the ordinary-power normal -/

/-- A normalization-free version of the continued normal.  It is locally
equal to `fiveNodeContinuedFactorNormalAtMissingRoot` on the positive
regular locus, but its partner cubic is written using the raw next measure,
which is the convenient form for differentiation. -/
def fiveNodeRawContinuedFactorNormalAtMissingRoot
    (lam : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  let R := threeStepWeightPolynomial lam w *
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) -
      fiveNodeCompletedNodalPolynomial lam alpha
  R.coeff 4 +
    (-fiveNodeCurrentRecoveryPivot lam w -
        (fiveNodeCompletedNodalPolynomial lam alpha).coeff 5) *
      R.coeff 5

theorem fiveNodeContinuedFactorNormalAtMissingRoot_eq_raw
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0) :
    fiveNodeContinuedFactorNormalAtMissingRoot lam alpha w =
      fiveNodeRawContinuedFactorNormalAtMissingRoot lam alpha w := by
  have hQ := fiveNode_threeStepWeightPolynomial_map_eq_unnormalized
    hlam hw heval
  unfold fiveNodeContinuedFactorNormalAtMissingRoot
    fiveNodeVirtualCubicProductDefect
    fiveNodeRawContinuedFactorNormalAtMissingRoot
  rw [hQ]

/-- Coefficientwise chain rule for the raw collision-safe normal. -/
theorem HasDerivAt.fiveNodeRawContinuedFactorNormalAtMissingRoot
    {lam w z : Fin 5 → ℝ} {W : ℝ → Fin 5 → ℝ}
    (hlam : Function.Injective lam)
    {alpha theta C0 : ℝ}
    (hW : HasDerivAt W z 0) (hW0 : W 0 = w)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hfactor :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (htheta : fiveNodeCurrentRecoveryPivot lam w = theta) :
    let P := threeStepWeightPolynomial lam w
    let raw := threeStepUnnormalizedNextWeight lam w
    let Q := threeStepWeightPolynomial lam raw
    let p := threeStepWeightPolynomialVariation lam w z
    let zraw := threeStepUnnormalizedNextWeightVariation lam w z
    let q := threeStepWeightPolynomialVariation lam raw zraw
    let S := P * q + Q * p
    HasDerivAt
      (fun s ↦ ProofProject.fiveNodeRawContinuedFactorNormalAtMissingRoot
        lam alpha (W s))
      (S.coeff 4 +
        (-theta - (fiveNodeCompletedNodalPolynomial lam alpha).coeff 5) *
          S.coeff 5) 0 := by
  dsimp only
  let Pcurve : ℝ → ℝ[X] := fun s ↦ threeStepWeightPolynomial lam (W s)
  let rawCurve : ℝ → Fin 5 → ℝ := fun s ↦
    threeStepUnnormalizedNextWeight lam (W s)
  let Qcurve : ℝ → ℝ[X] := fun s ↦ threeStepWeightPolynomial lam (rawCurve s)
  let P := threeStepWeightPolynomial lam w
  let raw := threeStepUnnormalizedNextWeight lam w
  let Q := threeStepWeightPolynomial lam raw
  let p := threeStepWeightPolynomialVariation lam w z
  let zraw := threeStepUnnormalizedNextWeightVariation lam w z
  let q := threeStepWeightPolynomialVariation lam raw zraw
  let S := P * q + Q * p
  let D := fiveNodeCompletedNodalPolynomial lam alpha
  let Rcurve : ℝ → ℝ[X] := fun s ↦ Pcurve s * Qcurve s - D
  have hraw : HasDerivAt rawCurve zraw 0 := by
    simpa [rawCurve, zraw] using
      HasDerivAt.fiveNode_threeStepUnnormalizedNextWeight hW hW0 hdetP
  have hraw0 : rawCurve 0 = raw := by
    simp [rawCurve, raw, hW0]
  have hP1 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
    hW hW0 hdetP (1 : Fin 3)
  have hP2 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
    hW hW0 hdetP (2 : Fin 3)
  have hQ1 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
    hraw hraw0 hdetQ (1 : Fin 3)
  have hQ2 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
    hraw hraw0 hdetQ (2 : Fin 3)
  have hR5raw := (hP2.add hQ2).sub_const (D.coeff 5)
  have hR5 : HasDerivAt (fun s ↦ (Rcurve s).coeff 5)
      (p.coeff 2 + q.coeff 2) 0 := by
    apply hR5raw.congr_of_eventuallyEq
    filter_upwards [] with s
    dsimp [Rcurve, Pcurve, Qcurve]
    rw [Polynomial.coeff_sub,
      fiveNode_monicCubic_mul_monicCubic_coeff_five
        (threeStepWeightPolynomial_isMonicOfDegree lam (W s))
        (threeStepWeightPolynomial_isMonicOfDegree lam (rawCurve s))]
  have hR4raw :=
    (((hP1.add (hP2.mul hQ2)).add hQ1).sub_const (D.coeff 4))
  have hR4raw' : HasDerivAt
      (fun s ↦
        ((Pcurve s).coeff 1 + (Pcurve s).coeff 2 * (Qcurve s).coeff 2 +
          (Qcurve s).coeff 1) - D.coeff 4)
      (p.coeff 1 +
        (p.coeff 2 * Q.coeff 2 + P.coeff 2 * q.coeff 2) +
        q.coeff 1) 0 := by
    convert hR4raw using 1 <;>
      first | rfl |
        simp [Pcurve, Qcurve, rawCurve, P, Q, p, q, raw, hW0]
  have hR4 : HasDerivAt (fun s ↦ (Rcurve s).coeff 4)
      (p.coeff 1 +
        (p.coeff 2 * Q.coeff 2 + P.coeff 2 * q.coeff 2) +
        q.coeff 1) 0 := by
    apply hR4raw'.congr_of_eventuallyEq
    filter_upwards [] with s
    dsimp [Rcurve, Pcurve, Qcurve]
    rw [Polynomial.coeff_sub,
      monicCubic_mul_monicCubic_coeff_four
        (threeStepWeightPolynomial_isMonicOfDegree lam (W s))
        (threeStepWeightPolynomial_isMonicOfDegree lam (rawCurve s))]
  have hfactorD : P * Q - C C0 = D := by
    simpa [P, Q, raw, D,
      fiveNodeCompletedNodalPolynomial_eq_lagrange] using hfactor
  have hRbase : P * Q - D = C C0 := by
    rw [← hfactorD]
    ring
  have hR5zero : (Rcurve 0).coeff 5 = 0 := by
    have hR0 : Rcurve 0 = P * Q - D := by
      simp [Rcurve, Pcurve, Qcurve, rawCurve, P, Q, raw, hW0]
    rw [hR0, hRbase]
    simp
  have hpivotDiff : DifferentiableAt ℝ
      (fiveNodeCurrentRecoveryPivot lam) w :=
    (contDiffAt_fiveNodeCurrentRecoveryPivot hlam hdetP henergy).differentiableAt
      (by simp)
  have hpivot : HasDerivAt
      (fun s ↦ fiveNodeCurrentRecoveryPivot lam (W s))
      ((fderiv ℝ (fiveNodeCurrentRecoveryPivot lam) w) z) 0 :=
    hpivotDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW hW0.symm
  have hcoefficient := hpivot.neg.sub_const (D.coeff 5)
  have hproduct := hcoefficient.mul hR5
  have hsum := hR4.add hproduct
  have hSdegP := threeStepWeightPolynomialVariation_natDegree_le_two
    (lam := lam) (w := w) (z := z)
  have hSdegQ := threeStepWeightPolynomialVariation_natDegree_le_two
    (lam := lam) (w := raw) (z := zraw)
  have hPtop := fiveNode_cubic_mul_quadratic_top_coefficients
    (threeStepWeightPolynomial_isMonicOfDegree lam w) hSdegQ
  have hQtop := fiveNode_cubic_mul_quadratic_top_coefficients
    (threeStepWeightPolynomial_isMonicOfDegree lam raw) hSdegP
  have hS5 : S.coeff 5 = p.coeff 2 + q.coeff 2 := by
    dsimp [S]
    rw [Polynomial.coeff_add, hPtop.1, hQtop.1]
    ring
  have hS4 : S.coeff 4 =
      p.coeff 1 +
        (p.coeff 2 * Q.coeff 2 + P.coeff 2 * q.coeff 2) +
        q.coeff 1 := by
    dsimp [S]
    rw [Polynomial.coeff_add, hPtop.2, hQtop.2]
    ring
  have hcurveEq :
      (fun s ↦ ProofProject.fiveNodeRawContinuedFactorNormalAtMissingRoot
        lam alpha (W s)) =
      (fun s ↦ (Rcurve s).coeff 4 +
        (-fiveNodeCurrentRecoveryPivot lam (W s) - D.coeff 5) *
          (Rcurve s).coeff 5) := by
    funext s
    rfl
  rw [hcurveEq]
  apply hsum.congr_deriv
  change _ = S.coeff 4 + (-theta - D.coeff 5) * S.coeff 5
  rw [hR5zero, hS4, hS5]
  simp [hW0, htheta]

/-! ## The actual first derivative -/

/-- Calculus half of the actual first-jet bridge, before identifying the
top-coefficient functional with the kernel response. -/
theorem hasDerivAt_fiveNodeRawContinuedFactorNormalAtMissingRoot_externalSingleMass
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} (k : κ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    {C0 alpha theta : ℝ} (hC0 : C0 ≠ 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hfactor :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (htheta : fiveNodeCurrentRecoveryPivot lam w = theta) :
    let P := threeStepWeightPolynomial lam w
    let raw := threeStepUnnormalizedNextWeight lam w
    let Q := threeStepWeightPolynomial lam raw
    let lamA := fiveNodeExternalAmbientSpectrum lam eta
    let wA := fiveNodeExternalAmbientWeight w 0
    let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
    let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
    let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
    let pOut := threeStepWeightPolynomialVariation lam w zOut
    let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
    let qOut := threeStepWeightPolynomialVariation lam raw zPartner
    let S := P * qOut + Q * pOut
    HasDerivAt
      (fun s ↦ fiveNodeRawContinuedFactorNormalAtMissingRoot lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0
          (fiveNodeExternalSingleMass k s)))
      (S.coeff 4 +
        (-theta - (fiveNodeCompletedNodalPolynomial lam alpha).coeff 5) *
          S.coeff 5) 0 := by
  dsimp only
  let P := threeStepWeightPolynomial lam w
  let raw := threeStepUnnormalizedNextWeight lam w
  let Q := threeStepWeightPolynomial lam raw
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
  let pOut := threeStepWeightPolynomialVariation lam w zOut
  let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
  let qOut := threeStepWeightPolynomialVariation lam raw zPartner
  let S := P * qOut + Q * pOut
  let curve : ℝ → Fin 5 → ℝ := fun s ↦
    fiveNodeExternalReturnedCoreRescaled lam eta w C0
      (fiveNodeExternalSingleMass k s)
  have hdetP : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hPne (i : Fin 5) : P.eval (lam i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [show (threeStepWeightPolynomial lam w).eval (lam i) =
        P.eval (lam i) by rfl, hz, zero_mul] at hi
    exact hC0 hi.symm
  have hrawPos (i : Fin 5) : 0 < raw i := by
    dsimp [raw, threeStepUnnormalizedNextWeight]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetQ : (finiteMomentGram 3 lam raw).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hrawPos
  have henergy : threeStepWeightEnergy lam w ≠ 0 :=
    (fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hcurve : HasDerivAt curve (fun i ↦ zOut i - w i) 0 := by
    simpa [curve, lamA, wA, insertion, zOutA, zOut] using
      hasDerivAt_fiveNodeExternalReturnedCoreRescaled_singleMass
        (lam := lam) (w := w) (eta := eta) (C0 := C0) k
        hC0 hdetP hdetQ hproduct
  have hcurve0 : curve 0 = w := by
    have hmass0 : fiveNodeExternalSingleMass k 0 = 0 := by
      funext j
      simp [fiveNodeExternalSingleMass]
    rw [show curve 0 = fiveNodeExternalReturnedCoreRescaled
        lam eta w C0 0 by simp [curve, hmass0]]
    exact fiveNodeExternalReturnedCoreRescaled_zero_of_product
      (lam := lam) (w := w) (eta := eta) hC0 hproduct
  have hpSub : threeStepWeightPolynomialVariation lam w
      (fun i ↦ zOut i - w i) = pOut := by
    change threeStepWeightPolynomialVariation lam w (zOut - w) = pOut
    simpa [pOut] using
      threeStepWeightPolynomialVariation_sub_radial
        (lam := lam) (w := w) (z := zOut) hdetP
  have hzrawSub : threeStepUnnormalizedNextWeightVariation lam w
      (fun i ↦ zOut i - w i) = zPartner - raw := by
    change threeStepUnnormalizedNextWeightVariation lam w (zOut - w) = _
    simpa [zPartner, raw] using
      threeStepUnnormalizedNextWeightVariation_sub_radial
        (lam := lam) (w := w) (z := zOut) hdetP
  have hqSub : threeStepWeightPolynomialVariation lam raw
      (zPartner - raw) = qOut := by
    simpa [qOut] using
      threeStepWeightPolynomialVariation_sub_radial
        (lam := lam) (w := raw) (z := zPartner) hdetQ
  have hrawDeriv :=
    HasDerivAt.fiveNodeRawContinuedFactorNormalAtMissingRoot
      (lam := lam) (w := w) (z := fun i ↦ zOut i - w i)
      (W := curve) hlam hcurve hcurve0 hdetP henergy hdetQ hfactor htheta
  simpa [P, raw, Q, S, hpSub, hzrawSub, hqSub, curve] using hrawDeriv

/-- Algebraic half of the actual first-jet bridge. -/
theorem fiveNodeExternalCompletionResponse_eval_eq_returnedLinearFunctional
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} (k : κ)
    {C0 alpha theta : ℝ}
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
    let P := threeStepWeightPolynomial lam w
    let raw := threeStepUnnormalizedNextWeight lam w
    let Q := threeStepWeightPolynomial lam raw
    let lamA := fiveNodeExternalAmbientSpectrum lam eta
    let wA := fiveNodeExternalAmbientWeight w 0
    let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
    let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
    let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
    let pOut := threeStepWeightPolynomialVariation lam w zOut
    let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
    let qOut := threeStepWeightPolynomialVariation lam raw zPartner
    let S := P * qOut + Q * pOut
    S.coeff 4 +
        (-theta - (fiveNodeCompletedNodalPolynomial lam alpha).coeff 5) *
          S.coeff 5 =
      (fiveNodeExternalCompletionResponse lam eta w C0 theta k).eval alpha := by
  dsimp only
  let P := threeStepWeightPolynomial lam w
  let raw := threeStepUnnormalizedNextWeight lam w
  let Q := threeStepWeightPolynomial lam raw
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
  let pOut := threeStepWeightPolynomialVariation lam w zOut
  let zPartner := threeStepUnnormalizedNextWeightVariation lam w zOut
  let qOut := threeStepWeightPolynomialVariation lam raw zPartner
  let S := P * qOut + Q * pOut
  have hcombo : S =
      C (4 * P.eval (eta k)) *
        (P * threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k) -
          Q * threeStepReproducingKernelPolynomial lam w (eta k)) := by
    simpa [P, raw, Q, lamA, wA, insertion, zOutA, zOut, pOut,
      zPartner, qOut, S] using
      fiveNodeActualExternalReturnedPolynomialCombination_eq_kernel
        (lam := lam) (w := w) (eta := eta) (C0 := C0) k
        hC0 hdetP hdetQ hproduct hneutral
  have hSdeg : S.natDegree ≤ 5 := by
    have hpdeg := threeStepWeightPolynomialVariation_natDegree_le_two
      (lam := lam) (w := w) (z := zOut)
    have hqdeg := threeStepWeightPolynomialVariation_natDegree_le_two
      (lam := lam) (w := raw) (z := zPartner)
    dsimp [S]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add
          (threeStepWeightPolynomial_isMonicOfDegree lam w).natDegree_eq.le
          hqdeg |>.trans (by omega)))
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add
          (threeStepWeightPolynomial_isMonicOfDegree lam raw).natDegree_eq.le
          hpdeg |>.trans (by omega))))
  have hlinear := fiveNode_continuedNormalLinearFunctional_eq_quotient_eval
    lam (alpha := alpha) (theta := theta) hSdeg
  have hD : (Lagrange.nodal Finset.univ lam).IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [Lagrange.natDegree_nodal]
  let K := P * threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k) -
    Q * threeStepReproducingKernelPolynomial lam w (eta k)
  have hKdeg : K.natDegree ≤ 5 := by
    have hkP := threeStepReproducingKernelPolynomial_natDegree_le_two
      lam w (eta k)
    have hkQ : (threeStepNormalizedPartnerReproducingKernel
        lam w C0 (eta k)).natDegree ≤ 2 := by
      dsimp [threeStepNormalizedPartnerReproducingKernel]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (threeStepReproducingKernelPolynomial_natDegree_le_two
          lam raw (eta k))
    dsimp [K]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add
          (threeStepWeightPolynomial_isMonicOfDegree lam w).natDegree_eq.le
          hkQ |>.trans (by omega)))
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add
          (threeStepWeightPolynomial_isMonicOfDegree lam raw).natDegree_eq.le
          hkP |>.trans (by omega))))
  have hGdeg : ((X - C theta) * K).natDegree ≤ 6 :=
    Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (by rw [Polynomial.natDegree_X_sub_C]) hKdeg |>.trans
        (by omega))
  have hquotient :
      (((X - C theta) * S) /ₘ Lagrange.nodal Finset.univ lam) =
        fiveNodeExternalCompletionResponse lam eta w C0 theta k := by
    rw [hcombo]
    have hnum :
        (X - C theta) * (C (4 * P.eval (eta k)) * K) =
          C (4 * P.eval (eta k)) * ((X - C theta) * K) := by ring
    rw [show P * threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k) -
          Q * threeStepReproducingKernelPolynomial lam w (eta k) = K by rfl,
      hnum,
      fiveNode_divByMonic_quintic_C_mul (4 * P.eval (eta k)) hD hGdeg]
    rfl
  rw [hlinear, hquotient]

/-- The external first derivative of the collision-safe missing-root
normal is evaluation of the canonical response at the missing root.
This statement remains valid at `alpha = lam i`. -/
theorem hasDerivAt_fiveNodeContinuedFactorNormalAtMissingRoot_externalSingleMass
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} (k : κ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    {C0 alpha theta : ℝ} (hC0 : 0 < C0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0)
    (hfactor :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (htheta : fiveNodeCurrentRecoveryPivot lam w = theta) :
    HasDerivAt
      (fun s ↦ fiveNodeContinuedFactorNormalAtMissingRoot lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0
          (fiveNodeExternalSingleMass k s)))
      ((fiveNodeExternalCompletionResponse lam eta w C0 theta k).eval alpha)
      0 := by
  let P := threeStepWeightPolynomial lam w
  let raw := threeStepUnnormalizedNextWeight lam w
  let curve : ℝ → Fin 5 → ℝ := fun s ↦
    fiveNodeExternalReturnedCoreRescaled lam eta w C0
      (fiveNodeExternalSingleMass k s)
  have hdetP : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hPne (i : Fin 5) : P.eval (lam i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [show (threeStepWeightPolynomial lam w).eval (lam i) =
        P.eval (lam i) by rfl, hz, zero_mul] at hi
    exact hC0.ne' hi.symm
  have hrawPos (i : Fin 5) : 0 < raw i := by
    dsimp [raw, threeStepUnnormalizedNextWeight]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetQ : (finiteMomentGram 3 lam raw).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hrawPos
  have hraw :=
    hasDerivAt_fiveNodeRawContinuedFactorNormalAtMissingRoot_externalSingleMass
      (lam := lam) (w := w) (eta := eta) k hlam hw hC0.ne'
      hproduct hfactor htheta
  have hvalue :=
    fiveNodeExternalCompletionResponse_eval_eq_returnedLinearFunctional
      (lam := lam) (w := w) (eta := eta) k (alpha := alpha)
      (theta := theta) hC0.ne' hdetP hdetQ hproduct hneutral
  have hrawFinal : HasDerivAt
      (fun s ↦ fiveNodeRawContinuedFactorNormalAtMissingRoot lam alpha
        (curve s))
      ((fiveNodeExternalCompletionResponse lam eta w C0 theta k).eval alpha)
      0 := by
    exact hraw.congr_deriv hvalue
  have hcurve0 : curve 0 = w := by
    have hmass0 : fiveNodeExternalSingleMass k 0 = 0 := by
      funext j
      simp [fiveNodeExternalSingleMass]
    rw [show curve 0 = fiveNodeExternalReturnedCoreRescaled
        lam eta w C0 0 by simp [curve, hmass0]]
    exact fiveNodeExternalReturnedCoreRescaled_zero_of_product
      (lam := lam) (w := w) (eta := eta) hC0.ne' hproduct
  have hcurveDeriv :=
    hasDerivAt_fiveNodeExternalReturnedCoreRescaled_singleMass
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
      hC0.ne' hdetP hdetQ hproduct
  have hcurveTendsto : Tendsto curve (nhds (0 : ℝ)) (nhds w) := by
    have hc : ContinuousAt curve 0 := by
      simpa [curve] using hcurveDeriv.continuousAt
    simpa [hcurve0] using hc.tendsto
  have hpos : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < curve s i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ curve s i) (nhds (0 : ℝ)) (nhds (w i)) := by
      simpa only [Function.comp_def] using
        (continuousAt_apply i w).tendsto.comp hcurveTendsto
    exact hi.eventually (eventually_gt_nhds (hw i))
  have hregular : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      (threeStepWeightPolynomial lam (curve s)).eval (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto
        (fun s ↦ (threeStepWeightPolynomial lam (curve s)).eval (lam i))
        (nhds (0 : ℝ)) (nhds (P.eval (lam i))) := by
      simpa only [threeStepWeightPolynomial_eval, Function.comp_def, P] using
        (contDiffAt_threeStepWeightEval lam hdetP (lam i)).continuousAt.tendsto.comp
          hcurveTendsto
    exact hi.eventually (eventually_ne_nhds (hPne i))
  have heq :
      (fun s ↦ fiveNodeContinuedFactorNormalAtMissingRoot
        lam alpha (curve s)) =ᶠ[nhds 0]
      (fun s ↦ fiveNodeRawContinuedFactorNormalAtMissingRoot
        lam alpha (curve s)) := by
    filter_upwards [hpos, hregular] with s hs hr
    exact fiveNodeContinuedFactorNormalAtMissingRoot_eq_raw hlam hs hr
  simpa [curve] using hrawFinal.congr_of_eventuallyEq heq
  

/-- The continued missing-root normal vanishes at an exact five-node fixed
pair. -/
theorem fiveNodeContinuedFactorNormalAtMissingRoot_eq_zero_of_fixedPair
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {C0 alpha : ℝ} (hw : ∀ i, 0 < w i)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0)
    (hfactor :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha)) :
    fiveNodeContinuedFactorNormalAtMissingRoot lam alpha w = 0 := by
  rw [fiveNodeContinuedFactorNormalAtMissingRoot_eq_raw hlam hw heval]
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam
    (threeStepUnnormalizedNextWeight lam w)
  let D := fiveNodeCompletedNodalPolynomial lam alpha
  have hfactorD : P * Q - C C0 = D := by
    simpa [P, Q, D, fiveNodeCompletedNodalPolynomial_eq_lagrange] using hfactor
  have hdefect : P * Q - D = C C0 := by
    rw [← hfactorD]
    ring
  unfold fiveNodeRawContinuedFactorNormalAtMissingRoot
  change (P * Q - D).coeff 4 +
    (-fiveNodeCurrentRecoveryPivot lam w - D.coeff 5) *
      (P * Q - D).coeff 5 = 0
  rw [hdefect]
  simp

/-- The first derivative of the adapted one-sided coordinate is
the signed external coefficient. -/
theorem hasDerivAt_fiveNodeContinuedTransverseQ_externalSingleMass
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} (k : κ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    {C0 alpha theta : ℝ} (hC0 : 0 < C0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0)
    (hfactor :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (htheta : fiveNodeCurrentRecoveryPivot lam w = theta)
    (halphaTheta : alpha ≠ theta) :
    HasDerivAt
      (fun s ↦ fiveNodeContinuedTransverseQ lam alpha
        (fiveNodeExternalReturnedCoreRescaled lam eta w C0
          (fiveNodeExternalSingleMass k s)))
      (fiveNodeTransverseExternalCoefficient theta alpha
        (fiveNodeExternalCompletionResponse lam eta w C0 theta k)) 0 := by
  let response := fiveNodeExternalCompletionResponse lam eta w C0 theta k
  let curve : ℝ → Fin 5 → ℝ := fun s ↦
    fiveNodeExternalReturnedCoreRescaled lam eta w C0
      (fiveNodeExternalSingleMass k s)
  let U : ℝ → ℝ := fun s ↦
    fiveNodeContinuedFactorNormalAtMissingRoot lam alpha (curve s)
  let g : ℝ → ℝ := fun s ↦
    alpha - fiveNodeCurrentRecoveryPivot lam (curve s)
  have hdetP : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hPne (i : Fin 5) :
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hC0.ne' hi.symm
  have hrawPos (i : Fin 5) :
      0 < threeStepUnnormalizedNextWeight lam w i := by
    dsimp [threeStepUnnormalizedNextWeight]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hrawPos
  have hU : HasDerivAt U (response.eval alpha) 0 := by
    simpa [U, curve, response] using
      hasDerivAt_fiveNodeContinuedFactorNormalAtMissingRoot_externalSingleMass
        (lam := lam) (w := w) (eta := eta) k hlam hw hC0 hproduct
        hneutral hfactor htheta
  have hmass0 : fiveNodeExternalSingleMass k 0 = 0 := by
    funext j
    simp [fiveNodeExternalSingleMass]
  have hcurve0 : curve 0 = w := by
    rw [show curve 0 = fiveNodeExternalReturnedCoreRescaled
        lam eta w C0 0 by simp [curve, hmass0]]
    exact fiveNodeExternalReturnedCoreRescaled_zero_of_product
      (lam := lam) (w := w) (eta := eta) hC0.ne' hproduct
  have hU0 : U 0 = 0 := by
    rw [show U 0 = fiveNodeContinuedFactorNormalAtMissingRoot
        lam alpha w by simp [U, hcurve0]]
    exact fiveNodeContinuedFactorNormalAtMissingRoot_eq_zero_of_fixedPair
      hlam hw hPne hfactor
  have hcurveDeriv :=
    hasDerivAt_fiveNodeExternalReturnedCoreRescaled_singleMass
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
      hC0.ne' hdetP hdetQ hproduct
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOut := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  let zCurve : Fin 5 → ℝ := fun i ↦ zOut (Sum.inl i) - w i
  have hcurve : HasDerivAt curve zCurve 0 := by
    simpa [curve, lamA, wA, insertion, zOut, zCurve] using hcurveDeriv
  have henergy : threeStepWeightEnergy lam w ≠ 0 :=
    (fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hpivotDiff : DifferentiableAt ℝ
      (fiveNodeCurrentRecoveryPivot lam) w :=
    (contDiffAt_fiveNodeCurrentRecoveryPivot hlam hdetP henergy).differentiableAt
      (by simp)
  have hpivot : HasDerivAt
      (fun s ↦ fiveNodeCurrentRecoveryPivot lam (curve s))
      ((fderiv ℝ (fiveNodeCurrentRecoveryPivot lam) w) zCurve) 0 := by
    exact hpivotDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurve0.symm
  have hg : HasDerivAt g
      (-((fderiv ℝ (fiveNodeCurrentRecoveryPivot lam) w) zCurve)) 0 := by
    change HasDerivAt
      ((fun _ : ℝ ↦ alpha) -
        fun s ↦ fiveNodeCurrentRecoveryPivot lam (curve s)) _ 0
    simpa only [zero_sub] using
      (hasDerivAt_const (x := (0 : ℝ)) alpha).sub hpivot
  have hg0 : g 0 = alpha - theta := by simp [g, hcurve0, htheta]
  have hgap : g 0 ≠ 0 := by
    rw [hg0]
    exact sub_ne_zero.mpr halphaTheta
  have hquotRaw := hU.neg.div hg hgap
  have hquot : HasDerivAt (fun s ↦ -U s / g s)
      (-(response.eval alpha) / (alpha - theta)) 0 := by
    apply hquotRaw.congr_deriv
    rw [hg0]
    simp [hU0]
    field_simp [halphaTheta]
  have hconst := hquot.const_mul (Real.sign (alpha - theta))
  have hconst' : HasDerivAt
      (fun s ↦ Real.sign (alpha - theta) * (-U s / g s))
      (fiveNodeTransverseExternalCoefficient theta alpha response) 0 := by
    apply hconst.congr_deriv
    unfold fiveNodeTransverseExternalCoefficient
    ring
  have hgsign : ∀ᶠ s in nhds (0 : ℝ),
      Real.sign (g s) = Real.sign (alpha - theta) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr halphaTheta) with hneg | hpos
    · have hevent : ∀ᶠ s in nhds (0 : ℝ), g s < 0 :=
        hg.continuousAt.tendsto.eventually (eventually_lt_nhds (by
          simpa [hg0] using hneg))
      filter_upwards [hevent] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · have hevent : ∀ᶠ s in nhds (0 : ℝ), 0 < g s :=
        hg.continuousAt.tendsto.eventually (eventually_gt_nhds (by
          simpa [hg0] using hpos))
      filter_upwards [hevent] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have heq :
      (fun s ↦ fiveNodeContinuedTransverseQ lam alpha (curve s)) =ᶠ[nhds 0]
      (fun s ↦ Real.sign (alpha - theta) * (-U s / g s)) := by
    filter_upwards [hgsign] with s hs
    unfold fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
    rw [hs]
  simpa [curve, response] using hconst'.congr_of_eventuallyEq heq

end

end ProofProject
