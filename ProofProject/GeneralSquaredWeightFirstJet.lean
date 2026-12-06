module

public import ProofProject.GeneralSquaredWeightAnalyticity
public import ProofProject.GeneralCoefficientStep

@[expose] public section


/-!
# First derivatives of the canonical squared-weight map

Only the directional formulas consumed by the restart-four chart are kept.
They are degree-independent and follow directly from the moment
orthogonality of the canonical monic polynomial.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Evaluation at `t` of a lower-coefficient vector, as a continuous linear
functional. -/
def lowerPolynomialEvalCLM (r : ℕ) (t : ℝ) :
    (Fin r → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin r, (t ^ (j : ℕ)) • ContinuousLinearMap.proj (R := ℝ) j

@[simp]
theorem lowerPolynomialEvalCLM_apply
    (r : ℕ) (t : ℝ) (c : Fin r → ℝ) :
    lowerPolynomialEvalCLM r t c = lowerPolynomialEval c t := by
  simp only [lowerPolynomialEvalCLM, lowerPolynomialEval,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Directional variation of a canonical monic evaluation is evaluation of
the directional variation of its lower coefficients. -/
theorem fderiv_canonicalMonicPolynomial_eval_apply
    (r : ℕ) (lam : ι → ℝ) {w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (t : ℝ) :
    (fderiv ℝ
      (fun v : ι → ℝ ↦ (canonicalMonicPolynomial r lam v).eval t)
      w) z =
      lowerPolynomialEval
        ((fderiv ℝ (fun v : ι → ℝ ↦
          generalMonicCoefficients r lam v) w) z) t := by
  let coeff : (ι → ℝ) → (Fin r → ℝ) :=
    fun v ↦ generalMonicCoefficients r lam v
  let L := lowerPolynomialEvalCLM r t
  have hcoeff : DifferentiableAt ℝ coeff w :=
    (analyticAt_generalMonicCoefficients r lam hdet).differentiableAt
  have hderiv : HasFDerivAt
      (fun v : ι → ℝ ↦ t ^ r + L (coeff v))
      (L.comp (fderiv ℝ coeff w)) w :=
    by
      have h := (hasFDerivAt_const (x := w) (c := t ^ r)).add
        (L.hasFDerivAt.comp w hcoeff.hasFDerivAt)
      convert h using 1 <;> try rfl
      simp only [zero_add]
  have hfun :
      (fun v : ι → ℝ ↦ (canonicalMonicPolynomial r lam v).eval t) =
        (fun v ↦ t ^ r + L (coeff v)) := by
    funext v
    simp [canonicalMonicPolynomial_eval, generalMonicEval, coeff, L]
  rw [hfun, hderiv.fderiv]
  simp [coeff, L]

/-- The monic (unnormalized) residual energy.  Squared-weight normalization
cancels the value-at-zero scale, so this is the smallest energy needed for
the first-jet formula. -/
def canonicalMonicEnergy
    (r : ℕ) (lam w : ι → ℝ) : ℝ :=
  ∑ i, w i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2

theorem analyticAt_canonicalMonicEnergy
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ canonicalMonicEnergy r lam v) w := by
  unfold canonicalMonicEnergy
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  have hproj : AnalyticAt ℝ (fun v : ι → ℝ ↦ v i) w :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w
  exact hproj.mul
    ((analyticAt_canonicalMonicPolynomial_eval r lam hdet (lam i)).pow 2)

/-- The squared-weight update written with the canonical monic polynomial.
It agrees locally with `generalSquaredWeightMap` on the nonzero
value-at-zero locus. -/
def generalMonicSquaredWeightMap
    (r : ℕ) (lam w : ι → ℝ) : ι → ℝ := fun i ↦
  w i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2 /
    canonicalMonicEnergy r lam w

theorem analyticAt_generalMonicSquaredWeightMap
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (henergy : canonicalMonicEnergy r lam w ≠ 0) :
    AnalyticAt ℝ
      (fun v : ι → ℝ ↦ generalMonicSquaredWeightMap r lam v) w := by
  apply AnalyticAt.pi
  intro i
  unfold generalMonicSquaredWeightMap
  have hproj : AnalyticAt ℝ (fun v : ι → ℝ ↦ v i) w :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w
  exact (hproj.mul
      ((analyticAt_canonicalMonicPolynomial_eval r lam hdet (lam i)).pow 2)).div
    (analyticAt_canonicalMonicEnergy r lam hdet) henergy

theorem generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
    (r : ℕ) (lam w : ι → ℝ)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0) :
    generalSquaredWeightMap r lam w =
      generalMonicSquaredWeightMap r lam w := by
  let p0 := (canonicalMonicPolynomial r lam w).eval 0
  have henergy : canonicalResidualEnergy r lam w =
      p0⁻¹ ^ 2 * canonicalMonicEnergy r lam w := by
    unfold canonicalResidualEnergy canonicalMonicEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [canonicalResidualPolynomial_eval]
    dsimp [p0]
    simp only [canonicalMonicPolynomial_eval]
    ring
  funext i
  unfold generalSquaredWeightMap generalMonicSquaredWeightMap
  rw [henergy, canonicalResidualPolynomial_eval]
  dsimp [p0] at hzero ⊢
  simp only [canonicalMonicPolynomial_eval] at hzero ⊢
  field_simp [hzero]

/-- The normalized-residual and monic presentations agree on a whole
neighbourhood of every regular nonzero value-at-zero point. -/
theorem eventually_generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0) :
    (fun v : ι → ℝ ↦ generalSquaredWeightMap r lam v) =ᶠ[nhds w]
      (fun v ↦ generalMonicSquaredWeightMap r lam v) := by
  have heval : ContinuousAt
      (fun v : ι → ℝ ↦ (canonicalMonicPolynomial r lam v).eval 0) w :=
    (analyticAt_canonicalMonicPolynomial_eval
      r lam hdet 0).continuousAt
  filter_upwards [heval.eventually_ne hzero] with v hv
  exact generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
    r lam v hv

/-- First derivatives may therefore be computed in the monic presentation,
without carrying the residual value-at-zero normalization. -/
theorem fderiv_generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0) :
    fderiv ℝ (fun v : ι → ℝ ↦ generalSquaredWeightMap r lam v) w =
      fderiv ℝ (fun v ↦ generalMonicSquaredWeightMap r lam v) w := by
  exact (eventually_generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
    r lam hdet hzero).fderiv_eq

/-- Product-rule directional derivative of one monic weighted square. -/
theorem fderiv_weight_mul_canonicalMonic_sq_apply
    (r : ℕ) (lam : ι → ℝ) {w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (i : ι) :
    (fderiv ℝ
      (fun v : ι → ℝ ↦
        v i * (canonicalMonicPolynomial r lam v).eval (lam i) ^ 2)
      w) z =
      z i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2 +
        2 * w i * (canonicalMonicPolynomial r lam w).eval (lam i) *
          lowerPolynomialEval
            ((fderiv ℝ (fun v : ι → ℝ ↦
              generalMonicCoefficients r lam v) w) z) (lam i) := by
  let p (v : ι → ℝ) : ℝ :=
    (canonicalMonicPolynomial r lam v).eval (lam i)
  have hproj : DifferentiableAt ℝ (fun v : ι → ℝ ↦ v i) w := by
    let proj : (ι → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change DifferentiableAt ℝ proj w
    exact proj.differentiableAt
  have hp : DifferentiableAt ℝ p w :=
    (analyticAt_canonicalMonicPolynomial_eval r lam hdet (lam i)).differentiableAt
  have hprod := hproj.hasFDerivAt.mul (hp.hasFDerivAt.pow 2)
  have happ := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ ↦ T z)
    hprod.fderiv
  have hpApply : (fderiv ℝ p w) z =
      lowerPolynomialEval
        ((fderiv ℝ (fun v : ι → ℝ ↦
          generalMonicCoefficients r lam v) w) z) (lam i) := by
    simpa [p] using
      (fderiv_canonicalMonicPolynomial_eval_apply
        r lam hdet (lam i) (z := z))
  have hprojApply :
      (fderiv ℝ (fun v : ι → ℝ ↦ v i) w) z = z i := by
    let proj : (ι → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    have hprojDeriv : fderiv ℝ proj w = proj :=
      (proj.hasFDerivAt (x := w)).fderiv
    change (fderiv ℝ proj w) z = proj z
    rw [hprojDeriv]
  change (fderiv ℝ (fun v : ι → ℝ ↦ v i * p v ^ 2) w) z = _ at happ
  simp only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul] at happ
  rw [hpApply, hprojApply] at happ
  calc
    _ = w i * ((2 : ℕ) • p w ^ (2 - 1) *
          lowerPolynomialEval
            ((fderiv ℝ (fun v : ι → ℝ ↦
              generalMonicCoefficients r lam v) w) z) (lam i)) +
        p w ^ 2 * z i := happ
    _ = _ := by simp [p, two_smul]; ring

/-- Orthogonality kills the coefficient-variation cross term in the
directional derivative of the canonical monic energy. -/
theorem fderiv_canonicalMonicEnergy_apply
    (r : ℕ) (lam : ι → ℝ) {w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    (fderiv ℝ
      (fun v : ι → ℝ ↦
        ∑ i, v i * (canonicalMonicPolynomial r lam v).eval (lam i) ^ 2)
      w) z =
      ∑ i, z i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2 := by
  let coeff : (ι → ℝ) → (Fin r → ℝ) :=
    fun v ↦ generalMonicCoefficients r lam v
  let dc : Fin r → ℝ := (fderiv ℝ coeff w) z
  let p (v : ι → ℝ) (i : ι) : ℝ :=
    (canonicalMonicPolynomial r lam v).eval (lam i)
  have hpDiff (i : ι) : DifferentiableAt ℝ (fun v ↦ p v i) w :=
    (analyticAt_canonicalMonicPolynomial_eval r lam hdet (lam i)).differentiableAt
  have hproj (i : ι) : DifferentiableAt ℝ (fun v : ι → ℝ ↦ v i) w :=
    by
      let proj : (ι → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) i
      change DifferentiableAt ℝ proj w
      exact proj.differentiableAt
  have hterm (i : ι) : HasFDerivAt
      (fun v : ι → ℝ ↦ v i * p v i ^ 2)
      (fderiv ℝ (fun v : ι → ℝ ↦ v i * p v i ^ 2) w) w :=
    ((hproj i).mul ((hpDiff i).pow 2)).hasFDerivAt
  have hsum := HasFDerivAt.sum
    (u := (Finset.univ : Finset ι)) (fun i _ ↦ hterm i)
  have hraw := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ ↦ T z)
    hsum.fderiv
  simp only [ContinuousLinearMap.sum_apply] at hraw
  have htermApply (i : ι) :
      (fderiv ℝ (fun v : ι → ℝ ↦ v i * p v i ^ 2) w) z =
        z i * p w i ^ 2 + 2 * w i * p w i *
          lowerPolynomialEval dc (lam i) := by
    have hw := (hproj i).hasFDerivAt
    have hp := (hpDiff i).hasFDerivAt
    have hprod := hw.mul (hp.pow 2)
    have happ := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ ↦ T z)
      hprod.fderiv
    have hpApply :
        (fderiv ℝ (fun v : ι → ℝ ↦ p v i) w) z =
          lowerPolynomialEval dc (lam i) := by
      simpa [p, coeff, dc] using
        (fderiv_canonicalMonicPolynomial_eval_apply
          r lam hdet (lam i) (z := z))
    have hwApply :
        (fderiv ℝ (fun v : ι → ℝ ↦ v i) w) z = z i := by
      let proj : (ι → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) i
      have hprojDeriv : fderiv ℝ proj w = proj :=
        (proj.hasFDerivAt (x := w)).fderiv
      change (fderiv ℝ proj w) z = proj z
      rw [hprojDeriv]
    change
      (fderiv ℝ (fun v : ι → ℝ ↦ v i * p v i ^ 2) w) z = _ at happ
    simp only [ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at happ
    rw [hpApply, hwApply] at happ
    calc
      _ = w i * ((2 : ℕ) • p w i ^ (2 - 1) *
            lowerPolynomialEval dc (lam i)) +
          p w i ^ 2 * z i := happ
      _ = _ := by simp [two_smul]; ring
  rw [show
    (fun v : ι → ℝ ↦
      ∑ i, v i * (canonicalMonicPolynomial r lam v).eval (lam i) ^ 2) =
      ∑ i, (fun v : ι → ℝ ↦ v i * p v i ^ 2) by
        funext v
        simp [p]]
  rw [hraw]
  simp_rw [htermApply]
  rw [Finset.sum_add_distrib]
  have horth : ∀ j : Fin r,
      ∑ i, w i * generalMonicEval r (coeff w) (lam i) *
        lam i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal r lam w hdet
  have hcross := generalMonic_orthogonal_lowerPolynomial horth dc
  have hpEval (i : ι) : p w i = generalMonicEval r (coeff w) (lam i) := by
    simp [p, coeff, canonicalMonicPolynomial_eval]
  have hcross' :
      ∑ i, 2 * w i * p w i * lowerPolynomialEval dc (lam i) = 0 := by
    calc
      _ = 2 * ∑ i, w i * generalMonicEval r (coeff w) (lam i) *
          lowerPolynomialEval dc (lam i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hpEval]
        ring
      _ = 0 := by rw [hcross, mul_zero]
  rw [hcross', add_zero]

/-- Directional derivative of one normalized monic squared-weight block.
The orthogonality identity has already eliminated every coefficient-variation
term from the denominator derivative. -/
theorem fderiv_generalMonicSquaredWeightMap_apply
    (r : ℕ) (lam : ι → ℝ) {w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (henergy : canonicalMonicEnergy r lam w ≠ 0) (i : ι) :
    ((fderiv ℝ
      (fun v : ι → ℝ ↦ generalMonicSquaredWeightMap r lam v)
      w) z) i =
      (((z i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2 +
          2 * w i * (canonicalMonicPolynomial r lam w).eval (lam i) *
            lowerPolynomialEval
              ((fderiv ℝ (fun v : ι → ℝ ↦
                generalMonicCoefficients r lam v) w) z) (lam i)) *
          canonicalMonicEnergy r lam w -
        (w i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2) *
          (∑ j, z j *
            (canonicalMonicPolynomial r lam w).eval (lam j) ^ 2)) /
        canonicalMonicEnergy r lam w ^ 2) := by
  let num : (ι → ℝ) → ℝ := fun v ↦
    v i * (canonicalMonicPolynomial r lam v).eval (lam i) ^ 2
  let den : (ι → ℝ) → ℝ := fun v ↦ canonicalMonicEnergy r lam v
  have hnumDiff : DifferentiableAt ℝ num w := by
    exact (((ContinuousLinearMap.proj (R := ℝ) i).analyticAt w).mul
      ((analyticAt_canonicalMonicPolynomial_eval
        r lam hdet (lam i)).pow 2)).differentiableAt
  have hdenDiff : DifferentiableAt ℝ den w := by
    exact (analyticAt_canonicalMonicEnergy r lam hdet).differentiableAt
  have hmapDiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦ generalMonicSquaredWeightMap r lam v) w :=
    (analyticAt_generalMonicSquaredWeightMap
      r lam hdet henergy).differentiableAt
  have hi := hasFDerivAt_pi'.1 hmapDiff.hasFDerivAt i
  have hinv := (hasFDerivAt_inv henergy).comp w hdenDiff.hasFDerivAt
  have hquot := hnumDiff.hasFDerivAt.mul hinv
  have hquot' : HasFDerivAt
      (fun v : ι → ℝ ↦ generalMonicSquaredWeightMap r lam v i)
      (num w • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(den w ^ 2)⁻¹)).comp (fderiv ℝ den w)) +
        (den w)⁻¹ • fderiv ℝ num w) w := by
    rw [show
      (fun v : ι → ℝ ↦ generalMonicSquaredWeightMap r lam v i) =
        num * ((fun x : ℝ ↦ x⁻¹) ∘ den) by
          funext v
          simp [generalMonicSquaredWeightMap, num, den, div_eq_mul_inv]]
    exact hquot
  have huniq := hi.unique hquot'
  have happ := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ ↦ T z) huniq
  have hnumApply : (fderiv ℝ num w) z =
      z i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2 +
        2 * w i * (canonicalMonicPolynomial r lam w).eval (lam i) *
          lowerPolynomialEval
            ((fderiv ℝ (fun v : ι → ℝ ↦
              generalMonicCoefficients r lam v) w) z) (lam i) := by
    simpa [num] using
      (fderiv_weight_mul_canonicalMonic_sq_apply
        r lam hdet i (z := z))
  have hdenApply : (fderiv ℝ den w) z =
      ∑ j, z j *
        (canonicalMonicPolynomial r lam w).eval (lam j) ^ 2 := by
    simpa [den, canonicalMonicEnergy] using
      (fderiv_canonicalMonicEnergy_apply r lam hdet (z := z))
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul] at happ
  rw [hnumApply, hdenApply] at happ
  change _ = _ at happ
  rw [happ]
  dsimp [num, den]
  field_simp [henergy]
  ring

end

end ProofProject
