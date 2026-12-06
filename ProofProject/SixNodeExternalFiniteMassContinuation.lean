module

public import ProofProject.SixNodeExternalFiniteMassBarrier

@[expose] public section


/-!
# First derivatives and finite-mass continuation for external modes

This file contains the calculus layer over
`SixNodeExternalFiniteMassBarrier`: the returned-shape derivative, its
identification with the Uvarov return direction modulo radial normalization,
and the compact coordinatewise barrier.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Generic returned-shape calculus -/

/-- The Fréchet derivative of cubic evaluation applied to `z` is exactly
the displayed coefficientwise polynomial variation. -/
theorem fderiv_threeStepWeightPolynomial_eval_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (t : ℝ) :
    (fderiv ℝ
        (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) w) z =
      (threeStepWeightPolynomialVariation lam w z).eval t := by
  let line : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) w := by
    simpa only [threeStepWeightPolynomial_eval] using
      (contDiffAt_threeStepWeightEval lam hdet t).differentiableAt (by simp)
  have hactual : HasDerivAt
      (fun s ↦ (threeStepWeightPolynomial lam (line s)).eval t)
      ((fderiv ℝ
        (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) w) z) 0 := by
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])
  have hdisplayed :=
    hasDerivAt_threeStepWeightPolynomial_eval_affineLine
      (lam := lam) (w := w) (z := z) hdet t
  exact hactual.unique (by simpa [line] using hdisplayed)

/-- The raw first squared-weight update has the displayed product-rule
derivative for every finite ambient spectrum. -/
theorem hasDerivAt_threeStepUnnormalizedNextWeight_affineLine_general
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    HasDerivAt
      (fun s ↦ threeStepUnnormalizedNextWeight lam
        (fun i ↦ w i + s * z i))
      (threeStepUnnormalizedNextWeightVariation lam w z) 0 := by
  apply hasDerivAt_pi.2
  intro i
  have hcoord : HasDerivAt (fun s : ℝ ↦ w i + s * z i) (z i) 0 := by
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  have hP := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := lam) (w := w) (z := z) hdet (lam i)
  have h := hcoord.mul (hP.pow 2)
  have heq :
      (fun s ↦ threeStepUnnormalizedNextWeight lam
        (fun j ↦ w j + s * z j) i) =
      (fun s ↦ (w i + s * z i) *
        (threeStepWeightPolynomial lam
          (fun j ↦ w j + s * z j)).eval (lam i) ^ 2) := by
    rfl
  apply (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congrFun heq s)).congr_deriv
  simp [threeStepUnnormalizedNextWeightVariation]
  ring

/-- Product-rule derivative of the unnormalised two-block returned shape. -/
theorem hasDerivAt_threeStepUnnormalizedReturnShape_affineLine
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0) :
    let P := threeStepWeightPolynomial lam w
    let p := threeStepWeightPolynomialVariation lam w z
    let raw := threeStepUnnormalizedNextWeight lam w
    let zraw := threeStepUnnormalizedNextWeightVariation lam w z
    let Q := threeStepWeightPolynomial lam raw
    let q := threeStepWeightPolynomialVariation lam raw zraw
    HasDerivAt
      (fun s ↦ threeStepUnnormalizedReturnShape lam
        (fun i ↦ w i + s * z i))
      (fun i ↦ z i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
        2 * w i * (P.eval (lam i) * Q.eval (lam i)) *
          (p.eval (lam i) * Q.eval (lam i) +
            P.eval (lam i) * q.eval (lam i))) 0 := by
  dsimp only
  let rawCurve : ℝ → ι → ℝ := fun s ↦
    threeStepUnnormalizedNextWeight lam (fun i ↦ w i + s * z i)
  let raw := threeStepUnnormalizedNextWeight lam w
  let zraw := threeStepUnnormalizedNextWeightVariation lam w z
  have hraw : HasDerivAt rawCurve zraw 0 := by
    simpa [rawCurve, zraw] using
      hasDerivAt_threeStepUnnormalizedNextWeight_affineLine_general
        (lam := lam) (w := w) (z := z) hdet
  apply hasDerivAt_pi.2
  intro i
  let P := threeStepWeightPolynomial lam w
  let p := threeStepWeightPolynomialVariation lam w z
  let Q := threeStepWeightPolynomial lam raw
  let q := threeStepWeightPolynomialVariation lam raw zraw
  have hcoord : HasDerivAt (fun s : ℝ ↦ w i + s * z i) (z i) 0 := by
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  have hP : HasDerivAt
      (fun s ↦ (threeStepWeightPolynomial lam
        (fun j ↦ w j + s * z j)).eval (lam i))
      (p.eval (lam i)) 0 := by
    simpa [p] using
      hasDerivAt_threeStepWeightPolynomial_eval_affineLine
        (lam := lam) (w := w) (z := z) hdet (lam i)
  have hQdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval (lam i)) raw := by
    simpa only [threeStepWeightPolynomial_eval] using
      (contDiffAt_threeStepWeightEval lam hdetRaw (lam i)).differentiableAt
        (by simp)
  have hqApply :
      (fderiv ℝ
        (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval (lam i))
          raw) zraw = q.eval (lam i) := by
    simpa [q] using fderiv_threeStepWeightPolynomial_eval_apply
      (lam := lam) (w := raw) (z := zraw) hdetRaw (lam i)
  have hQ : HasDerivAt
      (fun s ↦ (threeStepWeightPolynomial lam (rawCurve s)).eval (lam i))
      (q.eval (lam i)) 0 := by
    have hc := hQdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hraw (by
      simp [rawCurve, raw])
    rw [hqApply] at hc
    exact hc
  have hPQ := hP.mul hQ
  have hshape := hcoord.mul (hPQ.pow 2)
  have heq :
      (fun s ↦ threeStepUnnormalizedReturnShape lam
        (fun j ↦ w j + s * z j) i) =
      (fun s ↦ (w i + s * z i) *
        ((threeStepWeightPolynomial lam
            (fun j ↦ w j + s * z j)).eval (lam i) *
          (threeStepWeightPolynomial lam (rawCurve s)).eval (lam i)) ^ 2) := by
    rfl
  apply (hshape.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congrFun heq s)).congr_deriv
  simp [rawCurve, raw, zraw, P, p, Q, q]
  ring

/-! ## The one-coordinate returned chart -/

/-- Divide the unnormalised returned core by the fixed-sheet scalar `H^2`.
At zero external mass this chart is based exactly at `w`; its first
derivative is the checked returned Uvarov direction minus the radial
probability-normalisation direction. -/
theorem hasDerivAt_sixNode_oneExternalReturnedCoreChart
    {lam w : Fin 6 → ℝ} (h : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    HasDerivAt
      (fun s i ↦
        threeStepUnnormalizedReturnShape lam₇
            (fun x ↦ w₇ x + s * insertion₇ x) (some i) / H ^ 2)
      (fun i ↦ zCore i - w i) 0 := by
  dsimp only
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  let zOut₇ := threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H
  let zCore := sixNodeOneExternalCoreRestriction zOut₇
  let P₇ := threeStepWeightPolynomial lam₇ w₇
  let raw₇ := threeStepUnnormalizedNextWeight lam₇ w₇
  let zraw₇ := threeStepUnnormalizedNextWeightVariation lam₇ w₇ insertion₇
  let Q₇ := threeStepWeightPolynomial lam₇ raw₇
  let p₇ := threeStepWeightPolynomialVariation lam₇ w₇ insertion₇
  let q₇ := threeStepWeightPolynomialVariation lam₇ raw₇ zraw₇
  let d₇ : Option (Fin 6) → ℝ := fun x ↦
    insertion₇ x * (P₇.eval (lam₇ x) * Q₇.eval (lam₇ x)) ^ 2 +
      2 * w₇ x * (P₇.eval (lam₇ x) * Q₇.eval (lam₇ x)) *
        (p₇.eval (lam₇ x) * Q₇.eval (lam₇ x) +
          P₇.eval (lam₇ x) * q₇.eval (lam₇ x))
  have hH : 0 < H := by
    simpa [H] using sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hrawPos : ∀ i, 0 < threeStepUnnormalizedNextWeight lam w i := by
    intro i
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa [threeStepWeightPolynomial_eval] using heval i))
  have hdetCore := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdetRawCore :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hrawPos
  have hdet₇ : (finiteMomentGram 3 lam₇ w₇).det ≠ 0 := by
    simpa [lam₇, w₇, finiteMomentGram_sixNodeOneExternalZeroExtension]
      using hdetCore
  have hdetRaw₇ : (finiteMomentGram 3 lam₇ raw₇).det ≠ 0 := by
    have hrawExt : raw₇ = sixNodeOneExternalZeroExtension
        (threeStepUnnormalizedNextWeight lam w) := by
      simpa [lam₇, w₇, raw₇] using
        threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension
          lam w h
    rw [hrawExt]
    simpa [lam₇, finiteMomentGram_sixNodeOneExternalZeroExtension]
      using hdetRawCore
  have hshape :=
    hasDerivAt_threeStepUnnormalizedReturnShape_affineLine
      (lam := lam₇) (w := w₇) (z := insertion₇) hdet₇ hdetRaw₇
  have hshape' : HasDerivAt
      (fun s ↦ threeStepUnnormalizedReturnShape lam₇
        (fun x ↦ w₇ x + s * insertion₇ x)) d₇ 0 := by
    simpa [d₇, P₇, Q₇, p₇, q₇, raw₇, zraw₇] using hshape
  have hP₇ : P₇ = sixNodeCanonicalCubic lam w := by
    simpa [P₇, lam₇, w₇,
      threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] using
      threeStepWeightPolynomial_sixNodeOneExternalZeroExtension lam w h
  have hQ₇ : Q₇ =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) := by
    have hrawExt : raw₇ = sixNodeOneExternalZeroExtension
        (threeStepUnnormalizedNextWeight lam w) := by
      simpa [lam₇, w₇, raw₇] using
        threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension
          lam w h
    change threeStepWeightPolynomial lam₇ raw₇ =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
    calc
      threeStepWeightPolynomial lam₇ raw₇ = threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) := by
        rw [hrawExt]
        simpa [lam₇] using
          threeStepWeightPolynomial_sixNodeOneExternalZeroExtension
            lam (threeStepUnnormalizedNextWeight lam w) h
      _ = sixNodeCanonicalCubic lam (threeStepWeightMap lam w) :=
        threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_positive_regular
          hlam hw heval
  have hprod (i : Fin 6) : P₇.eval (lam i) * Q₇.eval (lam i) = H := by
    rw [hP₇, hQ₇]
    simpa [H] using sixNode_product_at_nodes_of_fixedSheet hfixed i
  apply hasDerivAt_pi.2
  intro i
  have hi := hasFDerivAt_pi'.1 hshape'.hasFDerivAt (some i)
  have hiDeriv : HasDerivAt
      (fun s ↦ threeStepUnnormalizedReturnShape lam₇
        (fun x ↦ w₇ x + s * insertion₇ x) (some i))
      (d₇ (some i)) 0 := by
    simpa using hi.hasDerivAt
  have hi' := hiDeriv.div_const (H ^ 2)
  apply hi'.congr_deriv
  symm
  change zCore i - w i = d₇ (some i) / H ^ 2
  ·
    dsimp only [d₇, sixNodeOneExternalSpectrum_some,
      sixNodeOneExternalZeroExtension_some]
    simp only [lam₇, w₇, sixNodeOneExternalSpectrum_some,
      sixNodeOneExternalZeroExtension_some]
    have hzOut : zCore i = 2 / H * w i *
        (p₇.eval (lam i) * Q₇.eval (lam i) +
          P₇.eval (lam i) * q₇.eval (lam i)) := by
      rfl
    rw [hprod, hzOut]
    simp [insertion₇, w₇, threeStepExternalInsertionDirection]
    field_simp [hH.ne']
    ring

/-- A differentiable scalar map which is locally constant on the radial
line through its base point has zero radial derivative. -/
theorem fderiv_apply_self_eq_zero_of_eventually_radial_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E}
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun s : ℝ ↦ F ((1 + s) • x)) =ᶠ[nhds 0]
      (fun _ ↦ F x)) :
    (fderiv ℝ F x) x = 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (1 + s) • x) x 0 := by
    simpa using (((hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).add
      (hasDerivAt_id' (0 : ℝ))).smul_const x)
  have hcomp : HasDerivAt (fun s : ℝ ↦ F ((1 + s) • x))
      ((fderiv ℝ F x) x) 0 := by
    exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)
  have hconst : HasDerivAt (fun _ : ℝ ↦ F x) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) _
  exact (hcomp.congr_of_eventuallyEq heq.symm).unique hconst

/-- Each affine-normal coefficient has zero derivative in the common radial
direction.  This is the scalar infinitesimal form of exact scale
invariance. -/
theorem fderiv_sixNodeExplicitFactorNormal_coeff_radial_eq_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (j : Fin 2) :
    (fderiv ℝ (fun v ↦
      (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) w = 0 := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hH := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hdiff : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
      hlam hw heval j).differentiableAt (by simp)
  have hcpos : ∀ᶠ s in nhds (0 : ℝ), 0 < 1 + s := by
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    linarith
  have heq :
      (fun s : ℝ ↦ (sixNodeExplicitFactorNormal lam
        ((1 + s) • w)).coeff (j : ℕ)) =ᶠ[nhds (0 : ℝ)]
      (fun _ : ℝ ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) := by
    filter_upwards [hcpos] with s hs
    have hscaledPos : ∀ i, 0 < (1 + s) * w i := fun i ↦
      mul_pos hs (hw i)
    change (sixNodeExplicitFactorNormal lam
      (fun i ↦ (1 + s) * w i)).coeff (j : ℕ) = _
    exact congrArg (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ))
      (sixNodeExplicitFactorNormal_const_mul hlam hs.ne' hdet
        (sixNode_finiteMomentGram_three_det_ne_zero hlam hscaledPos) hH.ne')
  exact fderiv_apply_self_eq_zero_of_eventually_radial_const hdiff heq

/-- The common radial direction has zero affine-normal first variation. -/
theorem sixNodeExplicitFactorNormal_radialVariation_eq_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w w = 0 := by
  apply sixNodeAffinePolynomialDirectionalVariation_eq_zero
  exact fderiv_sixNodeExplicitFactorNormal_coeff_radial_eq_zero
    hlam hw heval

/-- Removing the radial term from a returned-core chart does not change the
actual affine-normal first variation. -/
theorem sixNodeExplicitFactorNormal_variation_sub_radial
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w (fun i ↦ z i - w i) =
      sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w z := by
  have hzero (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) w = 0 :=
    fderiv_sixNodeExplicitFactorNormal_coeff_radial_eq_zero hlam hw heval j
  have hzero1 :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff 1) w) w = 0 := by
    simpa using hzero (1 : Fin 2)
  have hzero0 :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff 0) w) w = 0 := by
    simpa using hzero (0 : Fin 2)
  unfold sixNodeAffinePolynomialDirectionalVariation
  have hzsub : (fun i ↦ z i - w i) = z - w := rfl
  rw [hzsub]
  simp only [map_sub]
  rw [hzero1, hzero0]
  simp

/-- Evaluation of a locally affine polynomial family along an arbitrary
differentiable weight curve.  This local version avoids imposing that the
curve itself be an affine line. -/
theorem hasDerivAt_affinePolynomialFamily_eval_comp_returnedCurve
    {F : (Fin 6 → ℝ) → Polynomial ℝ}
    {W : ℝ → Fin 6 → ℝ} {w z : Fin 6 → ℝ}
    (hW : HasDerivAt W z 0) (hWzero : W 0 = w)
    (haffine : ∀ᶠ s in nhds (0 : ℝ), (F (W s)).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (F (W s)).eval t)
      ((sixNodeAffinePolynomialDirectionalVariation F w z).eval t) 0 := by
  have hc (j : Fin 2) : HasDerivAt
      (fun s ↦ (F (W s)).coeff (j : ℕ))
      ((fderiv ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) z) 0 := by
    exact (hdiff j).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hW hWzero.symm
  have hexplicit : HasDerivAt
      (fun s ↦ (F (W s)).coeff 1 * t + (F (W s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * t +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 :=
    ((hc (1 : Fin 2)).mul_const t).add (hc (0 : Fin 2))
  have heq : (fun s ↦ (F (W s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ (F (W s)).coeff 1 * t + (F (W s)).coeff 0) := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs t
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeAffinePolynomialDirectionalVariation]

/-- The normalized one-coordinate returned core chart used to identify the
zero-external-mass derivative. -/
def sixNodeOneExternalReturnedCoreChart
    (lam w : Fin 6 → ℝ) (h s : ℝ) : Fin 6 → ℝ :=
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  fun i ↦ threeStepUnnormalizedReturnShape lam₇
    (fun x ↦ w₇ x + s * insertion₇ x) (some i) / H ^ 2

theorem hasDerivAt_sixNodeOneExternalReturnedCoreChart
    {lam w : Fin 6 → ℝ} (h : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    HasDerivAt (sixNodeOneExternalReturnedCoreChart lam w h)
      (fun i ↦ zCore i - w i) 0 := by
  dsimp only
  change HasDerivAt
    (fun s i ↦
      threeStepUnnormalizedReturnShape
          (sixNodeOneExternalSpectrum lam h)
          (fun x ↦ sixNodeOneExternalZeroExtension w x + s *
            threeStepExternalInsertionDirection
              (sixNodeOneExternalZeroExtension w) none x) (some i) /
        threeStepWeightEnergy lam w ^ 2)
    (fun i ↦ sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection
        (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension w)
        (threeStepExternalInsertionDirection
          (sixNodeOneExternalZeroExtension w) none)
        (threeStepWeightEnergy lam w)) i - w i) 0
  exact hasDerivAt_sixNode_oneExternalReturnedCoreChart h hlam hw hfixed

@[simp] theorem sixNodeOneExternalReturnedCoreChart_zero
    {lam w : Fin 6 → ℝ} (h : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeOneExternalReturnedCoreChart lam w h 0 = w := by
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let raw₇ := threeStepUnnormalizedNextWeight lam₇ w₇
  let P₇ := threeStepWeightPolynomial lam₇ w₇
  let Q₇ := threeStepWeightPolynomial lam₇ raw₇
  have hH : 0 < H := by
    simpa [H] using sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hP₇ : P₇ = sixNodeCanonicalCubic lam w := by
    simpa [P₇, lam₇, w₇,
      threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] using
      threeStepWeightPolynomial_sixNodeOneExternalZeroExtension lam w h
  have hQ₇ : Q₇ =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) := by
    have hrawExt : raw₇ = sixNodeOneExternalZeroExtension
        (threeStepUnnormalizedNextWeight lam w) := by
      simpa [lam₇, w₇, raw₇] using
        threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension
          lam w h
    change threeStepWeightPolynomial lam₇ raw₇ =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
    calc
      threeStepWeightPolynomial lam₇ raw₇ = threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) := by
        rw [hrawExt]
        simpa [lam₇] using
          threeStepWeightPolynomial_sixNodeOneExternalZeroExtension
            lam (threeStepUnnormalizedNextWeight lam w) h
      _ = sixNodeCanonicalCubic lam (threeStepWeightMap lam w) :=
        threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_positive_regular
          hlam hw heval
  unfold sixNodeOneExternalReturnedCoreChart
  dsimp only
  funext i
  simp only [zero_mul, add_zero]
  change w i * (P₇.eval (lam i) * Q₇.eval (lam i)) ^ 2 / H ^ 2 = w i
  have hprod : P₇.eval (lam i) * Q₇.eval (lam i) = H := by
    rw [hP₇, hQ₇]
    simpa [H] using sixNode_product_at_nodes_of_fixedSheet hfixed i
  rw [hprod]
  field_simp [hH.ne']

/-- The first derivative of the returned affine completion normal along one
external mass coordinate is the Uvarov returned direction.
The probability-normalisation term has disappeared by radial invariance. -/
theorem hasDerivAt_sixNodeOneExternalReturnedNormalChartEval
    {lam w : Fin 6 → ℝ} (h t : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    HasDerivAt
      (fun s ↦ (sixNodeExplicitFactorNormal lam
        (sixNodeOneExternalReturnedCoreChart lam w h s)).eval t)
      ((sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w zCore).eval t) 0 := by
  dsimp only
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  let zCore := sixNodeOneExternalCoreRestriction
    (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
  let W := sixNodeOneExternalReturnedCoreChart lam w h
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hW : HasDerivAt W (fun i ↦ zCore i - w i) 0 := by
    simpa [W, H, lam₇, w₇, insertion₇, zCore] using
      hasDerivAt_sixNodeOneExternalReturnedCoreChart h hlam hw hfixed
  have hWzero : W 0 = w := by
    simpa [W] using
      sixNodeOneExternalReturnedCoreChart_zero h hlam hw hfixed
  have hWtendsto : Tendsto W (nhds (0 : ℝ)) (nhds w) := by
    simpa [hWzero] using hW.continuousAt.tendsto
  have hpos : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < W s i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ W s i) (nhds (0 : ℝ)) (nhds (w i)) := by
      simpa only [Function.comp_def] using
        (continuousAt_apply i w).tendsto.comp hWtendsto
    exact hi.eventually (eventually_gt_nhds (hw i))
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hregular : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      threeStepWeightEval lam (W s) (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto
        (fun s ↦ threeStepWeightEval lam (W s) (lam i))
        (nhds (0 : ℝ)) (nhds (threeStepWeightEval lam w (lam i))) := by
      simpa only [Function.comp_def] using
        (contDiffAt_threeStepWeightEval lam hdet (lam i)).continuousAt.tendsto.comp
          hWtendsto
    exact hi.eventually (eventually_ne_nhds (heval i))
  have haffine : ∀ᶠ s in nhds (0 : ℝ),
      (sixNodeExplicitFactorNormal lam (W s)).natDegree ≤ 1 := by
    filter_upwards [hpos, hregular] with s hs hr
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hs hr
  have hdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
      hlam hw heval j).differentiableAt (by simp)
  have hresult := hasDerivAt_affinePolynomialFamily_eval_comp_returnedCurve
    (F := sixNodeExplicitFactorNormal lam) hW hWzero haffine hdiff t
  rw [sixNodeExplicitFactorNormal_variation_sub_radial hlam hw heval] at hresult
  simpa [W, zCore] using hresult

/-- Endpoint-safe normal derivative for the actual returned normal curve. The
derivatives here are derivatives of the finite-mass return itself, rather
than merely formal directional variations. -/
theorem sixNodeOneExternalReturnedNormalChart_deriv_endpoint_signs_of_jacobiChart
    {lam w : Fin 6 → ℝ} {h rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma)
    (hPchart : sixNodeCanonicalCubic lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hRchart : twoStepWeightPolynomial lam w =
      sixNodeAffinePrecedingQuadratic rho sigma a b c)
    (hHPchart : twoStepWeightPolynomialEnergy lam w =
      sixNodeAffinePrecedingNorm rho sigma b c)
    (hRQchart : twoStepWeightPolynomial lam (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingQuadratic rho sigma A B f)
    (hHQchart : twoStepWeightPolynomialEnergy lam
        (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingNorm rho sigma B f)
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval h *
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)).eval h =
          -threeStepWeightEnergy lam w)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hhrho : h ≠ rho) (hhsigma : h ≠ sigma) :
    let returnedNormalAt (t s : ℝ) :=
      (sixNodeExplicitFactorNormal lam
        (sixNodeOneExternalReturnedCoreChart lam w h s)).eval t
    let g (t : ℝ) := deriv (returnedNormalAt t) 0
    (((rho < h → 0 < g rho) ∧
        (h < rho → g rho < 0)) ∧
      ((h < sigma → 0 < g sigma) ∧
        (sigma < h → g sigma < 0))) := by
  dsimp only
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  let zCore := sixNodeOneExternalCoreRestriction
    (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
  let deltaU := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) w zCore
  have hsigns :=
    sixNode_oneExternalReturned_actualNormalVariation_endpoint_signs_of_jacobiChart
      hlam hw hfixed hKchart hPchart hQchart hRchart hHPchart
        hRQchart hHQchart hneutral hrhosigma hb hc hc1 hB hf hf1
        hhrho hhsigma
  have hderiv (t : ℝ) : deriv
      (fun s ↦ (sixNodeExplicitFactorNormal lam
        (sixNodeOneExternalReturnedCoreChart lam w h s)).eval t) 0 =
      deltaU.eval t := by
    have ht := hasDerivAt_sixNodeOneExternalReturnedNormalChartEval
      h t hlam hw hfixed
    simpa [H, lam₇, w₇, insertion₇, zCore, deltaU] using ht.deriv
  rw [hderiv rho, hderiv sigma]
  simpa [H, lam₇, w₇, insertion₇, zCore, deltaU] using hsigns

end

end ProofProject
