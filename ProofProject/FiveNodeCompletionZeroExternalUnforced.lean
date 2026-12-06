module

public import ProofProject.FiveNodeCompletionCollisionCurvatureResponse
public import ProofProject.FiveNodeCompletionCanonicalCancellationRaw
public import ProofProject.FiveNodeCurrentNormalSubmersion
public import ProofProject.FiveNodeNeutralNonSelfDual
public import ProofProject.SubmersionSquareDivision
public import ProofProject.SmoothFirstOrderRegularDivision
public import ProofProject.SmoothLocalSquareCancellation

@[expose] public section


/-!
# Collision-safe zero-external five-node decrement

This file contains the remaining intrinsic part of the square division.
The large completion/finite-barrier module is left frozen; the
lemmas below use its ordinary-power five-node factor identity and direct
five-node cubic-return jet.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-! ## The collision-safe zero first jet -/

/-- At any positive regular five-node fixed pair, the first derivative of
the continued missing-root normal is unchanged by the two-block
return. There is no hypothesis that the missing root is distinct from the
five retained nodes and no coprimality hypothesis on the two cubics.

This is the ordinary-power first-jet cancellation needed before the
collision-safe square division in the square division. -/
theorem
    fiveNodeContinuedFactorNormalAtMissingRoot_returnIncrement_fderiv_apply_eq_zero
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          C (threeStepWeightEnergy mu w)) :
    (fderiv ℝ (fun x ↦
      fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
          (threeStepWeightReturn mu x) -
        fiveNodeContinuedFactorNormalAtMissingRoot mu alpha x) w) z = 0 := by
  let T : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightMap mu
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let P : (Fin 5 → ℝ) → ℝ[X] := threeStepWeightPolynomial mu
  let S : (Fin 5 → ℝ) → ℝ[X] := fun x ↦ P x * P (T x)
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let v := T w
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, T, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hTv : T v = w := by
    simpa [R, T, v, threeStepWeightReturn] using hreturn
  have hsumv : ∑ i : Fin 5, v i = 1 := by
    simpa [v, T] using threeStepWeightMap_sum hH.ne'
  have henergyv : threeStepWeightEnergy mu v =
      threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_map_eq_of_regular_fixedSheet
      hH.ne' hsum hfixed
  have hfixedv :
      threeStepWeightPolynomial mu v *
          threeStepWeightPolynomial mu (T v) =
        D + C (threeStepWeightEnergy mu v) := by
    rw [hTv, henergyv]
    simpa [D, v, T, mul_comm] using hfixed
  have hTdiff : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap mu hdet hH.ne').differentiableAt
      (by simp [T])
  have hTdiffv : DifferentiableAt ℝ T v :=
    (contDiffAt_threeStepWeightMap mu hdetv hJ.ne').differentiableAt
      (by simp [T, v])
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne')
      |>.differentiableAt (by simp [R])
  let z₁ := (fderiv ℝ T w) z
  let z₂ := (fderiv ℝ R w) z
  let z₃ := (fderiv ℝ T w) z₂
  have hz₂ : z₂ = (fderiv ℝ T v) z₁ := by
    have hchain := congrArg (fun L ↦ L z)
      (fderiv_comp w hTdiffv hTdiff)
    change (fderiv ℝ (T ∘ T) w) z =
      (fderiv ℝ T v) z₁ at hchain
    change (fderiv ℝ (T ∘ T) w) z =
      (fderiv ℝ T v) ((fderiv ℝ T w) z)
    exact hchain
  have hRdiffv : DifferentiableAt ℝ R v := by
    have hdetNext : (finiteMomentGram 3 mu (T v)).det ≠ 0 := by
      rw [hTv]
      exact hdet
    have henergyNext : threeStepWeightEnergy mu (T v) ≠ 0 := by
      rw [hTv]
      exact hH.ne'
    exact (contDiffAt_threeStepWeightReturn mu hdetv hJ.ne'
      hdetNext henergyNext).differentiableAt (by simp [R, T, v])
  have hz₃ : z₃ = (fderiv ℝ R v) z₁ := by
    have hTdiffNext : DifferentiableAt ℝ T (T v) := by
      rw [hTv]
      exact hTdiff
    have hchain := congrArg (fun L ↦ L z₁)
      (fderiv_comp v hTdiffNext hTdiffv)
    change (fderiv ℝ (T ∘ T) v) z₁ =
      (fderiv ℝ T (T v)) ((fderiv ℝ T v) z₁) at hchain
    rw [hTv, ← hz₂] at hchain
    change (fderiv ℝ T w) z₂ = (fderiv ℝ (T ∘ T) v) z₁
    exact hchain.symm
  have hpReturn :
      threeStepWeightPolynomialVariation mu w z₂ =
        threeStepWeightPolynomialVariation mu w z := by
    simpa [z₂, R] using
      fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
        (mu := mu) (w := w) (z := z) (alpha := alpha)
        hdet hH.ne' hdetv hJ.ne' hsum hfixed
  have hqReturn :
      threeStepWeightPolynomialVariation mu v z₃ =
        threeStepWeightPolynomialVariation mu v z₁ := by
    rw [hz₃]
    have hdetNext : (finiteMomentGram 3 mu (T v)).det ≠ 0 := by
      rw [hTv]
      exact hdet
    have henergyNext : threeStepWeightEnergy mu (T v) ≠ 0 := by
      rw [hTv]
      exact hH.ne'
    simpa [R] using
      fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
        (mu := mu) (w := v) (z := z₁) (alpha := alpha)
        hdetv hJ.ne' hdetNext henergyNext hsumv hfixedv
  have hline (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ fun i ↦ w i + s * d i) d 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hi := (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (d i))
    convert hi using 1
    simp
  have hline0 (d : Fin 5 → ℝ) :
      (fun i ↦ w i + (0 : ℝ) * d i) = w := by
    funext i
    simp
  have hmapLine (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ T (fun i ↦ w i + s * d i))
      ((fderiv ℝ T w) d) 0 := by
    exact hTdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hline d) (hline0 d).symm
  have hS5 (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ (S (fun i ↦ w i + s * d i)).coeff 5)
      ((threeStepWeightPolynomialVariation mu w d).coeff 2 +
        (threeStepWeightPolynomialVariation mu v
          ((fderiv ℝ T w) d)).coeff 2) 0 := by
    have hp := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := w) (z := d) (W := fun s : ℝ ↦
        fun i ↦ w i + s * d i) (hline d) (hline0 d) hdet (2 : Fin 3)
    have hq := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := v) (z := (fderiv ℝ T w) d)
      (W := fun s : ℝ ↦ T (fun i ↦ w i + s * d i))
      (hmapLine d) (by simp [T, v]) hdetv (2 : Fin 3)
    apply (hp.add hq).congr_of_eventuallyEq
    filter_upwards [] with s
    dsimp only [S, P]
    rw [fiveNode_monicCubic_mul_monicCubic_coeff_five
      (threeStepWeightPolynomial_isMonicOfDegree mu _)
      (threeStepWeightPolynomial_isMonicOfDegree mu _)]
    rfl
  have hS4 (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ (S (fun i ↦ w i + s * d i)).coeff 4)
      ((threeStepWeightPolynomialVariation mu w d).coeff 1 +
        ((threeStepWeightPolynomialVariation mu w d).coeff 2 *
            (P v).coeff 2 +
          (P w).coeff 2 *
            (threeStepWeightPolynomialVariation mu v
              ((fderiv ℝ T w) d)).coeff 2) +
        (threeStepWeightPolynomialVariation mu v
          ((fderiv ℝ T w) d)).coeff 1) 0 := by
    have hp1 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := w) (z := d) (W := fun s : ℝ ↦
        fun i ↦ w i + s * d i) (hline d) (hline0 d) hdet (1 : Fin 3)
    have hp2 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := w) (z := d) (W := fun s : ℝ ↦
        fun i ↦ w i + s * d i) (hline d) (hline0 d) hdet (2 : Fin 3)
    have hq1 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := v) (z := (fderiv ℝ T w) d)
      (W := fun s : ℝ ↦ T (fun i ↦ w i + s * d i))
      (hmapLine d) (by simp [T, v]) hdetv (1 : Fin 3)
    have hq2 := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := v) (z := (fderiv ℝ T w) d)
      (W := fun s : ℝ ↦ T (fun i ↦ w i + s * d i))
      (hmapLine d) (by simp [T, v]) hdetv (2 : Fin 3)
    have hraw := (hp1.add (hp2.mul hq2)).add hq1
    have hrewritten : HasDerivAt
        (fun s : ℝ ↦ (S (fun i ↦ w i + s * d i)).coeff 4)
        ((threeStepWeightPolynomialVariation mu w d).coeff 1 +
          ((threeStepWeightPolynomialVariation mu w d).coeff 2 *
              (threeStepWeightPolynomial mu
                (T (fun i ↦ w i + (0 : ℝ) * d i))).coeff 2 +
            (threeStepWeightPolynomial mu
                (fun i ↦ w i + (0 : ℝ) * d i)).coeff 2 *
              (threeStepWeightPolynomialVariation mu v
                ((fderiv ℝ T w) d)).coeff 2) +
          (threeStepWeightPolynomialVariation mu v
            ((fderiv ℝ T w) d)).coeff 1) 0 := by
      apply hraw.congr_of_eventuallyEq
      filter_upwards [] with s
      dsimp only [S, P]
      rw [monicCubic_mul_monicCubic_coeff_four
        (threeStepWeightPolynomial_isMonicOfDegree mu _)
        (threeStepWeightPolynomial_isMonicOfDegree mu _)]
      rfl
    simpa [hline0 d, v] using hrewritten
  have hSbase : S w - D = C (threeStepWeightEnergy mu w) := by
    dsimp only [S, P, T, D]
    apply sub_eq_iff_eq_add.mpr
    simpa [add_comm] using hfixed
  have hUline (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ fiveNodeContinuedFactorNormalAtMissingRoot
        mu alpha (fun i ↦ w i + s * d i))
      (((threeStepWeightPolynomialVariation mu w d).coeff 1 +
          ((threeStepWeightPolynomialVariation mu w d).coeff 2 *
              (P v).coeff 2 +
            (P w).coeff 2 *
              (threeStepWeightPolynomialVariation mu v
                ((fderiv ℝ T w) d)).coeff 2) +
          (threeStepWeightPolynomialVariation mu v
            ((fderiv ℝ T w) d)).coeff 1) +
        (-fiveNodeCurrentRecoveryPivot mu w - D.coeff 5) *
          ((threeStepWeightPolynomialVariation mu w d).coeff 2 +
            (threeStepWeightPolynomialVariation mu v
              ((fderiv ℝ T w) d)).coeff 2)) 0 := by
    let defect5 : ℝ → ℝ := fun s ↦
      (S (fun i ↦ w i + s * d i) - D).coeff 5
    let defect4 : ℝ → ℝ := fun s ↦
      (S (fun i ↦ w i + s * d i) - D).coeff 4
    have hd5 := (hS5 d).sub_const (D.coeff 5)
    have hd4 := (hS4 d).sub_const (D.coeff 4)
    have hpivotDiff : DifferentiableAt ℝ
        (fiveNodeCurrentRecoveryPivot mu) w :=
      (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne')
        |>.differentiableAt (by simp)
    have hpivot : DifferentiableAt ℝ
        (fun s : ℝ ↦ -fiveNodeCurrentRecoveryPivot mu
          (fun i ↦ w i + s * d i) - D.coeff 5) 0 := by
      exact ((hpivotDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 (hline d) (hline0 d).symm).neg.sub_const _).differentiableAt
    have hprod := hpivot.hasDerivAt.mul hd5
    have hsum := hd4.add hprod
    have hd50 : defect5 0 = 0 := by
      dsimp only [defect5]
      rw [hline0 d, hSbase]
      simp
    have hsumDefect : HasDerivAt
        (fun s ↦ defect4 s +
          (-fiveNodeCurrentRecoveryPivot mu
              (fun i ↦ w i + s * d i) - D.coeff 5) * defect5 s)
        (((threeStepWeightPolynomialVariation mu w d).coeff 1 +
            ((threeStepWeightPolynomialVariation mu w d).coeff 2 *
                (P v).coeff 2 +
              (P w).coeff 2 *
                (threeStepWeightPolynomialVariation mu v
                  ((fderiv ℝ T w) d)).coeff 2) +
            (threeStepWeightPolynomialVariation mu v
              ((fderiv ℝ T w) d)).coeff 1) +
          (deriv (fun s : ℝ ↦
              -fiveNodeCurrentRecoveryPivot mu
                (fun i ↦ w i + s * d i) - D.coeff 5) 0 * defect5 0 +
            (-fiveNodeCurrentRecoveryPivot mu
                (fun i ↦ w i + (0 : ℝ) * d i) - D.coeff 5) *
              ((threeStepWeightPolynomialVariation mu w d).coeff 2 +
                (threeStepWeightPolynomialVariation mu v
                  ((fderiv ℝ T w) d)).coeff 2))) 0 := by
      simp only [defect5, Polynomial.coeff_sub]
      apply hsum.congr_of_eventuallyEq
      filter_upwards [] with s
      simp only [defect4, Polynomial.coeff_sub, Pi.add_apply, Pi.mul_apply]
    have hsum' : HasDerivAt
        (fun s ↦ defect4 s +
          (-fiveNodeCurrentRecoveryPivot mu
              (fun i ↦ w i + s * d i) - D.coeff 5) * defect5 s)
        (((threeStepWeightPolynomialVariation mu w d).coeff 1 +
            ((threeStepWeightPolynomialVariation mu w d).coeff 2 *
                (P v).coeff 2 +
              (P w).coeff 2 *
                (threeStepWeightPolynomialVariation mu v
                  ((fderiv ℝ T w) d)).coeff 2) +
            (threeStepWeightPolynomialVariation mu v
              ((fderiv ℝ T w) d)).coeff 1) +
          (-fiveNodeCurrentRecoveryPivot mu w - D.coeff 5) *
            ((threeStepWeightPolynomialVariation mu w d).coeff 2 +
              (threeStepWeightPolynomialVariation mu v
                ((fderiv ℝ T w) d)).coeff 2)) 0 := by
      convert hsumDefect using 1
      rw [hd50, mul_zero, zero_add, hline0 d]
    simpa only [fiveNodeContinuedFactorNormalAtMissingRoot,
      fiveNodeVirtualCubicProductDefect, defect4, defect5, S, P, T, D]
      using hsum'
  have hUdiff : DifferentiableAt ℝ
      (fiveNodeContinuedFactorNormalAtMissingRoot mu alpha) w :=
    (contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
      hmu alpha hdet hH.ne' hdetv).differentiableAt (by simp)
  have hUfderiv (d : Fin 5 → ℝ) :
      (fderiv ℝ (fiveNodeContinuedFactorNormalAtMissingRoot mu alpha) w) d =
        ((threeStepWeightPolynomialVariation mu w d).coeff 1 +
            ((threeStepWeightPolynomialVariation mu w d).coeff 2 *
                (P v).coeff 2 +
              (P w).coeff 2 *
                (threeStepWeightPolynomialVariation mu v
                  ((fderiv ℝ T w) d)).coeff 2) +
            (threeStepWeightPolynomialVariation mu v
              ((fderiv ℝ T w) d)).coeff 1) +
          (-fiveNodeCurrentRecoveryPivot mu w - D.coeff 5) *
            ((threeStepWeightPolynomialVariation mu w d).coeff 2 +
              (threeStepWeightPolynomialVariation mu v
                ((fderiv ℝ T w) d)).coeff 2) := by
    have hactual := hUdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hline d) (hline0 d).symm
    exact hactual.unique (hUline d)
  have hUreturn :
      (fderiv ℝ (fiveNodeContinuedFactorNormalAtMissingRoot mu alpha) w) z₂ =
        (fderiv ℝ (fiveNodeContinuedFactorNormalAtMissingRoot mu alpha) w) z := by
    rw [hUfderiv z₂, hUfderiv z]
    rw [hpReturn]
    have hz₃' : (fderiv ℝ T w) z₂ = z₃ := rfl
    rw [hz₃', hqReturn]
  let U := fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
  have hUreturnDiff : DifferentiableAt ℝ (U ∘ R) w := by
    have houter : DifferentiableAt ℝ U (R w) := by
      rw [hreturn]
      simpa [U] using hUdiff
    exact houter.comp w hRdiff
  have hcomp :
      (fderiv ℝ (U ∘ R) w) z = (fderiv ℝ U w) z₂ := by
    have hc := congrArg (fun L ↦ L z)
      (fderiv_comp w (by
        rw [hreturn]
        simpa [U] using hUdiff) hRdiff)
    rw [hreturn] at hc
    simpa [z₂] using hc
  change (fderiv ℝ (fun x ↦ (U ∘ R) x - U x) w) z = 0
  rw [fderiv_fun_sub hUreturnDiff (by simpa [U] using hUdiff),
    sub_apply, hcomp, hUreturn, sub_self]

/-! ## The adapted transverse first jet -/

/-- If two vanishing numerators have the same first derivative, dividing
them by two moving denominators with the same nonzero base value does not
change that cancellation.  This is the scalar quotient calculation needed
to pass from the continued affine normal to the actual adapted coordinate.
-/
private theorem hasDerivAt_oriented_div_sub_eq_zero
    {u₀ u₂ g₀ g₂ : ℝ → ℝ} {g c : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ 0)
    (hu₂ : DifferentiableAt ℝ u₂ 0)
    (hg₀ : DifferentiableAt ℝ g₀ 0)
    (hg₂ : DifferentiableAt ℝ g₂ 0)
    (hu₀zero : u₀ 0 = 0) (hu₂zero : u₂ 0 = 0)
    (hg₀base : g₀ 0 = g) (hg₂base : g₂ 0 = g) (hgne : g ≠ 0)
    (hincrement : HasDerivAt (fun s ↦ u₂ s - u₀ s) 0 0) :
    HasDerivAt
      (fun s ↦ c * (-u₂ s / g₂ s) - c * (-u₀ s / g₀ s)) 0 0 := by
  have hg₀ne : g₀ 0 ≠ 0 := by simpa [hg₀base] using hgne
  have hg₂ne : g₂ 0 ≠ 0 := by simpa [hg₂base] using hgne
  have hderiv : deriv u₂ 0 = deriv u₀ 0 := by
    have hsame := (hu₂.hasDerivAt.sub hu₀.hasDerivAt).unique hincrement
    linarith
  have hq₀ := (hu₀.hasDerivAt.neg.div hg₀.hasDerivAt hg₀ne).const_mul c
  have hq₂ := (hu₂.hasDerivAt.neg.div hg₂.hasDerivAt hg₂ne).const_mul c
  change HasDerivAt (fun s ↦ c * (-u₀ s / g₀ s)) _ 0 at hq₀
  change HasDerivAt (fun s ↦ c * (-u₂ s / g₂ s)) _ 0 at hq₂
  have hsub := hq₂.sub hq₀
  have hcoeff :
      c * ((-deriv u₂ 0 * g₂ 0 - (-u₂) 0 * deriv g₂ 0) /
            g₂ 0 ^ 2) -
          c * ((-deriv u₀ 0 * g₀ 0 - (-u₀) 0 * deriv g₀ 0) /
            g₀ 0 ^ 2) = 0 := by
    simp only [Pi.neg_apply, hu₀zero, hu₂zero, neg_zero, zero_mul,
      sub_zero, hg₀base, hg₂base, hderiv]
    ring
  rw [hcoeff] at hsub
  change HasDerivAt
    (fun s ↦ c * (-u₂ s / g₂ s) - c * (-u₀ s / g₀ s)) 0 0 at hsub
  exact hsub

/-- At every positive regular five-node fixed pair, the first derivative of
the *adapted continued transverse coordinate* is unchanged by the two-block return. The result is collision-safe: neither the missing root
nor the two canonical cubics are required to be separated. The only gap
hypothesis is the coordinate requirement that the missing root not
equal the current recovery pivot.

This is the exact first-jet part of square division in the coordinate consumed by
the finite barrier. -/
theorem fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    (fderiv ℝ (fun x ↦
      fiveNodeContinuedTransverseQ mu alpha (threeStepWeightReturn mu x) -
        fiveNodeContinuedTransverseQ mu alpha x) w) z = 0 := by
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let U : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let gap : (Fin 5 → ℝ) → ℝ := fun x ↦
    alpha - fiveNodeCurrentRecoveryPivot mu x
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  let v := threeStepWeightMap mu w
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne')
      |>.differentiableAt (by simp [R])
  have hUdiff : DifferentiableAt ℝ U w :=
    (contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
      hmu alpha hdet hH.ne' hdetv).differentiableAt (by simp [U])
  have hqdiff : DifferentiableAt ℝ q w :=
    (contDiffAt_fiveNodeContinuedTransverseQ
      hmu hdet hH.ne' hdetv hgap).differentiableAt (by simp [q])
  have hqRdiff : DifferentiableAt ℝ (q ∘ R) w := by
    have hout : DifferentiableAt ℝ q (R w) := by
      rw [hreturn]
      exact hqdiff
    exact hout.comp w hRdiff
  have hFdiff : DifferentiableAt ℝ (fun x ↦ (q ∘ R) x - q x) w :=
    hqRdiff.sub hqdiff
  have hUw : U w = 0 := by
    dsimp only [U, fiveNodeContinuedFactorNormalAtMissingRoot,
      fiveNodeVirtualCubicProductDefect]
    rw [hfixed]
    simp
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hline0 : line 0 = w := by
    funext i
    simp [line]
  let u₀ : ℝ → ℝ := fun s ↦ U (line s)
  let u₂ : ℝ → ℝ := fun s ↦ U (R (line s))
  let g₀ : ℝ → ℝ := fun s ↦ gap (line s)
  let g₂ : ℝ → ℝ := fun s ↦ gap (R (line s))
  have hRline : HasDerivAt (fun s ↦ R (line s))
      ((fderiv ℝ R w) z) 0 :=
    hRdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm
  have hu₀diff : DifferentiableAt ℝ u₀ 0 := by
    exact (hUdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm).differentiableAt
  have hu₂diff : DifferentiableAt ℝ u₂ 0 := by
    have hout : DifferentiableAt ℝ U (R w) := by
      rw [hreturn]
      exact hUdiff
    exact (hout.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hRline (by simp [line, hreturn])).differentiableAt
  have hpivotDiff : DifferentiableAt ℝ
      (fiveNodeCurrentRecoveryPivot mu) w :=
    (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne')
      |>.differentiableAt (by simp)
  have hgapDiff : DifferentiableAt ℝ gap w := by
    exact (differentiableAt_const (c := alpha)).sub hpivotDiff
  have hg₀diff : DifferentiableAt ℝ g₀ 0 := by
    exact (hgapDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm).differentiableAt
  have hg₂diff : DifferentiableAt ℝ g₂ 0 := by
    have hout : DifferentiableAt ℝ gap (R w) := by
      rw [hreturn]
      exact hgapDiff
    exact (hout.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hRline (by simp [line, hreturn])).differentiableAt
  have hu₀zero : u₀ 0 = 0 := by simp [u₀, hline0, hUw]
  have hu₂zero : u₂ 0 = 0 := by
    simp [u₂, line, hreturn, hUw]
  have hg₀base : g₀ 0 = gap w := by simp [g₀, hline0]
  have hg₂base : g₂ 0 = gap w := by
    simp [g₂, line, hreturn]
  have hgapne : gap w ≠ 0 := sub_ne_zero.mpr hgap
  let F : (Fin 5 → ℝ) → ℝ := fun x ↦ U (R x) - U x
  have hFnormalDiff : DifferentiableAt ℝ F w := by
    have hUR : DifferentiableAt ℝ (U ∘ R) w := by
      have hout : DifferentiableAt ℝ U (R w) := by
        rw [hreturn]
        exact hUdiff
      exact hout.comp w hRdiff
    exact hUR.sub hUdiff
  have hnormalJet : (fderiv ℝ F w) z = 0 := by
    simpa only [F, U, R] using
      fiveNodeContinuedFactorNormalAtMissingRoot_returnIncrement_fderiv_apply_eq_zero
        hmu alpha hw hsum heval hfixed
  have hincrement : HasDerivAt (fun s ↦ u₂ s - u₀ s) 0 0 := by
    have hactual := hFnormalDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
    rw [hnormalJet] at hactual
    change HasDerivAt (fun s ↦ u₂ s - u₀ s) 0 0 at hactual
    exact hactual
  have hquotient := hasDerivAt_oriented_div_sub_eq_zero
    hu₀diff hu₂diff hg₀diff hg₂diff
    hu₀zero hu₂zero hg₀base hg₂base hgapne hincrement
    (c := Real.sign (gap w))
  have hsign₀ : ∀ᶠ s in nhds (0 : ℝ),
      Real.sign (g₀ s) = Real.sign (gap w) := by
    rcases lt_or_gt_of_ne hgapne with hneg | hpos
    · filter_upwards
        [hg₀diff.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₀base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₀diff.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₀base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hsign₂ : ∀ᶠ s in nhds (0 : ℝ),
      Real.sign (g₂ s) = Real.sign (gap w) := by
    rcases lt_or_gt_of_ne hgapne with hneg | hpos
    · filter_upwards
        [hg₂diff.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₂base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₂diff.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₂base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have heq :
      (fun s ↦ q (R (line s)) - q (line s)) =ᶠ[nhds 0]
        (fun s ↦ Real.sign (gap w) * (-u₂ s / g₂ s) -
          Real.sign (gap w) * (-u₀ s / g₀ s)) := by
    filter_upwards [hsign₀, hsign₂] with s hs₀ hs₂
    unfold q fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
    rw [hs₀, hs₂]
  have hlineZero : HasDerivAt
      (fun s ↦ q (R (line s)) - q (line s)) 0 0 :=
    hquotient.congr_of_eventuallyEq heq
  have hactual := hFdiff.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline hline0.symm
  change HasDerivAt (fun s ↦ q (R (line s)) - q (line s))
    ((fderiv ℝ (fun x ↦ q (R x) - q x) w) z) 0 at hactual
  exact hactual.unique hlineZero

/-! ## The intrinsic fixed-product root on the zero-current-normal sheet -/

/-- Vanishing of the collision-safe current normal reconstructs the unique
monic linear completion factor of the positive five-node fixed pair.  The
witness is obtained from the degree-five coefficient of the ordinary-power
product defect, so no separation from a retained node and no coprimality of
the two canonical cubics is used. -/
theorem fiveNode_exists_fixedProduct_of_currentFactorNormal_eq_zero
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormal :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0) :
    ∃ beta : ℝ,
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu beta +
          Polynomial.C (threeStepWeightEnergy mu w) := by
  let v := threeStepWeightMap mu w
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu v
  let D := Lagrange.nodal Finset.univ mu
  let H := threeStepWeightEnergy mu w
  let J := threeStepWeightEnergy mu v
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  let beta := alpha - R.coeff 5
  let Ualpha := fiveNodeContinuedFactorNormalPolynomial mu alpha w
  let Ubeta := fiveNodeContinuedFactorNormalPolynomial mu beta w
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < J := by
    simpa [J, v] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hmoment : fiveNodeMomentNormal mu w (fiveNodePivot mu w) = 0 :=
    (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
      hmu alpha hw heval).1 hnormal
  have hreturn : threeStepWeightReturn mu w = w :=
    fiveNode_threeStepWeightReturn_eq_self_of_currentFactorNormal_eq_zero
      hmu alpha hw hsum heval hnormal
  have hthetaMap : fiveNodeCurrentRecoveryPivot mu v = theta := by
    calc
      fiveNodeCurrentRecoveryPivot mu v = fiveNodePivot mu v :=
        fiveNodeCurrentRecoveryPivot_eq_pivot hmu hv
      _ = fiveNodePivot mu w + fiveNodePivotDisplacement mu w :=
        fiveNodePivot_threeStepWeightMap hmu hw heval
      _ = fiveNodePivot mu w := by
        simp [fiveNodePivotDisplacement, hmoment]
      _ = fiveNodeCurrentRecoveryPivot mu w :=
        (fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw).symm
      _ = theta := rfl
  have hUdeg : Ualpha.natDegree ≤ 1 := by
    dsimp only [Ualpha]
    rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        Polynomial.natDegree_X_le
    · rw [Polynomial.natDegree_C]
      omega
  have hUcoeff : Ualpha.coeff 1 = R.coeff 5 := by
    dsimp only [Ualpha, R]
    rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
    simp
  have hUeval : Ualpha.eval theta = 0 := by
    dsimp only [Ualpha, theta]
    rw [fiveNodeContinuedFactorNormalPolynomial_eval_currentPivot]
    exact hnormal
  have hUalpha : Ualpha = Polynomial.C (R.coeff 5) *
      (Polynomial.X - Polynomial.C theta) := by
    rw [affinePolynomial_eq_slope_mul_X_sub_add_eval hUdeg theta,
      hUcoeff, hUeval]
    simp
  have hsubstitution : Ualpha = Ubeta +
      Polynomial.C (R.coeff 5) *
        (Polynomial.X - Polynomial.C theta) := by
    have hsub := fiveNodeContinuedFactorNormalPolynomial_substitution
      mu w alpha beta
    simpa [Ualpha, Ubeta, beta, theta] using hsub
  have hUbeta : Ubeta = 0 := by
    rw [hUalpha] at hsubstitution
    have h := congrArg
      (fun F : Polynomial ℝ ↦
        F - Polynomial.C (R.coeff 5) *
          (Polynomial.X - Polynomial.C theta)) hsubstitution
    have h' : (0 : Polynomial ℝ) = Ubeta := by
      simpa only [sub_self, add_sub_cancel_right] using h
    exact h'.symm
  have hfactor := fiveNode_continued_factor_identity_of_positive_regular
    hmu beta hw heval
  dsimp only at hfactor
  have hproductJ : P * Q = D * (Polynomial.X - Polynomial.C beta) +
      Polynomial.C J := by
    apply mul_left_cancel₀
      (Polynomial.isMonicOfDegree_X_sub_one theta).monic.ne_zero
    calc
      (Polynomial.X - Polynomial.C theta) * (P * Q) =
          (Polynomial.X - Polynomial.C theta) * P * Q := by ring
      _ = D * ((Polynomial.X - Polynomial.C theta) *
              (Polynomial.X - Polynomial.C beta) + Ubeta) +
            Polynomial.C J *
              (Polynomial.X - Polynomial.C
                (fiveNodeCurrentRecoveryPivot mu v)) := by
          simpa [P, Q, D, J, v, theta, beta, Ubeta] using hfactor
      _ = (Polynomial.X - Polynomial.C theta) *
            (D * (Polynomial.X - Polynomial.C beta) +
              Polynomial.C J) := by
          rw [hUbeta, hthetaMap]
          ring
  have hprodNode (i : Fin 5) : P.eval (mu i) * Q.eval (mu i) = J := by
    have hi := congrArg (fun F : ℝ[X] ↦ F.eval (mu i)) hproductJ
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hi
    rw [show D.eval (mu i) = 0 by
      exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)] at hi
    simpa only [zero_mul, zero_add] using hi
  have hJrelation : J = J ^ 2 / H := by
    change (∑ i : Fin 5,
      threeStepWeightMap mu w i *
        generalMonicEval 3
          (generalMonicCoefficients 3 mu
            (threeStepWeightMap mu w)) (mu i) ^ 2) = J ^ 2 / H
    calc
      (∑ i : Fin 5,
          threeStepWeightMap mu w i *
            generalMonicEval 3
              (generalMonicCoefficients 3 mu
                (threeStepWeightMap mu w)) (mu i) ^ 2) =
          ∑ i : Fin 5,
            (w i * P.eval (mu i) ^ 2 / H) * Q.eval (mu i) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [threeStepWeightMap, P, Q, H, v,
                threeStepWeightPolynomial_eval, threeStepWeightEval]
      _ = ∑ i : Fin 5,
            w i * (P.eval (mu i) * Q.eval (mu i)) ^ 2 / H := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = ∑ i : Fin 5, w i * J ^ 2 / H := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hprodNode i]
      _ = J ^ 2 / H := by
              rw [← Finset.sum_div, ← Finset.sum_mul, hsum, one_mul]
  have hJH : J = H := by
    field_simp [hH.ne'] at hJrelation
    nlinarith [hJ]
  refine ⟨beta, ?_⟩
  simpa [P, Q, D, H, J, beta,
    fiveNodeCompletedNodalPolynomial_eq_lagrange, hJH] using hproductJ

/-- The degree-five product-defect coefficient has the same first
variation before and after the two-block return at every regular
five-node fixed pair. The auxiliary root used to write the defect is
arbitrary; in particular the statement is unchanged at a collision of the
intrinsic missing root with a retained node. -/
theorem
    fiveNodeVirtualCubicProductDefect_coeff_five_returnIncrement_fderiv_apply_eq_zero
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (gamma beta : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu beta +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    (fderiv ℝ (fun x ↦
      (fiveNodeVirtualCubicProductDefect mu gamma
          (threeStepWeightReturn mu x)).coeff 5 -
        (fiveNodeVirtualCubicProductDefect mu gamma x).coeff 5) w) z = 0 := by
  let T : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightMap mu
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let P : (Fin 5 → ℝ) → ℝ[X] := threeStepWeightPolynomial mu
  let S : (Fin 5 → ℝ) → ℝ[X] := fun x ↦ P x * P (T x)
  let D := fiveNodeCompletedNodalPolynomial mu gamma
  let B : (Fin 5 → ℝ) → ℝ := fun x ↦ (S x - D).coeff 5
  let v := T w
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, T, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hTv : T v = w := by
    simpa [R, T, v, threeStepWeightReturn] using hreturn
  have hsumv : ∑ i : Fin 5, v i = 1 := by
    simpa [v, T] using threeStepWeightMap_sum hH.ne'
  have henergyv : threeStepWeightEnergy mu v =
      threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_map_eq_of_regular_fixedSheet
      hH.ne' hsum hfixed
  have hfixedv :
      threeStepWeightPolynomial mu v *
          threeStepWeightPolynomial mu (T v) =
        fiveNodeCompletedNodalPolynomial mu beta +
          Polynomial.C (threeStepWeightEnergy mu v) := by
    rw [hTv, henergyv]
    simpa [v, T, mul_comm] using hfixed
  have hTdiff : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap mu hdet hH.ne').differentiableAt
      (by simp [T])
  have hTdiffv : DifferentiableAt ℝ T v :=
    (contDiffAt_threeStepWeightMap mu hdetv hJ.ne').differentiableAt
      (by simp [T, v])
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne')
      |>.differentiableAt (by simp [R])
  let z₁ := (fderiv ℝ T w) z
  let z₂ := (fderiv ℝ R w) z
  let z₃ := (fderiv ℝ T w) z₂
  have hz₂ : z₂ = (fderiv ℝ T v) z₁ := by
    have hchain := congrArg (fun L ↦ L z)
      (fderiv_comp w hTdiffv hTdiff)
    change (fderiv ℝ (T ∘ T) w) z =
      (fderiv ℝ T v) z₁ at hchain
    change (fderiv ℝ (T ∘ T) w) z =
      (fderiv ℝ T v) ((fderiv ℝ T w) z)
    exact hchain
  have hRdiffv : DifferentiableAt ℝ R v := by
    have hdetNext : (finiteMomentGram 3 mu (T v)).det ≠ 0 := by
      rw [hTv]
      exact hdet
    have henergyNext : threeStepWeightEnergy mu (T v) ≠ 0 := by
      rw [hTv]
      exact hH.ne'
    exact (contDiffAt_threeStepWeightReturn mu hdetv hJ.ne'
      hdetNext henergyNext).differentiableAt (by simp [R, T, v])
  have hz₃ : z₃ = (fderiv ℝ R v) z₁ := by
    have hTdiffNext : DifferentiableAt ℝ T (T v) := by
      rw [hTv]
      exact hTdiff
    have hchain := congrArg (fun L ↦ L z₁)
      (fderiv_comp v hTdiffNext hTdiffv)
    change (fderiv ℝ (T ∘ T) v) z₁ =
      (fderiv ℝ T (T v)) ((fderiv ℝ T v) z₁) at hchain
    rw [hTv, ← hz₂] at hchain
    change (fderiv ℝ T w) z₂ = (fderiv ℝ (T ∘ T) v) z₁
    exact hchain.symm
  have hpReturn :
      threeStepWeightPolynomialVariation mu w z₂ =
        threeStepWeightPolynomialVariation mu w z := by
    simpa [z₂, R] using
      fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
        (mu := mu) (w := w) (z := z) (alpha := beta)
        hdet hH.ne' hdetv hJ.ne' hsum hfixed
  have hqReturn :
      threeStepWeightPolynomialVariation mu v z₃ =
        threeStepWeightPolynomialVariation mu v z₁ := by
    rw [hz₃]
    have hdetNext : (finiteMomentGram 3 mu (T v)).det ≠ 0 := by
      rw [hTv]
      exact hdet
    have henergyNext : threeStepWeightEnergy mu (T v) ≠ 0 := by
      rw [hTv]
      exact hH.ne'
    simpa [R] using
      fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
        (mu := mu) (w := v) (z := z₁) (alpha := beta)
        hdetv hJ.ne' hdetNext henergyNext hsumv hfixedv
  have hline (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ fun i ↦ w i + s * d i) d 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (d i)) using 1
    simp
  have hline0 (d : Fin 5 → ℝ) :
      (fun i ↦ w i + (0 : ℝ) * d i) = w := by
    funext i
    simp
  have hmapLine (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ T (fun i ↦ w i + s * d i))
      ((fderiv ℝ T w) d) 0 := by
    exact hTdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hline d) (hline0 d).symm
  have hS5 (d : Fin 5 → ℝ) : HasDerivAt
      (fun s : ℝ ↦ (S (fun i ↦ w i + s * d i)).coeff 5)
      ((threeStepWeightPolynomialVariation mu w d).coeff 2 +
        (threeStepWeightPolynomialVariation mu v
          ((fderiv ℝ T w) d)).coeff 2) 0 := by
    have hp := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := w) (z := d) (W := fun s : ℝ ↦
        fun i ↦ w i + s * d i) (hline d) (hline0 d) hdet (2 : Fin 3)
    have hq := HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := v) (z := (fderiv ℝ T w) d)
      (W := fun s : ℝ ↦ T (fun i ↦ w i + s * d i))
      (hmapLine d) (by simp [T, v]) hdetv (2 : Fin 3)
    apply (hp.add hq).congr_of_eventuallyEq
    filter_upwards [] with s
    dsimp only [S, P]
    rw [fiveNode_monicCubic_mul_monicCubic_coeff_five
      (threeStepWeightPolynomial_isMonicOfDegree mu _)
      (threeStepWeightPolynomial_isMonicOfDegree mu _)]
    rfl
  have hBformula (x : Fin 5 → ℝ) :
      B x = (P x).coeff 2 + (P (T x)).coeff 2 - D.coeff 5 := by
    dsimp only [B, S]
    rw [Polynomial.coeff_sub,
      fiveNode_monicCubic_mul_monicCubic_coeff_five
        (threeStepWeightPolynomial_isMonicOfDegree mu _)
        (threeStepWeightPolynomial_isMonicOfDegree mu _)]
  have hBdiff : DifferentiableAt ℝ B w := by
    have hp : DifferentiableAt ℝ (fun x ↦ (P x).coeff 2) w := by
      simpa [P] using
        (contDiffAt_threeStepWeightPolynomial_coeff mu hdet (2 : Fin 3))
          |>.differentiableAt (by simp)
    have hqOuter : DifferentiableAt ℝ (fun x ↦ (P x).coeff 2) v := by
      simpa [P] using
        (contDiffAt_threeStepWeightPolynomial_coeff mu hdetv (2 : Fin 3))
          |>.differentiableAt (by simp)
    have hq : DifferentiableAt ℝ (fun x ↦ (P (T x)).coeff 2) w :=
      by simpa only [Function.comp_def] using hqOuter.comp w hTdiff
    have hraw := (hp.add hq).sub_const (D.coeff 5)
    apply hraw.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x ↦ by
      simpa only [Pi.add_apply, Pi.sub_apply] using hBformula x
  have hBfderiv (d : Fin 5 → ℝ) :
      (fderiv ℝ B w) d =
        (threeStepWeightPolynomialVariation mu w d).coeff 2 +
          (threeStepWeightPolynomialVariation mu v
            ((fderiv ℝ T w) d)).coeff 2 := by
    have hactual := hBdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hline d) (hline0 d).symm
    have hexplicit := (hS5 d).sub_const (D.coeff 5)
    have hexplicit' : HasDerivAt
        (fun s : ℝ ↦ B (fun i ↦ w i + s * d i))
        ((threeStepWeightPolynomialVariation mu w d).coeff 2 +
          (threeStepWeightPolynomialVariation mu v
            ((fderiv ℝ T w) d)).coeff 2) 0 := by
      apply hexplicit.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun s ↦ by
        dsimp only [B]
        rw [Polynomial.coeff_sub]
    exact hactual.unique hexplicit'
  have hBreturnDiff : DifferentiableAt ℝ (B ∘ R) w := by
    have hout : DifferentiableAt ℝ B (R w) := by
      rw [hreturn]
      exact hBdiff
    exact hout.comp w hRdiff
  have hcomp : (fderiv ℝ (B ∘ R) w) z = (fderiv ℝ B w) z₂ := by
    have hc := congrArg (fun L ↦ L z)
      (fderiv_comp w (by rw [hreturn]; exact hBdiff) hRdiff)
    rw [hreturn] at hc
    simpa [z₂] using hc
  change (fderiv ℝ (fun x ↦ (B ∘ R) x - B x) w) z = 0
  rw [fderiv_fun_sub hBreturnDiff hBdiff, sub_apply,
    hcomp, hBfderiv z₂, hBfderiv z]
  change
    (threeStepWeightPolynomialVariation mu w z₂).coeff 2 +
        (threeStepWeightPolynomialVariation mu v z₃).coeff 2 -
      ((threeStepWeightPolynomialVariation mu w z).coeff 2 +
        (threeStepWeightPolynomialVariation mu v z₁).coeff 2) = 0
  rw [hpReturn, hqReturn]
  ring

/-- The degree-five ordinary product-defect coefficient is smooth on the
two successive moment-regular charts. -/
theorem contDiffAt_fiveNodeVirtualCubicProductDefect_coeff_five
    {mu w : Fin 5 → ℝ} (gamma : ℝ)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun x ↦ (fiveNodeVirtualCubicProductDefect mu gamma x).coeff 5) w := by
  let T : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightMap mu
  let P : (Fin 5 → ℝ) → ℝ[X] := threeStepWeightPolynomial mu
  let D := fiveNodeCompletedNodalPolynomial mu gamma
  have hT : ContDiffAt ℝ ⊤ T w := by
    simpa [T] using contDiffAt_threeStepWeightMap mu hdet henergy
  have hp : ContDiffAt ℝ ⊤ (fun x ↦ (P x).coeff 2) w := by
    simpa [P] using
      contDiffAt_threeStepWeightPolynomial_coeff mu hdet (2 : Fin 3)
  have hqOuter : ContDiffAt ℝ ⊤ (fun x ↦ (P x).coeff 2) (T w) := by
    simpa [P, T] using
      contDiffAt_threeStepWeightPolynomial_coeff mu hdetNext (2 : Fin 3)
  have hq : ContDiffAt ℝ ⊤ (fun x ↦ (P (T x)).coeff 2) w := by
    simpa only [Function.comp_def] using hqOuter.comp w hT
  have hraw := (hp.add hq).sub
    (contDiffAt_const (c := D.coeff 5))
  apply hraw.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x ↦ by
    change
      (threeStepWeightPolynomial mu x *
          threeStepWeightPolynomial mu (threeStepWeightMap mu x) -
        fiveNodeCompletedNodalPolynomial mu gamma).coeff 5 =
      (P x).coeff 2 + (P (T x)).coeff 2 - D.coeff 5
    rw [Polynomial.coeff_sub,
      fiveNode_monicCubic_mul_monicCubic_coeff_five
        (threeStepWeightPolynomial_isMonicOfDegree mu _)
        (threeStepWeightPolynomial_isMonicOfDegree mu _)]

/-- Local smoothness of the current-root normal from its affine two-point
formula. -/
theorem contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot_of_regular
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w := by
  let U : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
  let B : (Fin 5 → ℝ) → ℝ := fun x ↦
    (fiveNodeVirtualCubicProductDefect mu alpha x).coeff 5
  let gap : (Fin 5 → ℝ) → ℝ := fun x ↦
    alpha - fiveNodeCurrentRecoveryPivot mu x
  have hU : ContDiffAt ℝ ⊤ U w := by
    simpa [U] using
      contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
        hmu alpha hdet henergy hdetNext
  have hB : ContDiffAt ℝ ⊤ B w := by
    simpa [B] using
      contDiffAt_fiveNodeVirtualCubicProductDefect_coeff_five
        alpha hdet henergy hdetNext
  have hgap : ContDiffAt ℝ ⊤ gap w := by
    exact contDiffAt_const.sub
      (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet henergy)
  have hformula :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha =
        fun x ↦ U x - gap x * B x := by
    funext x
    have h := fiveNodeContinuedFactorNormalAtMissingRoot_eq_current_add_gap_mul_defectTop
      mu alpha x
    dsimp only [U, gap, B] at h ⊢
    rw [h]
    ring
  rw [hformula]
  exact hU.sub (hgap.mul hB)

/-- The collision-safe current-root normal has zero first return increment
at every positive regular fixed pair.  This version is intrinsic: the
auxiliary root used to name the current normal may differ from the actual
linear completion factor `beta`. -/
theorem
    fiveNodeContinuedFactorNormalAtCurrentPivot_returnIncrement_fderiv_apply_eq_zero
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha beta : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu beta +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    (fderiv ℝ (fun x ↦
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
          (threeStepWeightReturn mu x) -
        fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha x) w) z = 0 := by
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let A : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let U : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtMissingRoot mu beta
  let B : (Fin 5 → ℝ) → ℝ := fun x ↦
    (fiveNodeVirtualCubicProductDefect mu beta x).coeff 5
  let g : (Fin 5 → ℝ) → ℝ := fun x ↦
    beta - fiveNodeCurrentRecoveryPivot mu x
  let v := threeStepWeightMap mu w
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hAw : A w = 0 := by
    change fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0
    rw [fiveNodeContinuedFactorNormalAtCurrentPivot_independent_missingRoot
      mu w alpha beta]
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
    dsimp only [fiveNodeVirtualCubicProductDefect]
    rw [hfixed]
    simp
  have hBw : B w = 0 := by
    dsimp only [B, fiveNodeVirtualCubicProductDefect]
    rw [hfixed]
    simp
  have hUsmooth : ContDiffAt ℝ ⊤ U w := by
    simpa [U] using
      contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
        hmu beta hdet hH.ne' hdetv
  have hBsmooth : ContDiffAt ℝ ⊤ B w := by
    simpa [B] using
      contDiffAt_fiveNodeVirtualCubicProductDefect_coeff_five
        beta hdet hH.ne' hdetv
  have hgsmooth : ContDiffAt ℝ ⊤ g w := by
    exact contDiffAt_const.sub
      (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne')
  have hAformula : A = fun x ↦ U x - g x * B x := by
    funext x
    have h := fiveNodeContinuedFactorNormalAtMissingRoot_eq_current_add_gap_mul_defectTop
      mu beta x
    dsimp only at h
    have hcurrent :
        fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha x =
          fiveNodeContinuedFactorNormalAtCurrentPivot mu beta x :=
      fiveNodeContinuedFactorNormalAtCurrentPivot_independent_missingRoot
        mu x alpha beta
    dsimp only [A, U, g, B]
    rw [hcurrent, h]
    ring
  have hAsmooth : ContDiffAt ℝ ⊤ A w := by
    rw [hAformula]
    exact hUsmooth.sub (hgsmooth.mul hBsmooth)
  have hRsmooth : ContDiffAt ℝ ⊤ R w := by
    simpa [R, v] using
      contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne'
  have hFAsmooth : DifferentiableAt ℝ (fun x ↦ A (R x) - A x) w := by
    have hAR : ContDiffAt ℝ ⊤ (A ∘ R) w := by
      have hout : ContDiffAt ℝ ⊤ A (R w) := by
        rw [hreturn]
        exact hAsmooth
      exact hout.comp w hRsmooth
    exact (hAR.sub hAsmooth).differentiableAt (by simp)
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hline0 : line 0 = w := by
    funext i
    simp [line]
  have hlineSmooth : ContDiffAt ℝ ⊤ line 0 := by
    dsimp only [line]
    fun_prop
  have hRline : HasDerivAt (fun s ↦ R (line s))
      ((fderiv ℝ R w) z) 0 :=
    hRsmooth.differentiableAt (by simp)
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm
  let a₀ : ℝ → ℝ := fun s ↦ A (line s)
  let a₂ : ℝ → ℝ := fun s ↦ A (R (line s))
  let u₀ : ℝ → ℝ := fun s ↦ U (line s)
  let u₂ : ℝ → ℝ := fun s ↦ U (R (line s))
  let b₀ : ℝ → ℝ := fun s ↦ B (line s)
  let b₂ : ℝ → ℝ := fun s ↦ B (R (line s))
  let g₀ : ℝ → ℝ := fun s ↦ g (line s)
  let g₂ : ℝ → ℝ := fun s ↦ g (R (line s))
  have hsmooth₀ {F : (Fin 5 → ℝ) → ℝ}
      (hF : ContDiffAt ℝ ⊤ F w) : DifferentiableAt ℝ (fun s ↦ F (line s)) 0 := by
    have hout : ContDiffAt ℝ ⊤ F (line 0) := by
      rw [hline0]
      exact hF
    exact (hout.comp 0 hlineSmooth)
      |>.differentiableAt (by simp)
  have hsmooth₂ {F : (Fin 5 → ℝ) → ℝ}
      (hF : ContDiffAt ℝ ⊤ F w) :
      DifferentiableAt ℝ (fun s ↦ F (R (line s))) 0 := by
    have hRlineSmooth : ContDiffAt ℝ ⊤ (R ∘ line) 0 := by
      have hout : ContDiffAt ℝ ⊤ R (line 0) := by
        rw [hline0]
        exact hRsmooth
      exact hout.comp 0 hlineSmooth
    have hout : ContDiffAt ℝ ⊤ F ((R ∘ line) 0) := by
      rw [Function.comp_apply, hline0, hreturn]
      exact hF
    exact (hout.comp 0 hRlineSmooth).differentiableAt (by simp)
  have ha₀diff : DifferentiableAt ℝ a₀ 0 := hsmooth₀ hAsmooth
  have ha₂diff : DifferentiableAt ℝ a₂ 0 := hsmooth₂ hAsmooth
  have hu₀diff : DifferentiableAt ℝ u₀ 0 := hsmooth₀ hUsmooth
  have hu₂diff : DifferentiableAt ℝ u₂ 0 := hsmooth₂ hUsmooth
  have hb₀diff : DifferentiableAt ℝ b₀ 0 := hsmooth₀ hBsmooth
  have hb₂diff : DifferentiableAt ℝ b₂ 0 := hsmooth₂ hBsmooth
  have hg₀diff : DifferentiableAt ℝ g₀ 0 := hsmooth₀ hgsmooth
  have hg₂diff : DifferentiableAt ℝ g₂ 0 := hsmooth₂ hgsmooth
  have ha₀zero : a₀ 0 = 0 := by simp [a₀, hline0, hAw]
  have ha₂zero : a₂ 0 = 0 := by simp [a₂, line, hreturn, hAw]
  have hb₀zero : b₀ 0 = 0 := by simp [b₀, hline0, hBw]
  have hb₂zero : b₂ 0 = 0 := by simp [b₂, line, hreturn, hBw]
  have hgbase : g₂ 0 = g₀ 0 := by simp [g₂, g₀, line, hreturn]
  have hBambient :
      (fderiv ℝ (fun x ↦ B (R x) - B x) w) z = 0 := by
    simpa only [B, R] using
      fiveNodeVirtualCubicProductDefect_coeff_five_returnIncrement_fderiv_apply_eq_zero
        hmu beta beta hw hsum heval hfixed (z := z)
  have hBinc : HasDerivAt (fun s ↦ b₂ s - b₀ s) 0 0 := by
    have hBR : DifferentiableAt ℝ (B ∘ R) w := by
      have hout : DifferentiableAt ℝ B (R w) := by
        rw [hreturn]
        exact hBsmooth.differentiableAt (by simp)
      exact hout.comp w (hRsmooth.differentiableAt (by simp))
    have hFB : DifferentiableAt ℝ (fun x ↦ B (R x) - B x) w :=
      hBR.sub (hBsmooth.differentiableAt (by simp))
    have hchain := hFB.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
    rw [hBambient] at hchain
    change HasDerivAt (fun s ↦ b₂ s - b₀ s) 0 0 at hchain
    exact hchain
  have hUambient :
      (fderiv ℝ (fun x ↦ U (R x) - U x) w) z = 0 := by
    simpa only [U, R] using
      fiveNodeContinuedFactorNormalAtMissingRoot_returnIncrement_fderiv_apply_eq_zero
        hmu beta hw hsum heval hfixed (z := z)
  have hUinc : HasDerivAt (fun s ↦ u₂ s - u₀ s) 0 0 := by
    have hUR : DifferentiableAt ℝ (U ∘ R) w := by
      have hout : DifferentiableAt ℝ U (R w) := by
        rw [hreturn]
        exact hUsmooth.differentiableAt (by simp)
      exact hout.comp w (hRsmooth.differentiableAt (by simp))
    have hFU : DifferentiableAt ℝ (fun x ↦ U (R x) - U x) w :=
      hUR.sub (hUsmooth.differentiableAt (by simp))
    have hchain := hFU.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
    rw [hUambient] at hchain
    change HasDerivAt (fun s ↦ u₂ s - u₀ s) 0 0 at hchain
    exact hchain
  have hbderiv : deriv b₂ 0 = deriv b₀ 0 := by
    have hexplicit := hb₂diff.hasDerivAt.sub hb₀diff.hasDerivAt
    have heq := hBinc.unique hexplicit
    linarith
  have hproductInc : HasDerivAt
      (fun s ↦ g₂ s * b₂ s - g₀ s * b₀ s) 0 0 := by
    have hraw : HasDerivAt
        ((fun s ↦ g₂ s * b₂ s) - fun s ↦ g₀ s * b₀ s)
        ((deriv g₂ 0 * b₂ 0 + g₂ 0 * deriv b₂ 0) -
          (deriv g₀ 0 * b₀ 0 + g₀ 0 * deriv b₀ 0)) 0 :=
      (hg₂diff.hasDerivAt.mul hb₂diff.hasDerivAt).sub
        (hg₀diff.hasDerivAt.mul hb₀diff.hasDerivAt)
    have hderivative :
        (deriv g₂ 0 * b₂ 0 + g₂ 0 * deriv b₂ 0) -
          (deriv g₀ 0 * b₀ 0 + g₀ 0 * deriv b₀ 0) = 0 := by
      rw [hb₂zero, hb₀zero, hgbase, hbderiv]
      ring
    rw [hderivative] at hraw
    change HasDerivAt
      (fun s ↦ g₂ s * b₂ s - g₀ s * b₀ s) 0 0 at hraw
    exact hraw
  have hAinc : HasDerivAt (fun s ↦ a₂ s - a₀ s) 0 0 := by
    have hraw := hUinc.sub hproductInc
    have heq : (fun s ↦ a₂ s - a₀ s) =ᶠ[nhds 0]
        (fun s ↦ (u₂ s - u₀ s) -
          (g₂ s * b₂ s - g₀ s * b₀ s)) :=
      Filter.Eventually.of_forall fun s ↦ by
        have h0 := congrFun hAformula (line s)
        have h2 := congrFun hAformula (R (line s))
        dsimp only [a₂, a₀, u₂, u₀, g₂, g₀, b₂, b₀] at h0 h2 ⊢
        rw [h0, h2]
        ring
    simpa only [sub_self] using hraw.congr_of_eventuallyEq heq
  have hactual := hFAsmooth.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline hline0.symm
  change HasDerivAt (fun s ↦ a₂ s - a₀ s)
    ((fderiv ℝ (fun x ↦ A (R x) - A x) w) z) 0 at hactual
  exact hactual.unique hAinc

/-- The adapted continued transverse coordinate has zero first return jet
at a regular fixed pair even when the root used in that coordinate is not
the intrinsic linear completion factor of the pair.  This is the sheetwise
form needed by scalar square division. -/
theorem
    fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_fixedProduct
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha beta : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu beta +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    (fderiv ℝ (fun x ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu x) -
        fiveNodeContinuedTransverseQ mu alpha x) w) z = 0 := by
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let A : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let B : (Fin 5 → ℝ) → ℝ := fun x ↦
    (fiveNodeVirtualCubicProductDefect mu alpha x).coeff 5
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let gap : (Fin 5 → ℝ) → ℝ := fun x ↦
    alpha - fiveNodeCurrentRecoveryPivot mu x
  let v := threeStepWeightMap mu w
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hAw : A w = 0 := by
    change fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0
    rw [fiveNodeContinuedFactorNormalAtCurrentPivot_independent_missingRoot
      mu w alpha beta]
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
    dsimp only [fiveNodeVirtualCubicProductDefect]
    rw [hfixed]
    simp
  have hRsmooth : ContDiffAt ℝ ⊤ R w := by
    simpa [R, v] using
      contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne'
  have hAsmooth : ContDiffAt ℝ ⊤ A w := by
    simpa [A] using
      contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot_of_regular
        hmu alpha hdet hH.ne' hdetv
  have hBsmooth : ContDiffAt ℝ ⊤ B w := by
    simpa [B] using
      contDiffAt_fiveNodeVirtualCubicProductDefect_coeff_five
        alpha hdet hH.ne' hdetv
  have hqsmooth : ContDiffAt ℝ ⊤ q w := by
    simpa [q] using
      contDiffAt_fiveNodeContinuedTransverseQ
        hmu hdet hH.ne' hdetv hgap
  have hqRsmooth : ContDiffAt ℝ ⊤ (q ∘ R) w := by
    have hout : ContDiffAt ℝ ⊤ q (R w) := by
      rw [hreturn]
      exact hqsmooth
    exact hout.comp w hRsmooth
  have hFsmooth : DifferentiableAt ℝ (fun x ↦ q (R x) - q x) w :=
    (hqRsmooth.sub hqsmooth).differentiableAt (by simp)
  have hgapSmooth : ContDiffAt ℝ ⊤ gap w := by
    exact contDiffAt_const.sub
      (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne')
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hline0 : line 0 = w := by
    funext i
    simp [line]
  have hlineSmooth : ContDiffAt ℝ ⊤ line 0 := by
    dsimp only [line]
    fun_prop
  have hRlineSmooth : ContDiffAt ℝ ⊤ (R ∘ line) 0 := by
    have hout : ContDiffAt ℝ ⊤ R (line 0) := by
      rw [hline0]
      exact hRsmooth
    exact hout.comp 0 hlineSmooth
  let a₀ : ℝ → ℝ := fun s ↦ A (line s)
  let a₂ : ℝ → ℝ := fun s ↦ A (R (line s))
  let b₀ : ℝ → ℝ := fun s ↦ B (line s)
  let b₂ : ℝ → ℝ := fun s ↦ B (R (line s))
  let g₀ : ℝ → ℝ := fun s ↦ gap (line s)
  let g₂ : ℝ → ℝ := fun s ↦ gap (R (line s))
  have hsmooth₀ {F : (Fin 5 → ℝ) → ℝ}
      (hF : ContDiffAt ℝ ⊤ F w) : DifferentiableAt ℝ (fun s ↦ F (line s)) 0 := by
    have hout : ContDiffAt ℝ ⊤ F (line 0) := by
      rw [hline0]
      exact hF
    exact (hout.comp 0 hlineSmooth).differentiableAt (by simp)
  have hsmooth₂ {F : (Fin 5 → ℝ) → ℝ}
      (hF : ContDiffAt ℝ ⊤ F w) :
      DifferentiableAt ℝ (fun s ↦ F (R (line s))) 0 := by
    have hout : ContDiffAt ℝ ⊤ F ((R ∘ line) 0) := by
      rw [Function.comp_apply, hline0, hreturn]
      exact hF
    exact (hout.comp 0 hRlineSmooth).differentiableAt (by simp)
  have ha₀diff : DifferentiableAt ℝ a₀ 0 := hsmooth₀ hAsmooth
  have ha₂diff : DifferentiableAt ℝ a₂ 0 := hsmooth₂ hAsmooth
  have hb₀diff : DifferentiableAt ℝ b₀ 0 := hsmooth₀ hBsmooth
  have hb₂diff : DifferentiableAt ℝ b₂ 0 := hsmooth₂ hBsmooth
  have hg₀diff : DifferentiableAt ℝ g₀ 0 := hsmooth₀ hgapSmooth
  have hg₂diff : DifferentiableAt ℝ g₂ 0 := hsmooth₂ hgapSmooth
  have ha₀zero : a₀ 0 = 0 := by simp [a₀, hline0, hAw]
  have ha₂zero : a₂ 0 = 0 := by simp [a₂, line, hreturn, hAw]
  have hg₀base : g₀ 0 = gap w := by simp [g₀, hline0]
  have hg₂base : g₂ 0 = gap w := by simp [g₂, line, hreturn]
  have hgapne : gap w ≠ 0 := sub_ne_zero.mpr hgap
  have hAambient :
      (fderiv ℝ (fun x ↦ A (R x) - A x) w) z = 0 := by
    simpa only [A, R] using
      fiveNodeContinuedFactorNormalAtCurrentPivot_returnIncrement_fderiv_apply_eq_zero
        hmu alpha beta hw hsum heval hfixed (z := z)
  have hAinc : HasDerivAt (fun s ↦ a₂ s - a₀ s) 0 0 := by
    have hAR : DifferentiableAt ℝ (A ∘ R) w := by
      have hout : DifferentiableAt ℝ A (R w) := by
        rw [hreturn]
        exact hAsmooth.differentiableAt (by simp)
      exact hout.comp w (hRsmooth.differentiableAt (by simp))
    have hFA : DifferentiableAt ℝ (fun x ↦ A (R x) - A x) w :=
      hAR.sub (hAsmooth.differentiableAt (by simp))
    have hchain := hFA.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
    rw [hAambient] at hchain
    change HasDerivAt (fun s ↦ a₂ s - a₀ s) 0 0 at hchain
    exact hchain
  have hquotient := hasDerivAt_oriented_div_sub_eq_zero
    ha₀diff ha₂diff hg₀diff hg₂diff
    ha₀zero ha₂zero hg₀base hg₂base hgapne hAinc
    (c := Real.sign (gap w))
  have hBambient :
      (fderiv ℝ (fun x ↦ B (R x) - B x) w) z = 0 := by
    simpa only [B, R] using
      fiveNodeVirtualCubicProductDefect_coeff_five_returnIncrement_fderiv_apply_eq_zero
        hmu alpha beta hw hsum heval hfixed (z := z)
  have hBinc : HasDerivAt (fun s ↦ b₂ s - b₀ s) 0 0 := by
    have hBR : DifferentiableAt ℝ (B ∘ R) w := by
      have hout : DifferentiableAt ℝ B (R w) := by
        rw [hreturn]
        exact hBsmooth.differentiableAt (by simp)
      exact hout.comp w (hRsmooth.differentiableAt (by simp))
    have hFB : DifferentiableAt ℝ (fun x ↦ B (R x) - B x) w :=
      hBR.sub (hBsmooth.differentiableAt (by simp))
    have hchain := hFB.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
    rw [hBambient] at hchain
    change HasDerivAt (fun s ↦ b₂ s - b₀ s) 0 0 at hchain
    exact hchain
  have hdefect : HasDerivAt
      (fun s ↦ Real.sign (gap w) * (-b₂ s) -
        Real.sign (gap w) * (-b₀ s)) 0 0 := by
    have hraw := hBinc.neg.const_mul (Real.sign (gap w))
    have hrawZero : HasDerivAt
        (fun s ↦ Real.sign (gap w) * (-(b₂ s - b₀ s))) 0 0 := by
      simpa using hraw
    apply hrawZero.congr_of_eventuallyEq
    filter_upwards [] with s
    ring
  have hsign₀ : ∀ᶠ s in nhds (0 : ℝ),
      Real.sign (g₀ s) = Real.sign (gap w) := by
    rcases lt_or_gt_of_ne hgapne with hneg | hpos
    · filter_upwards
        [hg₀diff.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₀base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₀diff.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₀base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hsign₂ : ∀ᶠ s in nhds (0 : ℝ),
      Real.sign (g₂ s) = Real.sign (gap w) := by
    rcases lt_or_gt_of_ne hgapne with hneg | hpos
    · filter_upwards
        [hg₂diff.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₂base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₂diff.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₂base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hmodel : HasDerivAt
      (fun s ↦ Real.sign (gap w) * (-a₂ s / g₂ s - b₂ s) -
        Real.sign (gap w) * (-a₀ s / g₀ s - b₀ s)) 0 0 := by
    have hraw := hquotient.add hdefect
    have hrawZero : HasDerivAt
        ((fun s ↦ Real.sign (gap w) * (-a₂ s / g₂ s) -
            Real.sign (gap w) * (-a₀ s / g₀ s)) +
          fun s ↦ Real.sign (gap w) * (-b₂ s) -
            Real.sign (gap w) * (-b₀ s)) 0 0 := by
      simpa using hraw
    apply hrawZero.congr_of_eventuallyEq
    filter_upwards [] with s
    simp only [Pi.add_apply]
    ring
  have heq : (fun s ↦ q (R (line s)) - q (line s)) =ᶠ[nhds 0]
      (fun s ↦ Real.sign (gap w) * (-a₂ s / g₂ s - b₂ s) -
        Real.sign (gap w) * (-a₀ s / g₀ s - b₀ s)) := by
    filter_upwards [hsign₀, hsign₂] with s hs₀ hs₂
    have hq₀ := fiveNodeContinuedTransverseQ_eq_currentNormal_and_defectTop
      mu alpha (line s)
    have hq₂ := fiveNodeContinuedTransverseQ_eq_currentNormal_and_defectTop
      mu alpha (R (line s))
    have hg₀ne : alpha ≠ fiveNodeCurrentRecoveryPivot mu (line s) := by
      apply sub_ne_zero.mp
      have hsbase : Real.sign (gap w) ≠ 0 := by
        intro hs
        exact hgapne (Real.sign_eq_zero_iff.mp hs)
      have hslocal : Real.sign (g₀ s) ≠ 0 := by
        rw [hs₀]
        exact hsbase
      have hgne : g₀ s ≠ 0 := by
        intro hg
        apply hslocal
        rw [hg, Real.sign_zero]
      simpa only [g₀, gap] using hgne
    have hg₂ne : alpha ≠ fiveNodeCurrentRecoveryPivot mu (R (line s)) := by
      apply sub_ne_zero.mp
      have hsbase : Real.sign (gap w) ≠ 0 := by
        intro hs
        exact hgapne (Real.sign_eq_zero_iff.mp hs)
      have hslocal : Real.sign (g₂ s) ≠ 0 := by
        rw [hs₂]
        exact hsbase
      have hgne : g₂ s ≠ 0 := by
        intro hg
        apply hslocal
        rw [hg, Real.sign_zero]
      simpa only [g₂, gap] using hgne
    specialize hq₀ hg₀ne
    specialize hq₂ hg₂ne
    dsimp only at hq₀ hq₂
    dsimp only [q, a₂, a₀, b₂, b₀, g₂, g₀, A, B, gap]
    rw [hq₂, hq₀, hs₂, hs₀]
  have hlineZero := hmodel.congr_of_eventuallyEq heq
  have hactual := hFsmooth.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline hline0.symm
  change HasDerivAt (fun s ↦ q (R (line s)) - q (line s))
    ((fderiv ℝ (fun x ↦ q (R x) - q x) w) z) 0 at hactual
  exact hactual.unique hlineZero

/-- Intrinsic zero-sheet form of the continued transverse first-jet
cancellation.  The linear completion factor is reconstructed from the
current-normal equation, so callers do not need to choose or retain its
root.  In particular this statement is unchanged at a retained-node
collision or a common root of the two canonical cubics. -/
theorem
    fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_currentNormal_eq_zero
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormal :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    (fderiv ℝ (fun x ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu x) -
        fiveNodeContinuedTransverseQ mu alpha x) w) z = 0 := by
  obtain ⟨beta, hfixed⟩ :=
    fiveNode_exists_fixedProduct_of_currentFactorNormal_eq_zero
      hmu alpha hw hsum heval hnormal
  exact
    fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_fixedProduct
      hmu alpha beta hw hsum heval hfixed hgap

/-! ## The intrinsic probability-hyperplane chart -/

/-- The mass functional whose kernel is the tangent space to the five-node
probability hyperplane. -/
def fiveNodeWeightSumLinear : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i : Fin 5, z i
  map_add' z u := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c z := by
    simp [Finset.mul_sum]

/-- The four-dimensional tangent space to the five-node probability
hyperplane. -/
abbrev FiveNodeProbabilityTangent : Type :=
  LinearMap.ker fiveNodeWeightSumLinear

/-- Affine probability-hyperplane coordinates centered at `w`. -/
def fiveNodeProbabilityAffineChart
    (w : Fin 5 → ℝ) (z : FiveNodeProbabilityTangent) : Fin 5 → ℝ :=
  w + z.1

@[simp]
theorem fiveNodeProbabilityAffineChart_zero (w : Fin 5 → ℝ) :
    fiveNodeProbabilityAffineChart w 0 = w := by
  simp [fiveNodeProbabilityAffineChart]

/-- The affine probability chart has the canonical kernel inclusion as its
derivative at every point. -/
theorem hasFDerivAt_fiveNodeProbabilityAffineChart
    (w : Fin 5 → ℝ) (z : FiveNodeProbabilityTangent) :
    HasFDerivAt (fiveNodeProbabilityAffineChart w)
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL z := by
  have hconst : HasFDerivAt
      (fun _ : FiveNodeProbabilityTangent ↦ w) 0 z :=
    hasFDerivAt_const (𝕜 := ℝ) (x := z) w
  have hsubtype : HasFDerivAt
      (fun u : FiveNodeProbabilityTangent ↦ (u.1 : Fin 5 → ℝ))
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL z :=
    (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.hasFDerivAt
  simpa [fiveNodeProbabilityAffineChart] using hconst.add hsubtype

/-- A negative normalized transverse coefficient gives the continued-`q` decrement on a full relative neighborhood of a positive
fixed point in the probability hyperplane. The zero-sheet hypothesis of
scalar square division is discharged by the collision-safe intrinsic first
jet above; no completion root is chosen in the statement. -/
theorem
    eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_probabilityChart
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormalZero :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (z : FiveNodeProbabilityTangent)
    (hzNormal :
      (fderiv ℝ
        (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z.1 = 1)
    (hcoefficientNeg :
      secondOrderHadamardCoefficient
        (fun u : FiveNodeProbabilityTangent ↦
          fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu
                (fiveNodeProbabilityAffineChart w u)) -
            fiveNodeContinuedTransverseQ mu alpha
              (fiveNodeProbabilityAffineChart w u))
        0 z 0 < 0) :
    ∀ᶠ u : FiveNodeProbabilityTangent in nhds 0,
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu
            (fiveNodeProbabilityAffineChart w u)) ≤
        fiveNodeContinuedTransverseQ mu alpha
          (fiveNodeProbabilityAffineChart w u) := by
  let normal : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let R : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightReturn mu
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let F : (Fin 5 → ℝ) → ℝ := fun x ↦ q (R x) - q x
  let chart : FiveNodeProbabilityTangent → Fin 5 → ℝ :=
    fiveNodeProbabilityAffineChart w
  let normalT : FiveNodeProbabilityTangent → ℝ := normal ∘ chart
  let f : FiveNodeProbabilityTangent → ℝ := F ∘ chart
  let v := threeStepWeightMap mu w
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hnormalSmooth : ContDiffAt ℝ 2 normal w := by
    exact (contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot
      alpha hdet hH.ne' hdetv).of_le (by norm_num)
  have hreturnSmooth : ContDiffAt ℝ 2 R w := by
    simpa only [R, v] using
      (contDiffAt_threeStepWeightReturn mu
        hdet hH.ne' hdetv hJ.ne').of_le (by norm_num)
  have hqSmooth : ContDiffAt ℝ 2 q w := by
    simpa only [q] using
      (contDiffAt_fiveNodeContinuedTransverseQ
        hmu hdet hH.ne' hdetv hgap).of_le (by norm_num)
  have hreturn : R w = w := by
    obtain ⟨beta, hfixed⟩ :=
      fiveNode_exists_fixedProduct_of_currentFactorNormal_eq_zero
        hmu alpha hw hsum heval hnormalZero
    simpa only [R, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hqReturnSmooth : ContDiffAt ℝ 2 (q ∘ R) w := by
    have hout : ContDiffAt ℝ 2 q (R w) := by
      rw [hreturn]
      exact hqSmooth
    exact hout.comp w hreturnSmooth
  have hFSmooth : ContDiffAt ℝ 2 F w := by
    simpa only [F, Function.comp_def] using hqReturnSmooth.sub hqSmooth
  have hchartSmooth : ContDiff ℝ ⊤ chart := by
    have hconst : ContDiff ℝ ⊤
        (fun _ : FiveNodeProbabilityTangent ↦ w) := contDiff_const
    have hsubtype : ContDiff ℝ ⊤
        (fun u : FiveNodeProbabilityTangent ↦ (u.1 : Fin 5 → ℝ)) :=
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.contDiff
    change ContDiff ℝ ⊤
      (fun u : FiveNodeProbabilityTangent ↦ w + u.1)
    exact hconst.add hsubtype
  have hchartZero : chart 0 = w := by
    simp [chart]
  have hchartTendsto : Tendsto chart (nhds 0) (nhds w) := by
    have hc : ContinuousAt chart 0 := hchartSmooth.continuous.continuousAt
    simpa only [hchartZero] using hc.tendsto
  have hnormalTSmooth : ContDiffAt ℝ 2 normalT 0 := by
    have houter : ContDiffAt ℝ 2 normal (chart 0) := by
      rw [hchartZero]
      exact hnormalSmooth
    exact houter.comp 0 (hchartSmooth.contDiffAt.of_le (by norm_num))
  have hfSmooth : ContDiffAt ℝ 2 f 0 := by
    have houter : ContDiffAt ℝ 2 F (chart 0) := by
      rw [hchartZero]
      exact hFSmooth
    exact houter.comp 0 (hchartSmooth.contDiffAt.of_le (by norm_num))
  have hnormalTZero : normalT 0 = 0 := by
    simp [normalT, hchartZero, normal, hnormalZero]
  have hnormalTDeriv : HasFDerivAt normalT
      ((fderiv ℝ normal w).comp
        (LinearMap.ker fiveNodeWeightSumLinear).subtypeL) 0 := by
    have houter : HasFDerivAt normal (fderiv ℝ normal w) (chart 0) := by
      rw [hchartZero]
      exact hnormalSmooth.differentiableAt (by norm_num) |>.hasFDerivAt
    change HasFDerivAt (normal ∘ chart) _ 0
    exact houter.comp 0 (hasFDerivAt_fiveNodeProbabilityAffineChart w 0)
  have hzNormalT : (fderiv ℝ normalT 0) z = 1 := by
    rw [hnormalTDeriv.fderiv]
    change (fderiv ℝ normal w) z.1 = 1
    simpa only [normal] using hzNormal
  have hpositive : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      ∀ i, 0 < chart u i := by
    exact hchartTendsto.eventually (Filter.eventually_all.mpr fun i ↦
      (continuousAt_apply i w).tendsto.eventually (eventually_gt_nhds (hw i)))
  have hevalNear : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      ∀ i, threeStepWeightEval mu (chart u) (mu i) ≠ 0 := by
    exact hchartTendsto.eventually (Filter.eventually_all.mpr fun i ↦
      (contDiffAt_threeStepWeightEval mu hdet (mu i)).continuousAt.tendsto.eventually
        (eventually_ne_nhds (heval i)))
  have hgapNear : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      alpha ≠ fiveNodeCurrentRecoveryPivot mu (chart u) := by
    have hsmooth : ContDiffAt ℝ ⊤
        (fun x ↦ alpha - fiveNodeCurrentRecoveryPivot mu x) w :=
      contDiffAt_const.sub
        (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne')
    have hne : alpha - fiveNodeCurrentRecoveryPivot mu w ≠ 0 :=
      sub_ne_zero.mpr hgap
    filter_upwards [hchartTendsto
      (hsmooth.continuousAt.eventually_ne hne)] with u hu
    exact sub_ne_zero.mp hu
  have hzero : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      normalT u = 0 → f u = 0 ∧ fderiv ℝ f u = 0 := by
    filter_upwards [hpositive, hevalNear, hgapNear] with u hupos hueval hugap huNormal
    let x : Fin 5 → ℝ := chart u
    have hxsum : ∑ i : Fin 5, x i = 1 := by
      have husum : ∑ i : Fin 5, u.1 i = 0 := by
        simpa [fiveNodeWeightSumLinear] using u.property
      dsimp only [x, chart, fiveNodeProbabilityAffineChart]
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, husum, add_zero]
    have hxnormal : normal x = 0 := by
      simpa only [normalT, Function.comp_apply, x] using huNormal
    obtain ⟨beta, hfixed⟩ :=
      fiveNode_exists_fixedProduct_of_currentFactorNormal_eq_zero
        hmu alpha hupos hxsum hueval (by simpa only [normal] using hxnormal)
    have hxH : 0 < threeStepWeightEnergy mu x :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hupos
    let vx := threeStepWeightMap mu x
    have hvx (i : Fin 5) : 0 < vx i :=
      threeStepWeightMap_pos (hupos i) (hueval i) hxH
    have hxJ : 0 < threeStepWeightEnergy mu vx :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hvx
    have hxdet : (finiteMomentGram 3 mu x).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu hupos
    have hxdetv : (finiteMomentGram 3 mu vx).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu hvx
    have hxreturn : R x = x := by
      simpa only [R, vx] using
        fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
          hxH.ne' hxJ.ne' hxsum hfixed
    have hFzero : F x = 0 := by
      simp [F, hxreturn]
    have hFderivZero : fderiv ℝ F x = 0 := by
      apply ContinuousLinearMap.ext
      intro dx
      simpa only [F, q, R, ContinuousLinearMap.zero_apply] using
        fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_fixedProduct
          (w := x) hmu alpha beta hupos hxsum hueval hfixed hugap (z := dx)
    have hxRSmooth : ContDiffAt ℝ 2 R x := by
      simpa only [R, vx] using
        (contDiffAt_threeStepWeightReturn mu
          hxdet hxH.ne' hxdetv hxJ.ne').of_le (by norm_num)
    have hxqSmooth : ContDiffAt ℝ 2 q x := by
      simpa only [q] using
        (contDiffAt_fiveNodeContinuedTransverseQ
          hmu hxdet hxH.ne' hxdetv hugap).of_le (by norm_num)
    have hxqReturnSmooth : ContDiffAt ℝ 2 (q ∘ R) x := by
      have hout : ContDiffAt ℝ 2 q (R x) := by
        rw [hxreturn]
        exact hxqSmooth
      exact hout.comp x hxRSmooth
    have hxFSmooth : ContDiffAt ℝ 2 F x := by
      simpa only [F, Function.comp_def] using hxqReturnSmooth.sub hxqSmooth
    have hchartAt : HasFDerivAt chart
        (LinearMap.ker fiveNodeWeightSumLinear).subtypeL u :=
      hasFDerivAt_fiveNodeProbabilityAffineChart w u
    have hfDerivZero : HasFDerivAt f
        (0 : FiveNodeProbabilityTangent →L[ℝ] ℝ) u := by
      have hcomp := hxFSmooth.differentiableAt (by norm_num) |>.hasFDerivAt.comp
        u hchartAt
      rw [hFderivZero] at hcomp
      simpa only [f, F, chart, ContinuousLinearMap.zero_comp] using hcomp
    refine ⟨?_, hfDerivZero.fderiv⟩
    simpa only [f, Function.comp_apply, x] using hFzero
  have hnonpos := eventually_nonpos_of_scalar_submersion_sq_factor
    hnormalTSmooth hnormalTZero hzNormalT hfSmooth hzero
      (by simpa [f, F, q, R, chart, Function.comp_def] using hcoefficientNeg)
  filter_upwards [hnonpos] with u hu
  exact sub_nonpos.mp (by
    simpa [f, F, q, R, chart, Function.comp_def] using hu)

/-! ## Exact collision-safe square division -/

/-- Once a smooth function and its full first jet vanish on the zero sheet
of a scalar submersion, its normalized transverse quadratic coefficient is
intrinsic: it is independent of the chosen normalized direction.  This is
the Hessian-rank-one bridge used to replace an inaccessible pure normal by
any accessible affine normal at a common root. -/
theorem secondOrderHadamardCoefficient_eq_of_scalar_submersion
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {normal f : E → ℝ} {x₀ v u : E}
    (hnormal : ContDiffAt ℝ 2 normal x₀)
    (hnormal0 : normal x₀ = 0)
    (hv : fderiv ℝ normal x₀ v = 1)
    (hu : fderiv ℝ normal x₀ u = 1)
    (hf : ContDiffAt ℝ 2 f x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      normal x = 0 → f x = 0 ∧ fderiv ℝ f x = 0) :
    secondOrderHadamardCoefficient f x₀ v 0 =
      secondOrderHadamardCoefficient f x₀ u 0 := by
  obtain ⟨q, hq, hfactor⟩ :=
    exists_continuousAt_sq_factor_of_scalar_submersion
      hnormal hnormal0 hv hf hzero
  have hbase : f x₀ = 0 ∧ fderiv ℝ f x₀ = 0 :=
    hzero.self_of_nhds hnormal0
  have hvf : fderiv ℝ f x₀ v = 0 := by
    rw [hbase.2]
    simp
  have huf : fderiv ℝ f x₀ u = 0 := by
    rw [hbase.2]
    simp
  have hqv : q x₀ = secondOrderHadamardCoefficient f x₀ v 0 :=
    sq_factor_coefficient_at_base hnormal hnormal0 hv hf hbase.1 hvf
      hq hfactor
  have hqu : q x₀ = secondOrderHadamardCoefficient f x₀ u 0 :=
    sq_factor_coefficient_at_base hnormal hnormal0 hu hf hbase.1 huf
      hq hfactor
  exact hqv.symm.trans hqu

/-- At zero amplitude the explicit scalar Hadamard coefficient is exactly
one half of the repeated second Fréchet derivative. -/
theorem secondOrderHadamardCoefficient_zero_real
    (f : ℝ → ℝ) :
    secondOrderHadamardCoefficient f 0 1 0 =
      (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 f 0 (fun _ ↦ (1 : ℝ)) := by
  unfold secondOrderHadamardCoefficient
  simp only [smul_eq_mul, zero_mul, mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const]
  have hint : (∫ x : ℝ in 0..1, (1 - x)) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x - x ^ 2 / 2)]
    · norm_num
    · intro x hx
      convert (hasDerivAt_id' (x := x)).sub
        ((hasDerivAt_pow 2 x).div_const 2) using 1
      norm_num <;> ring
    · exact (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [hint]
  ring

theorem secondOrderHadamardCoefficient_zero_real_eq_half_iteratedDeriv
    (f : ℝ → ℝ) :
    secondOrderHadamardCoefficient f 0 1 0 =
      (2 : ℝ)⁻¹ * iteratedDeriv 2 f 0 := by
  rw [secondOrderHadamardCoefficient_zero_real,
    iteratedDeriv_eq_iteratedFDeriv]

/-- At zero amplitude, the Hadamard coefficient on an arbitrary real normed
space is one half of the repeated Fréchet derivative in its distinguished
direction.  No regularity hypothesis is needed because the defining segment
has collapsed to the base point. -/
theorem secondOrderHadamardCoefficient_zero_eq_half_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x e : E) :
    secondOrderHadamardCoefficient f x e 0 =
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f x (fun _ ↦ e) := by
  unfold secondOrderHadamardCoefficient
  simp only [zero_smul, smul_zero, add_zero]
  rw [intervalIntegral.integral_smul_const]
  have hint : (∫ t : ℝ in 0..1, (1 - t)) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t - t ^ 2 / 2)]
    · norm_num
    · intro t ht
      convert (hasDerivAt_id' (x := t)).sub
        ((hasDerivAt_pow 2 t).div_const 2) using 1
      norm_num <;> ring
    · exact (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [hint]
  norm_num

/-- Restricting a `C²` germ along a continuous linear map transports its
zero-amplitude Hadamard coefficient to the image direction. -/
theorem secondOrderHadamardCoefficient_comp_continuousLinearMap_zero
    {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → ℝ} (L : Z →L[ℝ] E)
    (hf : ContDiffAt ℝ 2 f 0) (v : Z) :
    secondOrderHadamardCoefficient (fun z ↦ f (L z)) 0 v 0 =
      secondOrderHadamardCoefficient f 0 (L v) 0 := by
  rw [secondOrderHadamardCoefficient_zero_eq_half_iteratedFDeriv,
    secondOrderHadamardCoefficient_zero_eq_half_iteratedFDeriv]
  exact half_iteratedFDeriv_two_comp_continuousLinearMap_zero L hf v

/-! ## Smooth direct five-node factor coordinates -/

/-- The two coefficients of the collision-safe affine factor normal are
smooth on the ordinary five-node regular chart.  This avoids passing to a
virtual sixth spectrum, and therefore remains available when the completion
root is one of the retained nodes. -/
theorem contDiffAt_fiveNodeContinuedFactorNormalPolynomial_coeff
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (j : Fin 2) :
    ContDiffAt ℝ ⊤
      (fun x ↦
        (fiveNodeContinuedFactorNormalPolynomial mu alpha x).coeff
          (j : ℕ)) w := by
  let U : (Fin 5 → ℝ) → ℝ[X] :=
    fiveNodeContinuedFactorNormalPolynomial mu alpha
  let B : (Fin 5 → ℝ) → ℝ := fun x ↦
    (fiveNodeVirtualCubicProductDefect mu alpha x).coeff 5
  let A : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
  have hB : ContDiffAt ℝ ⊤ B w := by
    simpa only [B] using
      contDiffAt_fiveNodeVirtualCubicProductDefect_coeff_five
        alpha hdet henergy hdetNext
  have hA : ContDiffAt ℝ ⊤ A w := by
    simpa only [A] using
      contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
        hmu alpha hdet henergy hdetNext
  fin_cases j
  · have heq : (fun x ↦ (U x).coeff 0) =
        fun x ↦ A x - alpha * B x := by
      funext x
      have heval :=
        fiveNodeContinuedFactorNormalPolynomial_eval_missingRoot
          mu alpha x
      dsimp only [U, A, B]
      rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect] at heval ⊢
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul,
        Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num at heval ⊢
      linarith
    rw [heq]
    exact hA.sub (contDiffAt_const.mul hB)
  · have heq : (fun x ↦ (U x).coeff 1) = B := by
      funext x
      dsimp only [U, B]
      rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
      simp
    rw [heq]
    exact hB

/-- The lower coefficients of the labelled continued recovery quadratic
remain smooth through endpoint and common-root collisions. -/
theorem contDiffAt_fiveNodeContinuedRecoveryQuadratic_coeff
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (j : Fin 2) :
    ContDiffAt ℝ ⊤
      (fun x ↦ ((Polynomial.X - Polynomial.C alpha) *
        (Polynomial.X -
          Polynomial.C (fiveNodeCurrentRecoveryPivot mu x))).coeff
            (j : ℕ)) w := by
  have hpivot :=
    contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet henergy
  fin_cases j
  · have heq :
        (fun x : Fin 5 → ℝ ↦ ((Polynomial.X - Polynomial.C alpha) *
          (Polynomial.X -
            Polynomial.C (fiveNodeCurrentRecoveryPivot mu x))).coeff 0) =
        fun x ↦ alpha * fiveNodeCurrentRecoveryPivot mu x := by
      funext x
      norm_num [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ]
    rw [heq]
    exact contDiffAt_const.mul hpivot
  · have heq :
        (fun x : Fin 5 → ℝ ↦ ((Polynomial.X - Polynomial.C alpha) *
          (Polynomial.X -
            Polynomial.C (fiveNodeCurrentRecoveryPivot mu x))).coeff 1) =
        fun x ↦ -(alpha + fiveNodeCurrentRecoveryPivot mu x) := by
      funext x
      norm_num [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ]
      ring
    rw [heq]
    exact (contDiffAt_const.add hpivot).neg

/-- Collision-safe base coordinates of a positive five-node fixed pair.
Both labelled recovery quadratics agree, both continued affine normals
vanish, and the intermediate energy equals the incoming energy. -/
theorem fiveNode_continued_fixedSheet_base_coordinates
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    let v := threeStepWeightMap mu w
    threeStepWeightEnergy mu v = threeStepWeightEnergy mu w ∧
      threeStepWeightReturn mu w = w ∧
      fiveNodeCurrentRecoveryPivot mu v =
        fiveNodeCurrentRecoveryPivot mu w ∧
      fiveNodeContinuedFactorNormalPolynomial mu alpha w = 0 ∧
      fiveNodeContinuedFactorNormalPolynomial mu alpha v = 0 := by
  dsimp only
  let v := threeStepWeightMap mu w
  let H := threeStepWeightEnergy mu w
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul], zero_add] at hnode
    rw [threeStepWeightPolynomial_eval, hi, zero_mul] at hnode
    exact hH.ne' (by simpa [H] using hnode.symm)
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) (by simpa [H] using hH)
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have henergy : threeStepWeightEnergy mu v = H := by
    simpa [H, v] using
      fiveNode_threeStepWeightEnergy_map_eq_of_regular_fixedSheet
        hH.ne' hsum hfixed
  have hreturn : threeStepWeightReturn mu w = w := by
    exact fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
      hH.ne' hJ.ne' hsum hfixed
  have hcurrent :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0 := by
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
      fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hmoment : fiveNodeMomentNormal mu w (fiveNodePivot mu w) = 0 :=
    (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
      hmu alpha hw heval).1 hcurrent
  have hpivot : fiveNodeCurrentRecoveryPivot mu v =
      fiveNodeCurrentRecoveryPivot mu w := by
    calc
      fiveNodeCurrentRecoveryPivot mu v = fiveNodePivot mu v :=
        fiveNodeCurrentRecoveryPivot_eq_pivot hmu hv
      _ = fiveNodePivot mu w + fiveNodePivotDisplacement mu w :=
        fiveNodePivot_threeStepWeightMap hmu hw heval
      _ = fiveNodePivot mu w := by
        simp [fiveNodePivotDisplacement, hmoment]
      _ = fiveNodeCurrentRecoveryPivot mu w :=
        (fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw).symm
  have hUw : fiveNodeContinuedFactorNormalPolynomial mu alpha w = 0 := by
    rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
    unfold fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hfixedv :
      threeStepWeightPolynomial mu v *
          threeStepWeightPolynomial mu (threeStepWeightMap mu v) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu v) := by
    rw [show threeStepWeightMap mu v = w by
      simpa [v, threeStepWeightReturn] using hreturn, henergy]
    simpa [v, mul_comm] using hfixed
  have hUv : fiveNodeContinuedFactorNormalPolynomial mu alpha v = 0 := by
    rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
    unfold fiveNodeVirtualCubicProductDefect
    rw [hfixedv]
    simp
  exact ⟨by simpa [H] using henergy, hreturn, hpivot, hUw, hUv⟩

/-! ## Probability-tangent energy transport on five nodes -/

/-- Product mean for the five-node canonical cubics.  Only regularity of
the current moment system is used. -/
theorem fiveNode_weightProduct_mean_of_regular
    {mu w : Fin 5 → ℝ}
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0) :
    ∑ i : Fin 5, w i *
        threeStepWeightEval mu w (mu i) *
        threeStepWeightEval mu (threeStepWeightMap mu w) (mu i) =
      threeStepWeightEnergy mu w := by
  let a := generalMonicCoefficients 3 mu w
  let b := generalMonicCoefficients 3 mu (threeStepWeightMap mu w)
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3 a (mu i) *
        mu i ^ (j : ℕ) = 0 := by
    intro j
    exact generalMonicCoefficients_orthogonal 3 mu w hdet j
  have hcross : ∑ i : Fin 5,
      w i * generalMonicEval 3 a (mu i) *
        lowerPolynomialEval (b - a) (mu i) = 0 :=
    generalMonic_orthogonal_lowerPolynomial horth (b - a)
  unfold threeStepWeightEnergy cubicMonicEnergy
  calc
    (∑ i : Fin 5, w i *
        threeStepWeightEval mu w (mu i) *
        threeStepWeightEval mu (threeStepWeightMap mu w) (mu i)) =
      (∑ i : Fin 5, w i * generalMonicEval 3 a (mu i) ^ 2) +
        ∑ i : Fin 5, w i * generalMonicEval 3 a (mu i) *
          lowerPolynomialEval (b - a) (mu i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hd := generalMonicEval_sub b a (mu i)
      change generalMonicEval 3 b (mu i) -
          generalMonicEval 3 a (mu i) =
        lowerPolynomialEval (b - a) (mu i) at hd
      simp only [threeStepWeightEval, a, b]
      rw [← hd]
      ring
    _ = ∑ i : Fin 5, w i * generalMonicEval 3 a (mu i) ^ 2 := by
      rw [hcross, add_zero]

/-- Squared product moment for five nodes. -/
theorem fiveNode_weightProduct_secondMoment
    {mu w : Fin 5 → ℝ}
    (henergy : threeStepWeightEnergy mu w ≠ 0) :
    ∑ i : Fin 5, w i *
        (threeStepWeightEval mu w (mu i) *
          threeStepWeightEval mu (threeStepWeightMap mu w) (mu i)) ^ 2 =
      threeStepWeightEnergy mu w *
        threeStepWeightEnergy mu (threeStepWeightMap mu w) := by
  rw [show threeStepWeightEnergy mu (threeStepWeightMap mu w) =
      ∑ i : Fin 5, threeStepWeightMap mu w i *
        threeStepWeightEval mu (threeStepWeightMap mu w) (mu i) ^ 2 by
    rfl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show threeStepWeightMap mu w i =
      w i * threeStepWeightEval mu w (mu i) ^ 2 /
        threeStepWeightEnergy mu w by rfl]
  field_simp [henergy]

/-- Energy monotonicity on a regular nonnegative five-node probability
chart. -/
theorem fiveNode_threeStepWeightEnergy_le_next_of_nonnegative_regular
    {mu w : Fin 5 → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy mu w)
    (hJpos : 0 < threeStepWeightEnergy mu (threeStepWeightMap mu w)) :
    threeStepWeightEnergy mu w ≤
      threeStepWeightEnergy mu (threeStepWeightMap mu w) := by
  let H := threeStepWeightEnergy mu w
  let J := threeStepWeightEnergy mu (threeStepWeightMap mu w)
  let q : Fin 5 → ℝ := fun i ↦
    threeStepWeightEval mu w (mu i) *
      threeStepWeightEval mu (threeStepWeightMap mu w) (mu i)
  have hmean : ∑ i : Fin 5, w i * q i = H := by
    simpa [q, H, mul_assoc] using fiveNode_weightProduct_mean_of_regular hdet
  have hsecond : ∑ i : Fin 5, w i * q i ^ 2 = H * J := by
    simpa [q, H, J] using
      fiveNode_weightProduct_secondMoment (mu := mu) (w := w) hHpos.ne'
  have hvariance : ∑ i : Fin 5, w i * (q i - J) ^ 2 =
      J * (J - H) := by
    rw [weighted_centered_sq_sum, hsecond, hmean, hsum]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin 5, w i * (q i - J) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (sq_nonneg _)
  rw [hvariance] at hnonneg
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hJpos).mp hnonneg)

/-- The derivative of a regular normalized five-node update has total mass
zero. -/
theorem fiveNode_threeStepWeightMap_fderiv_sum_zero_of_regular
    {mu w z : Fin 5 → ℝ}
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0) :
    ∑ i : Fin 5, (fderiv ℝ (threeStepWeightMap mu) w z) i = 0 := by
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hlineTendsto : Tendsto line (nhds 0) (nhds w) := by
    simpa [line] using hline.continuousAt.tendsto
  have hregular : ∀ᶠ s in nhds (0 : ℝ),
      threeStepWeightEnergy mu (line s) ≠ 0 := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy mu hdet).continuousAt.tendsto.comp
        hlineTendsto
    exact ht.eventually (eventually_ne_nhds henergy)
  have hmapdiff : DifferentiableAt ℝ (threeStepWeightMap mu) w :=
    (contDiffAt_threeStepWeightMap mu hdet henergy).differentiableAt (by simp)
  have hterm (i : Fin 5) : HasDerivAt
      (fun s ↦ threeStepWeightMap mu (line s) i)
      ((fderiv ℝ (threeStepWeightMap mu) w z) i) 0 := by
    have hscalar : DifferentiableAt ℝ
        (fun v ↦ threeStepWeightMap mu v i) w := by
      change DifferentiableAt ℝ
        ((fun v : Fin 5 → ℝ ↦ v i) ∘ threeStepWeightMap mu) w
      exact (differentiableAt_apply i _).comp w hmapdiff
    have hraw := hscalar.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
    have happly :
        (fderiv ℝ (fun v ↦ threeStepWeightMap mu v i) w) z =
          (fderiv ℝ (threeStepWeightMap mu) w z) i := by
      have happ := congrArg (fun L ↦ L z) (fderiv_apply hmapdiff i)
      simpa using happ
    change HasDerivAt
      ((fun v ↦ threeStepWeightMap mu v i) ∘ line)
        ((fderiv ℝ (threeStepWeightMap mu) w z) i) 0
    rw [← happly]
    exact hraw
  have hsumDeriv := HasDerivAt.sum
    (u := (Finset.univ : Finset (Fin 5))) (fun i _ ↦ hterm i)
  have heq :
      (∑ i : Fin 5, fun s ↦ threeStepWeightMap mu (line s) i) =ᶠ[nhds 0]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [hregular] with s hs
    simpa only [Finset.sum_apply] using threeStepWeightMap_sum hs
  have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) 1
  exact hsumDeriv.unique (hconst.congr_of_eventuallyEq heq)

/-- At a positive five-node probability point where the two consecutive
energies agree, their first variations agree in every probability tangent.
The proof is the energy-monotonicity local-minimum argument and does not use
root separation. -/
theorem fiveNode_energyVariation_step_eq_of_positive_probability
    {mu w z : Fin 5 → ℝ}
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzsum : ∑ i : Fin 5, z i = 0)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy mu w)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy mu (threeStepWeightMap mu w))
    (henergyEq : threeStepWeightEnergy mu (threeStepWeightMap mu w) =
      threeStepWeightEnergy mu w) :
    (fderiv ℝ
        (fun v ↦ threeStepWeightEnergy mu (threeStepWeightMap mu v)) w) z =
      (fderiv ℝ (threeStepWeightEnergy mu) w) z := by
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let g : ℝ → ℝ := fun s ↦
    threeStepWeightEnergy mu (threeStepWeightMap mu (line s)) -
      threeStepWeightEnergy mu (line s)
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hlineTendsto : Tendsto line (nhds 0) (nhds w) := by
    simpa [line] using hline.continuousAt.tendsto
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap mu) w :=
    contDiffAt_threeStepWeightMap mu hdet hHpos.ne'
  have hmapTendsto : Tendsto
      (fun s ↦ threeStepWeightMap mu (line s)) (nhds 0)
      (nhds (threeStepWeightMap mu w)) :=
    hmap.continuousAt.tendsto.comp hlineTendsto
  have hcurrentDiff : DifferentiableAt ℝ (threeStepWeightEnergy mu) w :=
    (contDiffAt_threeStepWeightEnergy mu hdet).differentiableAt (by simp)
  have hnextOuter : DifferentiableAt ℝ (threeStepWeightEnergy mu)
      (threeStepWeightMap mu w) :=
    (contDiffAt_threeStepWeightEnergy mu hdetNext).differentiableAt (by simp)
  have hnextDiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy mu (threeStepWeightMap mu v)) w := by
    change DifferentiableAt ℝ
      ((threeStepWeightEnergy mu) ∘ threeStepWeightMap mu) w
    exact hnextOuter.comp w (hmap.differentiableAt (by norm_num))
  have hgderiv : HasDerivAt g
      ((fderiv ℝ
          (fun v ↦ threeStepWeightEnergy mu (threeStepWeightMap mu v)) w) z -
        (fderiv ℝ (threeStepWeightEnergy mu) w) z) 0 := by
    have hn := hnextDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
    have hc := hcurrentDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
    change HasDerivAt
      (((fun v ↦ threeStepWeightEnergy mu (threeStepWeightMap mu v)) ∘
          line) - (threeStepWeightEnergy mu ∘ line)) _ 0
    exact hn.sub hc
  have hlineSum (s : ℝ) : ∑ i : Fin 5, line s i = 1 := by
    simp only [line, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.sum_const_zero]
    rw [← Finset.mul_sum, hsum, hzsum]
    ring
  have hpositive : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < line s i := by
    apply Filter.eventually_all.mpr
    intro i
    have ht : Tendsto (fun s ↦ line s i) (nhds 0) (nhds (w i)) := by
      change Tendsto (fun s : ℝ ↦ w i + s * z i)
        (nhds 0) (nhds (w i))
      have hc : ContinuousAt (fun s : ℝ ↦ w i + s * z i) 0 := by
        fun_prop
      simpa using hc.tendsto
    exact ht.eventually (eventually_gt_nhds (hw i))
  have hdetLine : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 mu (line s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 mu).continuous.continuousAt.tendsto.comp
        hlineTendsto
    exact ht.eventually (eventually_ne_nhds hdet)
  have hHposLine : ∀ᶠ s in nhds (0 : ℝ),
      0 < threeStepWeightEnergy mu (line s) := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy mu hdet).continuousAt.tendsto.comp
        hlineTendsto
    exact ht.eventually (Ioi_mem_nhds hHpos)
  have hJposLine : ∀ᶠ s in nhds (0 : ℝ),
      0 < threeStepWeightEnergy mu (threeStepWeightMap mu (line s)) := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy mu hdetNext).continuousAt.tendsto.comp
        hmapTendsto
    exact ht.eventually (Ioi_mem_nhds hJpos)
  have hnonneg : ∀ᶠ s in nhds 0, 0 ≤ g s := by
    filter_upwards [hpositive, hdetLine, hHposLine, hJposLine] with
      s hs hd hHp hJp
    exact sub_nonneg.mpr
      (fiveNode_threeStepWeightEnergy_le_next_of_nonnegative_regular
        (fun i ↦ (hs i).le) (hlineSum s) hd hHp hJp)
  have hgzero : g 0 = 0 := by
    simp [g, line, henergyEq]
  have hlocal : IsLocalMin g 0 := by
    show (fun _ ↦ g 0) ≤ᶠ[nhds 0] g
    filter_upwards [hnonneg] with s hs
    simpa [hgzero] using hs
  have hzero := hlocal.hasDerivAt_eq_zero hgderiv
  linarith

/-! ## First jets of direct polynomial curves -/

/-- Successive five-node canonical squared-weight phases.  This direct
orbit is used only, where retaining all four local phases
avoids any virtual-node separation hypothesis. -/
def fiveNodeCanonicalWeightOrbit
    (mu w : Fin 5 → ℝ) : ℕ → Fin 5 → ℝ
  | 0 => w
  | n + 1 => threeStepWeightMap mu
      (fiveNodeCanonicalWeightOrbit mu w n)

@[simp]
theorem fiveNodeCanonicalWeightOrbit_zero (mu w : Fin 5 → ℝ) :
    fiveNodeCanonicalWeightOrbit mu w 0 = w := rfl

@[simp]
theorem fiveNodeCanonicalWeightOrbit_succ
    (mu w : Fin 5 → ℝ) (n : ℕ) :
    fiveNodeCanonicalWeightOrbit mu w (n + 1) =
      threeStepWeightMap mu (fiveNodeCanonicalWeightOrbit mu w n) := rfl

/-- Coefficient package for the first derivative of a monic cubic curve. -/
def fiveNodeCubicFirstJet (A : ℝ → ℝ[X]) : ℝ[X] :=
  Polynomial.C (deriv (fun s ↦ (A s).coeff 2) 0) * Polynomial.X ^ 2 +
    Polynomial.C (deriv (fun s ↦ (A s).coeff 1) 0) * Polynomial.X +
    Polynomial.C (deriv (fun s ↦ (A s).coeff 0) 0)

/-- Coefficient package for the first derivative of a monic quadratic
curve. -/
def fiveNodeQuadraticFirstJet (K : ℝ → ℝ[X]) : ℝ[X] :=
  Polynomial.C (deriv (fun s ↦ (K s).coeff 1) 0) * Polynomial.X +
    Polynomial.C (deriv (fun s ↦ (K s).coeff 0) 0)

/-- Coefficient package for the first derivative of an affine polynomial
curve. -/
def fiveNodeAffineFirstJet (U : ℝ → ℝ[X]) : ℝ[X] :=
  Polynomial.C (deriv (fun s ↦ (U s).coeff 1) 0) * Polynomial.X +
    Polynomial.C (deriv (fun s ↦ (U s).coeff 0) 0)

theorem fiveNodeCubicFirstJet_natDegree_le_two (A : ℝ → ℝ[X]) :
    (fiveNodeCubicFirstJet A).natDegree ≤ 2 := by
  exact Polynomial.natDegree_quadratic_le

theorem fiveNodeQuadraticFirstJet_natDegree_le_one (K : ℝ → ℝ[X]) :
    (fiveNodeQuadraticFirstJet K).natDegree ≤ 1 := by
  exact Polynomial.natDegree_linear_le

theorem fiveNodeAffineFirstJet_natDegree_le_one (U : ℝ → ℝ[X]) :
    (fiveNodeAffineFirstJet U).natDegree ≤ 1 := by
  exact Polynomial.natDegree_linear_le

/-- The linear coefficient jet of a labelled recovery quadratic is the
first jet of the corresponding labelled root gap. -/
theorem fiveNodeQuadraticFirstJet_recoveryGap
    (alpha : ℝ) {theta : ℝ → ℝ}
    (htheta : DifferentiableAt ℝ theta 0) :
    (fiveNodeQuadraticFirstJet (fun s ↦
      (Polynomial.X - Polynomial.C alpha) *
        (Polynomial.X - Polynomial.C (theta s)))).coeff 1 =
      deriv (fun s ↦ alpha - theta s) 0 := by
  have hcoeff : (fun s ↦
      (((Polynomial.X - Polynomial.C alpha) *
        (Polynomial.X - Polynomial.C (theta s))).coeff 1)) =
      fun s ↦ -(alpha + theta s) := by
    funext s
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    ring
  rw [fiveNodeQuadraticFirstJet]
  rw [hcoeff]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

private theorem fiveNodeAffineFirstJet_eval_aux
    {U : ℝ → ℝ[X]}
    (haffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun s ↦ (U s).coeff (j : ℕ)) 0)
    (t : ℝ) :
    deriv (fun s ↦ (U s).eval t) 0 =
      (fiveNodeAffineFirstJet U).eval t := by
  have h0 : HasDerivAt (fun s ↦ (U s).coeff 0)
      (deriv (fun s ↦ (U s).coeff 0) 0) 0 := by
    simpa using (hdiff (0 : Fin 2)).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ (U s).coeff 1)
      (deriv (fun s ↦ (U s).coeff 1) 0) 0 := by
    simpa using (hdiff (1 : Fin 2)).hasDerivAt
  have hexplicit : HasDerivAt
      (fun s ↦ (U s).coeff 1 * t + (U s).coeff 0)
      (deriv (fun s ↦ (U s).coeff 1) 0 * t +
        deriv (fun s ↦ (U s).coeff 0) 0) 0 :=
    (h1.mul_const t).add h0
  have heq : (fun s ↦ (U s).eval t) =ᶠ[nhds 0]
      (fun s ↦ (U s).coeff 1 * t + (U s).coeff 0) := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs t
  rw [(hexplicit.congr_of_eventuallyEq heq).deriv]
  simp [fiveNodeAffineFirstJet]

/-- At a fixed-sheet point where the continued affine normal vanishes, its
current-root first jet is exactly the ambient current-normal differential.
The moving evaluation point contributes no first-order term because the
whole affine polynomial is zero at the base. -/
theorem fiveNodeAffineFirstJet_eval_currentPivot_eq_fderiv_currentNormal
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu) (alpha : ℝ)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (hUzero : fiveNodeContinuedFactorNormalPolynomial mu alpha w = 0) :
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
    let U : ℝ → Polynomial ℝ := fun s ↦
      fiveNodeContinuedFactorNormalPolynomial mu alpha (line s)
    (fiveNodeAffineFirstJet U).eval
        (fiveNodeCurrentRecoveryPivot mu w) =
      (fderiv ℝ
        (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z := by
  dsimp only
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let U : ℝ → Polynomial ℝ := fun s ↦
    fiveNodeContinuedFactorNormalPolynomial mu alpha (line s)
  let theta : ℝ → ℝ := fun s ↦
    fiveNodeCurrentRecoveryPivot mu (line s)
  let theta₀ := fiveNodeCurrentRecoveryPivot mu w
  let normal := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hlineZero : line 0 = w := by
    funext i
    simp [line]
  have hlineSmooth : ContDiffAt ℝ ⊤ line 0 := by
    rw [contDiffAt_pi]
    intro i
    dsimp [line]
    fun_prop
  have hUaffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1 :=
    Filter.Eventually.of_forall fun s ↦ by
      dsimp only [U]
      rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
      exact Polynomial.natDegree_linear_le
  have hUcoeff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U s).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_fiveNodeContinuedFactorNormalPolynomial_coeff
      hmu alpha hdet henergy hdetNext j
    have hout' : ContDiffAt ℝ ⊤
        (fun x ↦
          (fiveNodeContinuedFactorNormalPolynomial mu alpha x).coeff
            (j : ℕ)) (line 0) := by
      rw [hlineZero]
      exact hout
    change ContDiffAt ℝ 2
      ((fun x ↦
        (fiveNodeContinuedFactorNormalPolynomial mu alpha x).coeff
          (j : ℕ)) ∘ line) 0
    exact (hout'.comp 0 hlineSmooth).of_le (by norm_num)
  have hthetaSmooth : ContDiffAt ℝ 2 theta 0 := by
    have hout := contDiffAt_fiveNodeCurrentRecoveryPivot
      (lam := mu) hmu hdet henergy
    have hout' : ContDiffAt ℝ ⊤
        (fiveNodeCurrentRecoveryPivot mu) (line 0) := by
      rw [hlineZero]
      exact hout
    change ContDiffAt ℝ 2
      ((fiveNodeCurrentRecoveryPivot mu) ∘ line) 0
    exact (hout'.comp 0 hlineSmooth).of_le (by norm_num)
  have hthetaZero : theta 0 = theta₀ := by
    simp [theta, theta₀, line]
  have hUZeroCurve : U 0 = 0 := by
    simpa [U, hlineZero] using hUzero
  have hcoeffOneZero : (U 0).coeff 1 = 0 := by
    rw [hUZeroCurve]
    simp
  have hfixedSmooth : ContDiffAt ℝ 2
      (fun s ↦ (U s).eval theta₀) 0 :=
    contDiffAt_affinePolynomialCurve_eval hUaffine hUcoeff theta₀
  have hfixedDeriv : deriv (fun s ↦ (U s).eval theta₀) 0 =
      (fiveNodeAffineFirstJet U).eval theta₀ :=
    fiveNodeAffineFirstJet_eval_aux hUaffine
      (fun j ↦ (hUcoeff j).differentiableAt (by norm_num)) theta₀
  have hfixedHas : HasDerivAt (fun s ↦ (U s).eval theta₀)
      ((fiveNodeAffineFirstJet U).eval theta₀) 0 := by
    rw [← hfixedDeriv]
    exact hfixedSmooth.differentiableAt (by norm_num) |>.hasDerivAt
  have hcoeffOneHas :=
    (hUcoeff (1 : Fin 2)).differentiableAt (by norm_num) |>.hasDerivAt
  have hthetaGapHas : HasDerivAt (fun s ↦ theta s - theta₀)
      (deriv theta 0) 0 := by
    convert (hthetaSmooth.differentiableAt (by norm_num) |>.hasDerivAt).sub_const
      theta₀ using 1
  have hcorrection : HasDerivAt
      (fun s ↦ (U s).coeff 1 * (theta s - theta₀)) 0 0 := by
    change HasDerivAt
      ((fun s ↦ (U s).coeff 1) * (fun s ↦ theta s - theta₀)) 0 0
    have hprod := hcoeffOneHas.mul hthetaGapHas
    have hcoeffOneZero' : (U 0).coeff ((1 : Fin 2) : ℕ) = 0 := by
      simpa using hcoeffOneZero
    rw [hthetaZero, hcoeffOneZero'] at hprod
    simpa using hprod
  have hevalMove (s : ℝ) :
      (U s).eval (theta s) =
        (U s).eval theta₀ + (U s).coeff 1 * (theta s - theta₀) := by
    have hdeg : (U s).natDegree ≤ 1 := by
      dsimp only [U]
      rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
      exact Polynomial.natDegree_linear_le
    rw [affinePolynomial_eval_eq_coefficients hdeg,
      affinePolynomial_eval_eq_coefficients hdeg]
    ring
  have hmovingHas : HasDerivAt (fun s ↦ (U s).eval (theta s))
      ((fiveNodeAffineFirstJet U).eval theta₀) 0 := by
    have hadd := hfixedHas.add hcorrection
    have heq : (fun s ↦ (U s).eval (theta s)) =ᶠ[nhds 0]
        (fun s ↦ (U s).eval theta₀ +
          (U s).coeff 1 * (theta s - theta₀)) :=
      Filter.Eventually.of_forall hevalMove
    simpa only [add_zero] using hadd.congr_of_eventuallyEq heq
  have hnormalSmooth : DifferentiableAt ℝ normal w :=
    (contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot
      alpha hdet henergy hdetNext).differentiableAt (by simp)
  have hnormalLine : HasDerivAt (fun s ↦ normal (line s))
      ((fderiv ℝ normal w) z) 0 :=
    hnormalSmooth.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  have heqNormal : (fun s ↦ normal (line s)) =
      fun s ↦ (U s).eval (theta s) := by
    funext s
    exact (fiveNodeContinuedFactorNormalPolynomial_eval_currentPivot
      mu alpha (line s)).symm
  rw [heqNormal] at hnormalLine
  exact hmovingHas.unique hnormalLine

theorem fiveNodeCubicFirstJet_eval
    {A : ℝ → ℝ[X]}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A s) 3)
    (hdiff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun s ↦ (A s).coeff (j : ℕ)) 0)
    (t : ℝ) :
    deriv (fun s ↦ (A s).eval t) 0 =
      (fiveNodeCubicFirstJet A).eval t := by
  have h0 : HasDerivAt (fun s ↦ (A s).coeff 0)
      (deriv (fun s ↦ (A s).coeff 0) 0) 0 := by
    simpa using (hdiff (0 : Fin 3)).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ (A s).coeff 1)
      (deriv (fun s ↦ (A s).coeff 1) 0) 0 := by
    simpa using (hdiff (1 : Fin 3)).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ (A s).coeff 2)
      (deriv (fun s ↦ (A s).coeff 2) 0) 0 := by
    simpa using (hdiff (2 : Fin 3)).hasDerivAt
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 3 + (A s).coeff 2 * t ^ 2 +
        (A s).coeff 1 * t + (A s).coeff 0)
      (deriv (fun s ↦ (A s).coeff 2) 0 * t ^ 2 +
        deriv (fun s ↦ (A s).coeff 1) 0 * t +
        deriv (fun s ↦ (A s).coeff 0) 0) 0 := by
    convert (((hasDerivAt_const (x := (0 : ℝ)) (t ^ 3)).add
      (h2.mul_const (t ^ 2))).add (h1.mul_const t)).add h0 using 1 <;>
        first | subsingleton | rfl | ring
  have heq : (fun s ↦ (A s).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 3 + (A s).coeff 2 * t ^ 2 +
        (A s).coeff 1 * t + (A s).coeff 0) := by
    filter_upwards [hmono] with s hs
    exact monicCubic_eval_eq_coefficients hs t
  rw [(hexplicit.congr_of_eventuallyEq heq).deriv]
  simp [fiveNodeCubicFirstJet]

theorem fiveNodeQuadraticFirstJet_eval
    {K : ℝ → ℝ[X]}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K s) 2)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun s ↦ (K s).coeff (j : ℕ)) 0)
    (t : ℝ) :
    deriv (fun s ↦ (K s).eval t) 0 =
      (fiveNodeQuadraticFirstJet K).eval t := by
  have h0 : HasDerivAt (fun s ↦ (K s).coeff 0)
      (deriv (fun s ↦ (K s).coeff 0) 0) 0 := by
    simpa using (hdiff (0 : Fin 2)).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ (K s).coeff 1)
      (deriv (fun s ↦ (K s).coeff 1) 0) 0 := by
    simpa using (hdiff (1 : Fin 2)).hasDerivAt
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 2 + (K s).coeff 1 * t + (K s).coeff 0)
      (deriv (fun s ↦ (K s).coeff 1) 0 * t +
        deriv (fun s ↦ (K s).coeff 0) 0) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (t ^ 2)).add
      (h1.mul_const t)).add h0 using 1 <;>
        first | subsingleton | rfl | ring
  have heq : (fun s ↦ (K s).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 2 + (K s).coeff 1 * t + (K s).coeff 0) := by
    filter_upwards [hmono] with s hs
    exact monicQuadratic_eval_eq_coefficients hs t
  rw [(hexplicit.congr_of_eventuallyEq heq).deriv]
  simp [fiveNodeQuadraticFirstJet]

theorem fiveNodeAffineFirstJet_eval
    {U : ℝ → ℝ[X]}
    (haffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun s ↦ (U s).coeff (j : ℕ)) 0)
    (t : ℝ) :
    deriv (fun s ↦ (U s).eval t) 0 =
      (fiveNodeAffineFirstJet U).eval t := by
  have h0 : HasDerivAt (fun s ↦ (U s).coeff 0)
      (deriv (fun s ↦ (U s).coeff 0) 0) 0 := by
    simpa using (hdiff (0 : Fin 2)).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ (U s).coeff 1)
      (deriv (fun s ↦ (U s).coeff 1) 0) 0 := by
    simpa using (hdiff (1 : Fin 2)).hasDerivAt
  have hexplicit : HasDerivAt
      (fun s ↦ (U s).coeff 1 * t + (U s).coeff 0)
      (deriv (fun s ↦ (U s).coeff 1) 0 * t +
        deriv (fun s ↦ (U s).coeff 0) 0) 0 :=
    (h1.mul_const t).add h0
  have heq : (fun s ↦ (U s).eval t) =ᶠ[nhds 0]
      (fun s ↦ (U s).coeff 1 * t + (U s).coeff 0) := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs t
  rw [(hexplicit.congr_of_eventuallyEq heq).deriv]
  simp [fiveNodeAffineFirstJet]

/-- The direct cubic first-jet package agrees with the ambient polynomial
variation along any differentiable weight curve. -/
theorem fiveNodeCubicFirstJet_comp_eq_threeStepWeightPolynomialVariation
    {mu w z : Fin 5 → ℝ} {W : ℝ → Fin 5 → ℝ}
    (hW : HasDerivAt W z 0) (hWzero : W 0 = w)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0) :
    fiveNodeCubicFirstJet
        (fun s ↦ threeStepWeightPolynomial mu (W s)) =
      threeStepWeightPolynomialVariation mu w z := by
  have hcoeff2 :=
    (HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := w) (z := z) (W := W)
      hW hWzero hdet (2 : Fin 3)).deriv
  have hcoeff1 :=
    (HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := w) (z := z) (W := W)
      hW hWzero hdet (1 : Fin 3)).deriv
  have hcoeff0 :=
    (HasDerivAt.fiveNode_threeStepWeightPolynomial_coeff
      (lam := mu) (w := w) (z := z) (W := W)
      hW hWzero hdet (0 : Fin 3)).deriv
  norm_num at hcoeff2 hcoeff1 hcoeff0
  unfold fiveNodeCubicFirstJet
  simp only
  rw [hcoeff2, hcoeff1, hcoeff0]
  unfold threeStepWeightPolynomialVariation
  simp

/-- Scalar energy derivative along a differentiable weight curve. -/
theorem deriv_threeStepWeightEnergy_comp_eq_fderiv
    {mu w z : Fin 5 → ℝ} {W : ℝ → Fin 5 → ℝ}
    (hW : HasDerivAt W z 0) (hWzero : W 0 = w)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0) :
    deriv (fun s ↦ threeStepWeightEnergy mu (W s)) 0 =
      (fderiv ℝ (threeStepWeightEnergy mu) w) z := by
  have hdiff : DifferentiableAt ℝ (threeStepWeightEnergy mu) w :=
    (contDiffAt_threeStepWeightEnergy mu hdet).differentiableAt (by simp)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hW hWzero.symm).deriv

/-- First derivative of one exact factor equation, expressed entirely in
the direct polynomial-curve jets. -/
theorem fiveNode_factor_first_identity
    {D Kbar Abar Bbar : ℝ[X]} {C : ℝ}
    {K A B U Knext : ℝ → ℝ[X]} {H : ℝ → ℝ}
    (hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K s) 2)
    (hAmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A s) 3)
    (hBmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (B s) 3)
    (hUaffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1)
    (hKnextMono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Knext s) 2)
    (hKdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (K s).coeff (j : ℕ)) 0)
    (hAdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (A s).coeff (j : ℕ)) 0)
    (hBdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (B s).coeff (j : ℕ)) 0)
    (hUdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (U s).coeff (j : ℕ)) 0)
    (hKnextDiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (Knext s).coeff (j : ℕ)) 0)
    (hHdiff : ContDiffAt ℝ 2 H 0)
    (hKzero : K 0 = Kbar) (hAzero : A 0 = Abar)
    (hBzero : B 0 = Bbar) (hUzero : U 0 = 0)
    (hKnextZero : Knext 0 = Kbar) (hHzero : H 0 = C)
    (hfactor : ∀ᶠ s in nhds (0 : ℝ),
      K s * A s * B s =
        D * (K s + U s) + Polynomial.C (H s) * Knext s) :
    fiveNodeQuadraticFirstJet K * Abar * Bbar +
        Kbar * fiveNodeCubicFirstJet A * Bbar +
        Kbar * Abar * fiveNodeCubicFirstJet B =
      D * (fiveNodeQuadraticFirstJet K + fiveNodeAffineFirstJet U) +
        Polynomial.C (deriv H 0) * Kbar +
        Polynomial.C C * fiveNodeQuadraticFirstJet Knext := by
  apply Polynomial.funext
  intro t
  let k : ℝ → ℝ := fun s ↦ (K s).eval t
  let a : ℝ → ℝ := fun s ↦ (A s).eval t
  let b : ℝ → ℝ := fun s ↦ (B s).eval t
  let u : ℝ → ℝ := fun s ↦ (U s).eval t
  let kn : ℝ → ℝ := fun s ↦ (Knext s).eval t
  have hk := contDiffAt_monicQuadraticCurve_eval hKmono hKdiff t
  have ha := contDiffAt_monicCubicCurve_eval hAmono hAdiff t
  have hb := contDiffAt_monicCubicCurve_eval hBmono hBdiff t
  have hu := contDiffAt_affinePolynomialCurve_eval hUaffine hUdiff t
  have hkn := contDiffAt_monicQuadraticCurve_eval
    hKnextMono hKnextDiff t
  have hscalar : (fun s ↦ k s * a s * b s) =ᶠ[nhds 0]
      (fun s ↦ D.eval t * (k s + u s) + H s * kn s) := by
    filter_upwards [hfactor] with s hs
    have he := congrArg (fun F : ℝ[X] ↦ F.eval t) hs
    simpa [k, a, b, u, kn] using he
  have hleft := (hk.differentiableAt (by norm_num)).hasDerivAt.mul
    (ha.differentiableAt (by norm_num)).hasDerivAt |>.mul
      (hb.differentiableAt (by norm_num)).hasDerivAt
  have hright :=
    ((hasDerivAt_const (x := (0 : ℝ)) (D.eval t)).mul
      ((hk.differentiableAt (by norm_num)).hasDerivAt.add
        (hu.differentiableAt (by norm_num)).hasDerivAt)).add
      ((hHdiff.differentiableAt (by norm_num)).hasDerivAt.mul
        (hkn.differentiableAt (by norm_num)).hasDerivAt)
  have heq := (hleft.congr_of_eventuallyEq hscalar.symm).unique hright
  simp only [Pi.mul_apply, Pi.add_apply] at heq
  rw [hKzero, hAzero, hBzero, hUzero, hKnextZero, hHzero,
    fiveNodeQuadraticFirstJet_eval hKmono
      (fun j ↦ (hKdiff j).differentiableAt (by norm_num)),
    fiveNodeCubicFirstJet_eval hAmono
      (fun j ↦ (hAdiff j).differentiableAt (by norm_num)),
    fiveNodeCubicFirstJet_eval hBmono
      (fun j ↦ (hBdiff j).differentiableAt (by norm_num)),
    fiveNodeAffineFirstJet_eval hUaffine
      (fun j ↦ (hUdiff j).differentiableAt (by norm_num)),
    fiveNodeQuadraticFirstJet_eval hKnextMono
      (fun j ↦ (hKnextDiff j).differentiableAt (by norm_num))] at heq
  simp only [Polynomial.eval_zero, add_zero, zero_mul] at heq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring_nf at heq ⊢
  exact heq

/-! ## The arbitrary-affine-normal scalar cancellation -/

/-- Half-second coefficient identity for one factor equation when the
energy has an arbitrary first variation.  The existing pure-normal version
has zero energy first jet; the additional cross term
`energyFirst * kappaNext` is what is needed for an arbitrary probability
tangent on the five-node face. -/
theorem sixNode_factor_halfSecond_identity_of_energy_first
    {D Kbar Abar Bbar kappa pA pB kappaNext : Polynomial ℝ}
    {C energyFirst : ℝ}
    {K A B U Knext : ℝ → Polynomial ℝ} {H : ℝ → ℝ}
    (hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K s) 2)
    (hAmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A s) 3)
    (hBmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (B s) 3)
    (hUaffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1)
    (hKnextMono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Knext s) 2)
    (hKdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (K s).coeff (j : ℕ)) 0)
    (hAdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (A s).coeff (j : ℕ)) 0)
    (hBdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (B s).coeff (j : ℕ)) 0)
    (hUdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (U s).coeff (j : ℕ)) 0)
    (hKnextDiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (Knext s).coeff (j : ℕ)) 0)
    (hHdiff : ContDiffAt ℝ 2 H 0)
    (hKzero : K 0 = Kbar) (hAzero : A 0 = Abar)
    (hBzero : B 0 = Bbar) (hKnextZero : Knext 0 = Kbar)
    (hHzero : H 0 = C)
    (hKfirst : ∀ t, deriv (fun s ↦ (K s).eval t) 0 = kappa.eval t)
    (hAfirst : ∀ t, deriv (fun s ↦ (A s).eval t) 0 = pA.eval t)
    (hBfirst : ∀ t, deriv (fun s ↦ (B s).eval t) 0 = pB.eval t)
    (hKnextFirst : ∀ t,
      deriv (fun s ↦ (Knext s).eval t) 0 = kappaNext.eval t)
    (hHfirst : deriv H 0 = energyFirst)
    (hfactor : ∀ᶠ s in nhds (0 : ℝ),
      K s * A s * B s =
        D * (K s + U s) + Polynomial.C (H s) * Knext s) :
    sixNodeQuadraticHalfSecondJet K * Abar * Bbar +
        Kbar * sixNodeCubicHalfSecondJet A * Bbar +
        Kbar * Abar * sixNodeCubicHalfSecondJet B +
        kappa * pA * Bbar + kappa * Abar * pB + Kbar * pA * pB =
      D * (sixNodeQuadraticHalfSecondJet K +
          sixNodeAffineHalfSecondJet U) +
        Polynomial.C ((2 : ℝ)⁻¹ * iteratedDeriv 2 H 0) * Kbar +
        Polynomial.C energyFirst * kappaNext +
        Polynomial.C C * sixNodeQuadraticHalfSecondJet Knext := by
  apply Polynomial.funext
  intro t
  let kfun : ℝ → ℝ := fun s ↦ (K s).eval t
  let afun : ℝ → ℝ := fun s ↦ (A s).eval t
  let bfun : ℝ → ℝ := fun s ↦ (B s).eval t
  let ufun : ℝ → ℝ := fun s ↦ (U s).eval t
  let knfun : ℝ → ℝ := fun s ↦ (Knext s).eval t
  have hk := contDiffAt_monicQuadraticCurve_eval hKmono hKdiff t
  have ha := contDiffAt_monicCubicCurve_eval hAmono hAdiff t
  have hb := contDiffAt_monicCubicCurve_eval hBmono hBdiff t
  have hu := contDiffAt_affinePolynomialCurve_eval hUaffine hUdiff t
  have hkn := contDiffAt_monicQuadraticCurve_eval
    hKnextMono hKnextDiff t
  have hscalar :
      (fun s ↦ kfun s * afun s * bfun s) =ᶠ[nhds 0]
        (fun s ↦ D.eval t * (kfun s + ufun s) + H s * knfun s) := by
    filter_upwards [hfactor] with s hs
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval t) hs
    simpa [kfun, afun, bfun, ufun, knfun] using he
  have hleft := half_iteratedDeriv_two_mul_mul hk ha hb
  have hku : ContDiffAt ℝ 2 (fun s ↦ kfun s + ufun s) 0 := hk.add hu
  have hconst : ContDiffAt ℝ 2 (fun _ : ℝ ↦ D.eval t) 0 := contDiffAt_const
  have hrightFirst := half_iteratedDeriv_two_mul hconst hku
  have hrightSecond := half_iteratedDeriv_two_mul hHdiff hkn
  have hkuHalf :
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ kfun s + ufun s) 0 =
        (2 : ℝ)⁻¹ * iteratedDeriv 2 kfun 0 +
          (2 : ℝ)⁻¹ * iteratedDeriv 2 ufun 0 := by
    rw [show (fun s ↦ kfun s + ufun s) = kfun + ufun by rfl,
      iteratedDeriv_add hk hu]
    ring
  have hrightSum :
      (2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun s ↦ D.eval t * (kfun s + ufun s) + H s * knfun s) 0 =
        D.eval t * ((2 : ℝ)⁻¹ * iteratedDeriv 2 kfun 0 +
          (2 : ℝ)⁻¹ * iteratedDeriv 2 ufun 0) +
          ((2 : ℝ)⁻¹ * iteratedDeriv 2 H 0) * Kbar.eval t +
          energyFirst * kappaNext.eval t +
          C * ((2 : ℝ)⁻¹ * iteratedDeriv 2 knfun 0) := by
    rw [show (fun s ↦ D.eval t * (kfun s + ufun s) + H s * knfun s) =
        (fun s ↦ D.eval t * (kfun s + ufun s)) +
          (fun s ↦ H s * knfun s) by rfl]
    rw [iteratedDeriv_add (hconst.mul hku) (hHdiff.mul hkn)]
    rw [mul_add]
    rw [hrightFirst, hrightSecond, hkuHalf]
    rw [hHfirst, hKnextZero, hHzero, hKnextFirst]
    simp [knfun, iteratedDeriv_const]
    ring
  have hhalves := congrArg (fun y : ℝ ↦ (2 : ℝ)⁻¹ * y)
    (hscalar.iteratedDeriv_eq 2)
  rw [hleft, hrightSum] at hhalves
  simp only [kfun, afun, bfun, ufun, knfun] at hhalves
  rw [hKzero, hAzero, hBzero,
    hKfirst, hAfirst, hBfirst] at hhalves
  rw [← sixNodeQuadraticHalfSecondJet_eval hKmono hKdiff t,
    ← sixNodeCubicHalfSecondJet_eval hAmono hAdiff t,
    ← sixNodeCubicHalfSecondJet_eval hBmono hBdiff t,
    ← sixNodeAffineHalfSecondJet_eval hUaffine hUdiff t,
    ← sixNodeQuadraticHalfSecondJet_eval hKnextMono hKnextDiff t]
    at hhalves
  simpa using hhalves

/-- Half-second quotient rule when the two numerators vanish at the base
point and have a common (not necessarily zero) first derivative.  The
second term is the moving-gap correction which disappears in the pure-missing-root specialization. -/
theorem half_iteratedDeriv_two_orientedTransverseIncrement_of_common_first
    {u₀ u₂ g₀ g₂ : ℝ → ℝ}
    {g orientation uFirst gapFirst normalHalf : ℝ}
    (hu₀ : ContDiffAt ℝ 2 u₀ 0) (hu₂ : ContDiffAt ℝ 2 u₂ 0)
    (hg₀ : ContDiffAt ℝ 2 g₀ 0) (hg₂ : ContDiffAt ℝ 2 g₂ 0)
    (hg₀base : g₀ 0 = g) (hg₂base : g₂ 0 = g) (hgne : g ≠ 0)
    (hu₀zero : u₀ 0 = 0) (hu₂zero : u₂ 0 = 0)
    (hu₀first : deriv u₀ 0 = uFirst)
    (hu₂first : deriv u₂ 0 = uFirst)
    (hgapFirst : deriv g₂ 0 - deriv g₀ 0 = gapFirst)
    (hnormalHalf : (2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ u₂ s - u₀ s) 0 = normalHalf) :
    (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun s ↦ orientation * (-u₂ s / g₂ s) -
          orientation * (-u₀ s / g₀ s)) 0 =
      -(orientation / g) * normalHalf +
        orientation * uFirst * gapFirst / g ^ 2 := by
  have hg₀ne : g₀ 0 ≠ 0 := by simpa [hg₀base] using hgne
  have hg₂ne : g₂ 0 ≠ 0 := by simpa [hg₂base] using hgne
  let f₀ : ℝ → ℝ := fun s ↦ -orientation * (g₀ s)⁻¹
  let f₂ : ℝ → ℝ := fun s ↦ -orientation * (g₂ s)⁻¹
  have hf₀ : ContDiffAt ℝ 2 f₀ 0 := by
    dsimp [f₀]
    exact contDiffAt_const.mul (hg₀.inv hg₀ne)
  have hf₂ : ContDiffAt ℝ 2 f₂ 0 := by
    dsimp [f₂]
    exact contDiffAt_const.mul (hg₂.inv hg₂ne)
  have hdf₀ : deriv f₀ 0 =
      orientation * deriv g₀ 0 / g ^ 2 := by
    have hderiv :=
      ((hg₀.differentiableAt (by norm_num)).hasDerivAt.inv hg₀ne).const_mul
        (-orientation)
    rw [hg₀base] at hderiv
    rw [show deriv f₀ 0 =
        deriv (fun s ↦ -orientation * g₀⁻¹ s) 0 by rfl,
      hderiv.deriv]
    ring
  have hdf₂ : deriv f₂ 0 =
      orientation * deriv g₂ 0 / g ^ 2 := by
    have hderiv :=
      ((hg₂.differentiableAt (by norm_num)).hasDerivAt.inv hg₂ne).const_mul
        (-orientation)
    rw [hg₂base] at hderiv
    rw [show deriv f₂ 0 =
        deriv (fun s ↦ -orientation * g₂⁻¹ s) 0 by rfl,
      hderiv.deriv]
    ring
  have hprod₀ := half_iteratedDeriv_two_mul hf₀ hu₀
  have hprod₂ := half_iteratedDeriv_two_mul hf₂ hu₂
  have hsub₂ : ContDiffAt ℝ 2 (fun s ↦ f₂ s * u₂ s) 0 :=
    hf₂.mul hu₂
  have hsub₀ : ContDiffAt ℝ 2 (fun s ↦ f₀ s * u₀ s) 0 :=
    hf₀.mul hu₀
  have hnormalHalf' :
      (2 : ℝ)⁻¹ * iteratedDeriv 2 u₂ 0 -
        (2 : ℝ)⁻¹ * iteratedDeriv 2 u₀ 0 = normalHalf := by
    rw [show (fun s ↦ u₂ s - u₀ s) = u₂ - u₀ by rfl,
      iteratedDeriv_sub hu₂ hu₀] at hnormalHalf
    linarith
  rw [show (fun s ↦ orientation * (-u₂ s / g₂ s) -
      orientation * (-u₀ s / g₀ s)) =
      (fun s ↦ f₂ s * u₂ s - f₀ s * u₀ s) by
    funext s
    simp only [f₂, f₀, div_eq_mul_inv]
    ring]
  rw [show (fun s ↦ f₂ s * u₂ s - f₀ s * u₀ s) =
      (fun s ↦ f₂ s * u₂ s) - (fun s ↦ f₀ s * u₀ s) by rfl,
    iteratedDeriv_sub hsub₂ hsub₀]
  rw [show (2 : ℝ)⁻¹ *
      (iteratedDeriv 2 (fun s ↦ f₂ s * u₂ s) 0 -
        iteratedDeriv 2 (fun s ↦ f₀ s * u₀ s) 0) =
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ f₂ s * u₂ s) 0 -
        (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ f₀ s * u₀ s) 0 by
      ring,
    hprod₂, hprod₀]
  rw [hu₂zero, hu₀zero, mul_zero, mul_zero, zero_add, zero_add,
    hu₂first, hu₀first, hdf₂, hdf₀]
  simp only [f₂, f₀, hg₂base, hg₀base]
  rw [inv_eq_one_div]
  field_simp [hgne]
  ring_nf at hnormalHalf' ⊢
  rw [← hnormalHalf', ← hgapFirst]
  ring

/-- In the arbitrary-affine-normal response, the value of the input normal
at the missing root cancels exactly against the first motion of the root
gap.  What remains is rank one in the current-root value `uTheta`. -/
theorem orientedTransverse_halfSecond_of_affineNormalResponse
    {g orientation uAlpha uTheta responseScale ratio normalHalf gapFirst
      transverseHalf : ℝ}
    (hgne : g ≠ 0)
    (hnormal : normalHalf = responseScale *
      (2 * uAlpha / g - uTheta / g * ratio))
    (hgap : gapFirst = 2 * responseScale)
    (htransverse : transverseHalf =
      -(orientation / g) * normalHalf +
        orientation * uAlpha * gapFirst / g ^ 2) :
    transverseHalf =
      orientation * responseScale * uTheta * ratio / g ^ 2 := by
  rw [hnormal, hgap] at htransverse
  field_simp [hgne] at htransverse ⊢
  linarith

/-- Canonical orientation converts the preceding arbitrary-tangent response
to the intrinsic coefficient. This is the collision-safe algebraic
form needed for `u = X - beta` at a common cubic root. -/
theorem orientedTransverse_halfSecond_eq_neg_curvature_mul_sq_div_absGapCubed
    {g Dtheta C0 uTheta ratio transverseHalf : ℝ}
    (hgne : g ≠ 0) (hC0 : C0 ≠ 0)
    (htransverse : transverseHalf =
      Real.sign g * (-Dtheta * uTheta / C0) * uTheta * ratio / g ^ 2) :
    transverseHalf =
      -((g * Dtheta / C0 * ratio) * uTheta ^ 2 / |g| ^ 3) := by
  rw [htransverse]
  rcases lt_or_gt_of_ne hgne with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    field_simp [hgne, hC0]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    field_simp [hgne, hC0]

/-- The two response equations are exactly the first and second finite
differences of the three consecutive half-second factor identities.  This
wrapper keeps that bookkeeping separate from the tangent construction and,
like `fiveNode_affineForcing_twoPhase_response_eval`, does not use a
coprimality hypothesis on the two cubics. -/
theorem fiveNode_affineForcing_threePhase_response_eval
    {P Q D5 u S p q x₀ x₁ x₂ x₃ a₀ a₁ a₂ ell₀ ell₁ ell₂ ell₃ :
      Polynomial ℝ}
    {C c h eta₁ eta₂ eta₃ alpha theta : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hC : C ≠ 0) (hgap : alpha ≠ theta)
    (hu : u.natDegree ≤ 1)
    (ha₀ : a₀.natDegree ≤ 1) (ha₁ : a₁.natDegree ≤ 1)
    (ha₂ : a₂.natDegree ≤ 1)
    (hell₀ : ell₀.natDegree ≤ 1) (hell₁ : ell₁.natDegree ≤ 1)
    (hell₂ : ell₂.natDegree ≤ 1) (hell₃ : ell₃.natDegree ≤ 1)
    (hfixed :
      P * Q = (Polynomial.X - Polynomial.C alpha) * D5 +
        Polynomial.C C)
    (hfirst :
      (Polynomial.X - Polynomial.C theta) * S =
        D5 * u + Polynomial.C h *
          (Polynomial.X - Polynomial.C theta) + Polynomial.C (C * c))
    (hphaseZero :
      Polynomial.C C * ell₀ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * Q * x₀ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₁ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q =
        ((Polynomial.X - Polynomial.C alpha) * D5) * a₀ +
          Polynomial.C eta₁ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * ell₁)
    (hphaseOne :
      Polynomial.C C * ell₁ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₁ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q +
          Polynomial.C c *
            ((Polynomial.X - Polynomial.C alpha) * S) =
        ((Polynomial.X - Polynomial.C alpha) * D5) * a₁ +
          Polynomial.C eta₂ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * ell₂)
    (hphaseTwo :
      Polynomial.C C * ell₂ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₃ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q +
          Polynomial.C (2 * c) *
            ((Polynomial.X - Polynomial.C alpha) * S) =
        ((Polynomial.X - Polynomial.C alpha) * D5) * a₂ +
          Polynomial.C eta₃ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * ell₃) :
    (a₂ - a₀).eval alpha = c *
      (2 * u.eval alpha / (alpha - theta) -
        u.eval theta / (alpha - theta) *
          (P.eval theta / P.eval alpha +
            Q.eval theta / Q.eval alpha)) := by
  let a := a₁ - a₀
  let k := ell₂ - Polynomial.C 2 * ell₁ + ell₀
  let b := a₂ - a₀
  let ell := ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀
  let r := x₂ - x₀
  let s := x₃ - x₁
  have ha : a.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ha₁ ha₀)
  have hk : k.natDegree ≤ 1 := by
    dsimp only [k]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₂ ((Polynomial.natDegree_C_mul_le 2 ell₁).trans hell₁))
    · exact hell₀
  have hb : b.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ha₂ ha₀)
  have hell : ell.natDegree ≤ 1 := by
    dsimp only [ell]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₃ ((Polynomial.natDegree_C_mul_le 3 ell₁).trans hell₁))
    · exact (Polynomial.natDegree_C_mul_le 2 ell₀).trans hell₀
  have hresponse := fiveNode_affineForcing_twoPhase_response_eval
    (P := P) (Q := Q) (D5 := D5) (u := u) (S := S)
    (a := a) (k := k) (b := b) (ell := ell) (r := r) (s := s)
    (C := C) (c := c) (h := h)
    (eta := eta₂ - eta₁) (zeta := eta₃ - eta₁)
    (alpha := alpha) (theta := theta)
    hP hQ hC hgap hu ha hk hb hell hfixed hfirst
    (by
      dsimp only [a, k, r]
      simp only [map_sub, map_mul, map_ofNat] at hphaseZero hphaseOne ⊢
      linear_combination hphaseOne - hphaseZero)
    (by
      dsimp only [k, b, ell, r, s]
      simp only [map_sub, map_mul, map_ofNat] at hphaseZero hphaseTwo ⊢
      linear_combination hphaseTwo - hphaseZero)
  simpa only [b] using hresponse

/-- The three-phase collision-safe response with an arbitrary common
incoming quadratic shear. Only the first and second finite differences of
the shear matter; this is the form produced by a five-node
probability tangent, for which the phase-zero recovered root need not be
stationary. -/
theorem fiveNode_affineForcing_threePhase_response_eval_of_shears
    {P Q D5 u S p q x₀ x₁ x₂ x₃ a₀ a₁ a₂ ell₀ ell₁ ell₂ ell₃
      kappa₀ kappa₁ kappa₂ : Polynomial ℝ}
    {C c h eta₁ eta₂ eta₃ alpha theta : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hC : C ≠ 0) (hgap : alpha ≠ theta)
    (hu : u.natDegree ≤ 1)
    (ha₀ : a₀.natDegree ≤ 1) (ha₁ : a₁.natDegree ≤ 1)
    (ha₂ : a₂.natDegree ≤ 1)
    (hell₀ : ell₀.natDegree ≤ 1) (hell₁ : ell₁.natDegree ≤ 1)
    (hell₂ : ell₂.natDegree ≤ 1) (hell₃ : ell₃.natDegree ≤ 1)
    (hfixed :
      P * Q = (Polynomial.X - Polynomial.C alpha) * D5 +
        Polynomial.C C)
    (hfirst :
      (Polynomial.X - Polynomial.C theta) * S =
        D5 * u + Polynomial.C h *
          (Polynomial.X - Polynomial.C theta) + Polynomial.C (C * c))
    (hshear₁ : kappa₁ - kappa₀ =
      Polynomial.C c * (Polynomial.X - Polynomial.C alpha))
    (hshear₂ : kappa₂ - kappa₀ =
      Polynomial.C (2 * c) * (Polynomial.X - Polynomial.C alpha))
    (hphaseZero :
      Polynomial.C C * ell₀ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * Q * x₀ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₁ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q +
          kappa₀ * S =
        ((Polynomial.X - Polynomial.C alpha) * D5) * a₀ +
          Polynomial.C eta₁ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * ell₁)
    (hphaseOne :
      Polynomial.C C * ell₁ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₁ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q +
          kappa₁ * S =
        ((Polynomial.X - Polynomial.C alpha) * D5) * a₁ +
          Polynomial.C eta₂ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * ell₂)
    (hphaseTwo :
      Polynomial.C C * ell₂ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * Q * x₂ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₃ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q +
          kappa₂ * S =
        ((Polynomial.X - Polynomial.C alpha) * D5) * a₂ +
          Polynomial.C eta₃ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * ell₃) :
    (a₂ - a₀).eval alpha = c *
      (2 * u.eval alpha / (alpha - theta) -
        u.eval theta / (alpha - theta) *
          (P.eval theta / P.eval alpha +
            Q.eval theta / Q.eval alpha)) := by
  let a := a₁ - a₀
  let k := ell₂ - Polynomial.C 2 * ell₁ + ell₀
  let b := a₂ - a₀
  let ell := ell₃ - Polynomial.C 3 * ell₁ + Polynomial.C 2 * ell₀
  let r := x₂ - x₀
  let s := x₃ - x₁
  have ha : a.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ha₁ ha₀)
  have hk : k.natDegree ≤ 1 := by
    dsimp only [k]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₂ ((Polynomial.natDegree_C_mul_le 2 ell₁).trans hell₁))
    · exact hell₀
  have hb : b.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ha₂ ha₀)
  have hell : ell.natDegree ≤ 1 := by
    dsimp only [ell]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hell₃ ((Polynomial.natDegree_C_mul_le 3 ell₁).trans hell₁))
    · exact (Polynomial.natDegree_C_mul_le 2 ell₀).trans hell₀
  have hcross₁ : (kappa₁ - kappa₀) * S =
      Polynomial.C c * ((Polynomial.X - Polynomial.C alpha) * S) := by
    rw [hshear₁]
    ring
  have hcross₂ : (kappa₂ - kappa₀) * S =
      Polynomial.C c * ((Polynomial.X - Polynomial.C alpha) * S) +
        Polynomial.C c * ((Polynomial.X - Polynomial.C alpha) * S) := by
    rw [hshear₂]
    simp only [map_mul, map_ofNat]
    ring
  have hresponse := fiveNode_affineForcing_twoPhase_response_eval
    (P := P) (Q := Q) (D5 := D5) (u := u) (S := S)
    (a := a) (k := k) (b := b) (ell := ell) (r := r) (s := s)
    (C := C) (c := c) (h := h)
    (eta := eta₂ - eta₁) (zeta := eta₃ - eta₁)
    (alpha := alpha) (theta := theta)
    hP hQ hC hgap hu ha hk hb hell hfixed hfirst
    (by
      dsimp only [a, k, r]
      rw [← hcross₁]
      simp only [map_sub, map_mul, map_ofNat] at hphaseZero hphaseOne ⊢
      linear_combination hphaseOne - hphaseZero)
    (by
      dsimp only [k, b, ell, r, s]
      simp only [map_sub, map_mul, map_ofNat] at hphaseZero hphaseTwo ⊢
      linear_combination hphaseTwo - hphaseZero - hcross₂)
  simpa only [b] using hresponse

/-- Jet-level five-node response for an arbitrary probability tangent.
The phase-zero recovered quadratic is allowed to move.  Degree separation
in the two differentiated factor equations forces the arithmetic shear;
the energy first jet is then absorbed into the quadratic half-jets before
the collision-safe response calculation. -/
theorem fiveNode_arbitraryTangent_threePhase_halfNormalResponse_eval
    {P Q D5 u₀ u₁ p q k₀ k₁ k₂ k₃ x₀ x₁ x₂ x₃
      a₀ a₁ a₂ ell₀ ell₁ ell₂ ell₃ : Polynomial ℝ}
    {C e₁ e₂ e₃ eta₁ eta₂ eta₃ alpha theta : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hD5 : Polynomial.IsMonicOfDegree D5 5)
    (hC : C ≠ 0) (hgap : alpha ≠ theta)
    (hu₀ : u₀.natDegree ≤ 1) (hu₁ : u₁.natDegree ≤ 1)
    (hk₀ : k₀.natDegree ≤ 1) (hk₁ : k₁.natDegree ≤ 1)
    (hk₂ : k₂.natDegree ≤ 1) (hk₃ : k₃.natDegree ≤ 1)
    (ha₀ : a₀.natDegree ≤ 1) (ha₁ : a₁.natDegree ≤ 1)
    (ha₂ : a₂.natDegree ≤ 1)
    (hell₀ : ell₀.natDegree ≤ 1) (hell₁ : ell₁.natDegree ≤ 1)
    (hell₂ : ell₂.natDegree ≤ 1) (hell₃ : ell₃.natDegree ≤ 1)
    (hfixed : P * Q =
      (Polynomial.X - Polynomial.C alpha) * D5 + Polynomial.C C)
    (hk₀root : k₀.eval alpha = 0)
    (hk₁root : k₁.eval alpha = 0)
    (hk₂root : k₂.eval alpha = 0)
    (hfirstZero :
      Polynomial.C C * k₀ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) *
            (p * Q + P * q) =
        ((Polynomial.X - Polynomial.C alpha) * D5) * u₀ +
          Polynomial.C e₁ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * k₁)
    (hfirstOne :
      Polynomial.C C * k₁ +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) *
            (p * Q + P * q) =
        ((Polynomial.X - Polynomial.C alpha) * D5) * u₁ +
          Polynomial.C e₂ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * k₂)
    (he₂ : e₂ = e₁) (he₃ : e₃ = e₁)
    (hhalfZero :
      ell₀ * P * Q +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * x₀ * Q +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₁ +
          k₀ * p * Q + k₀ * P * q +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q =
        ((Polynomial.X - Polynomial.C alpha) * D5) * (ell₀ + a₀) +
          Polynomial.C eta₁ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C e₁ * k₁ + Polynomial.C C * ell₁)
    (hhalfOne :
      ell₁ * Q * P +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * x₁ * P +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * Q * x₂ +
          k₁ * q * P + k₁ * Q * p +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * q * p =
        ((Polynomial.X - Polynomial.C alpha) * D5) * (ell₁ + a₁) +
          Polynomial.C eta₂ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C e₂ * k₂ + Polynomial.C C * ell₂)
    (hhalfTwo :
      ell₂ * P * Q +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * x₂ * Q +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * x₃ +
          k₂ * p * Q + k₂ * P * q +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * p * q =
        ((Polynomial.X - Polynomial.C alpha) * D5) * (ell₂ + a₂) +
          Polynomial.C eta₃ *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C e₃ * k₃ + Polynomial.C C * ell₃) :
    let c := (k₁ - k₀).coeff 1
    (a₂ - a₀).eval alpha = c *
      (2 * u₀.eval alpha / (alpha - theta) -
        u₀.eval theta / (alpha - theta) *
          (P.eval theta / P.eval alpha +
            Q.eval theta / Q.eval alpha)) := by
  dsimp only
  let L := Polynomial.X - Polynomial.C alpha
  let M := Polynomial.X - Polynomial.C theta
  let K := L * M
  let D := L * D5
  let S := p * Q + P * q
  let c := (k₁ - k₀).coeff 1
  let Sbar := S - Polynomial.C e₁
  let m₀ := ell₀ + Polynomial.C (e₁ / C) * k₀
  let m₁ := ell₁ + Polynomial.C (e₁ / C) * k₁
  let m₂ := ell₂ + Polynomial.C (e₁ / C) * k₂
  let m₃ := ell₃ + Polynomial.C (e₁ / C) * k₃
  have hD : D.IsMonicOfDegree 6 := by
    simpa [D, L] using
      (Polynomial.isMonicOfDegree_X_sub_one alpha).mul hD5
  have hK : K.IsMonicOfDegree 2 := by
    simpa [K, L, M] using
      (Polynomial.isMonicOfDegree_X_sub_one alpha).mul
        (Polynomial.isMonicOfDegree_X_sub_one theta)
  have hshearRec : k₂ - k₁ = k₁ - k₀ :=
    (sixNode_quadraticVariation_phaseAlgebra hC hD hK
      hk₀ hk₁ hk₂
      (by simpa [D, K, L, M, S] using hfirstZero)
      (by simpa [D, K, L, M, S] using hfirstOne)).2
  have hdeltaDeg : (k₁ - k₀).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hk₁ hk₀)
  have hdeltaRoot : (k₁ - k₀).eval alpha = 0 := by
    rw [Polynomial.eval_sub, hk₁root, hk₀root, sub_self]
  have hshear₁ : k₁ - k₀ = Polynomial.C c * L := by
    rw [affinePolynomial_eq_slope_mul_X_sub_add_eval
      hdeltaDeg alpha, hdeltaRoot]
    simp [c, L]
  have hshear₂ : k₂ - k₀ = Polynomial.C (2 * c) * L := by
    calc
      k₂ - k₀ = (k₂ - k₁) + (k₁ - k₀) := by abel
      _ = (k₁ - k₀) + (k₁ - k₀) := by rw [hshearRec]
      _ = Polynomial.C (2 * c) * L := by
        rw [hshear₁]
        simp only [map_mul, map_ofNat]
        ring
  have hfirst : M * Sbar =
      D5 * u₀ + Polynomial.C (C * c) := by
    apply mul_left_cancel₀
      (Polynomial.isMonicOfDegree_X_sub_one alpha).monic.ne_zero
    rw [show L * (M * Sbar) = K * S - Polynomial.C e₁ * K by
      dsimp only [Sbar, K]
      ring]
    rw [show K * S - Polynomial.C e₁ * K =
        D * u₀ + Polynomial.C C * (k₁ - k₀) by
      linear_combination hfirstZero]
    dsimp only [D]
    rw [hshear₁]
    simp only [map_mul]
    ring
  have hm₀deg : m₀.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le hell₀ ((Polynomial.natDegree_C_mul_le _ _).trans hk₀))
  have hm₁deg : m₁.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le hell₁ ((Polynomial.natDegree_C_mul_le _ _).trans hk₁))
  have hm₂deg : m₂.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le hell₂ ((Polynomial.natDegree_C_mul_le _ _).trans hk₂))
  have hm₃deg : m₃.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le hell₃ ((Polynomial.natDegree_C_mul_le _ _).trans hk₃))
  have henergyScale : Polynomial.C C * Polynomial.C (e₁ / C) =
      Polynomial.C e₁ := by
    rw [← Polynomial.C_mul]
    congr 1
    field_simp [hC]
  have henergyScaleMul (r : Polynomial ℝ) :
      Polynomial.C C * (Polynomial.C (e₁ / C) * r) =
        Polynomial.C e₁ * r := by
    rw [← mul_assoc, henergyScale]
  have hphase₀ : Polynomial.C C * m₀ + K * Q * x₀ +
      K * P * x₁ + K * p * q + k₀ * Sbar =
        D * a₀ + Polynomial.C eta₁ * K + Polynomial.C C * m₁ := by
    dsimp only [m₀, m₁, Sbar, D, K, S]
    rw [mul_add, mul_add, henergyScaleMul, henergyScaleMul]
    linear_combination hhalfZero - ell₀ * hfixed
  have hphase₁ : Polynomial.C C * m₁ + K * P * x₁ +
      K * Q * x₂ + K * p * q + k₁ * Sbar =
        D * a₁ + Polynomial.C eta₂ * K + Polynomial.C C * m₂ := by
    rw [he₂] at hhalfOne
    dsimp only [m₁, m₂, Sbar, D, K, S]
    rw [mul_add, mul_add, henergyScaleMul, henergyScaleMul]
    linear_combination hhalfOne - ell₁ * hfixed
  have hphase₂ : Polynomial.C C * m₂ + K * Q * x₂ +
      K * P * x₃ + K * p * q + k₂ * Sbar =
        D * a₂ + Polynomial.C eta₃ * K + Polynomial.C C * m₃ := by
    rw [he₃] at hhalfTwo
    dsimp only [m₂, m₃, Sbar, D, K, S]
    rw [mul_add, mul_add, henergyScaleMul, henergyScaleMul]
    linear_combination hhalfTwo - ell₂ * hfixed
  exact fiveNode_affineForcing_threePhase_response_eval_of_shears
    (P := P) (Q := Q) (D5 := D5) (u := u₀) (S := Sbar)
    (p := p) (q := q) (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
    (ell₀ := m₀) (ell₁ := m₁) (ell₂ := m₂) (ell₃ := m₃)
    (kappa₀ := k₀) (kappa₁ := k₁) (kappa₂ := k₂)
    (C := C) (c := c) (h := 0)
    (eta₁ := eta₁) (eta₂ := eta₂) (eta₃ := eta₃)
    (alpha := alpha) (theta := theta)
      hP hQ hC hgap hu₀ ha₀ ha₁ ha₂
      hm₀deg hm₁deg hm₂deg hm₃deg hfixed
      (by simpa [M, Sbar] using hfirst)
      (by simpa [L] using hshear₁)
      (by simpa [L] using hshear₂)
      (by simpa [K, L, M] using hphase₀)
      (by simpa [K, L, M] using hphase₁)
      (by simpa [K, L, M] using hphase₂)

/-- The ordinary-power five-node factor chain realizes the arbitrary-jet
response along every probability tangent.  This is the collision-safe
specialization of `fiveNode_arbitraryTangent_threePhase_halfNormalResponse_eval`:
there is no virtual-spectrum injectivity or cubic coprimality hypothesis. -/
theorem fiveNode_regularArbitraryTangent_halfNormalReturnIncrement_eval
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzsum : ∑ i : Fin 5, z i = 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      fiveNodeContinuedFactorNormalPolynomial mu alpha (line s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      fiveNodeContinuedFactorNormalPolynomial mu alpha
        (threeStepWeightReturn mu (line s))
    let K₀ : ℝ → Polynomial ℝ := fun s ↦
      (Polynomial.X - Polynomial.C alpha) *
        (Polynomial.X - Polynomial.C
          (fiveNodeCurrentRecoveryPivot mu (line s)))
    let K₁ : ℝ → Polynomial ℝ := fun s ↦
      (Polynomial.X - Polynomial.C alpha) *
        (Polynomial.X - Polynomial.C
          (fiveNodeCurrentRecoveryPivot mu
            (threeStepWeightMap mu (line s))))
    let u := fiveNodeAffineFirstJet U₀
    let c := (fiveNodeQuadraticFirstJet K₁ -
      fiveNodeQuadraticFirstJet K₀).coeff 1
    ((sixNodeAffineHalfSecondJet U₂ -
          sixNodeAffineHalfSecondJet U₀).eval alpha =
        c * (2 * u.eval alpha /
            (alpha - fiveNodeCurrentRecoveryPivot mu w) -
          u.eval (fiveNodeCurrentRecoveryPivot mu w) /
            (alpha - fiveNodeCurrentRecoveryPivot mu w) *
            ((threeStepWeightPolynomial mu w).eval
                (fiveNodeCurrentRecoveryPivot mu w) /
                  (threeStepWeightPolynomial mu w).eval alpha +
              (threeStepWeightPolynomial mu
                  (threeStepWeightMap mu w)).eval
                    (fiveNodeCurrentRecoveryPivot mu w) /
                  (threeStepWeightPolynomial mu
                    (threeStepWeightMap mu w)).eval alpha)) ∧
      threeStepWeightEnergy mu w * c =
        -(Lagrange.nodal Finset.univ mu).eval
            (fiveNodeCurrentRecoveryPivot mu w) *
          u.eval (fiveNodeCurrentRecoveryPivot mu w) ∧
      deriv (fun s ↦ alpha - fiveNodeCurrentRecoveryPivot mu
          (threeStepWeightReturn mu (line s))) 0 -
        deriv (fun s ↦ alpha - fiveNodeCurrentRecoveryPivot mu (line s)) 0 =
          2 * c) := by
  dsimp only
  let T : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightMap mu
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let v := T w
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let C := threeStepWeightEnergy mu w
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu v
  let D5 := Lagrange.nodal Finset.univ mu
  let Lr := Polynomial.X - Polynomial.C alpha
  let Mr := Polynomial.X - Polynomial.C theta
  let Kbar := Lr * Mr
  let D := Lr * D5
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let W : ℕ → ℝ → Fin 5 → ℝ := fun n s ↦
    fiveNodeCanonicalWeightOrbit mu (line s) n
  let A : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    threeStepWeightPolynomial mu (W n s)
  let Kc : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    Lr * (Polynomial.X - Polynomial.C
      (fiveNodeCurrentRecoveryPivot mu (W n s)))
  let U : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    fiveNodeContinuedFactorNormalPolynomial mu alpha (W n s)
  let H : ℕ → ℝ → ℝ := fun n s ↦
    threeStepWeightEnergy mu (W n s)
  let p := fiveNodeCubicFirstJet (A 0)
  let q := fiveNodeCubicFirstJet (A 1)
  let k₀ := fiveNodeQuadraticFirstJet (Kc 0)
  let k₁ := fiveNodeQuadraticFirstJet (Kc 1)
  let k₂ := fiveNodeQuadraticFirstJet (Kc 2)
  let k₃ := fiveNodeQuadraticFirstJet (Kc 3)
  let u₀ := fiveNodeAffineFirstJet (U 0)
  let u₁ := fiveNodeAffineFirstJet (U 1)
  let x₀ := sixNodeCubicHalfSecondJet (A 0)
  let x₁ := sixNodeCubicHalfSecondJet (A 1)
  let x₂ := sixNodeCubicHalfSecondJet (A 2)
  let x₃ := sixNodeCubicHalfSecondJet (A 3)
  let ell₀ := sixNodeQuadraticHalfSecondJet (Kc 0)
  let ell₁ := sixNodeQuadraticHalfSecondJet (Kc 1)
  let ell₂ := sixNodeQuadraticHalfSecondJet (Kc 2)
  let ell₃ := sixNodeQuadraticHalfSecondJet (Kc 3)
  let a₀ := sixNodeAffineHalfSecondJet (U 0)
  let a₁ := sixNodeAffineHalfSecondJet (U 1)
  let a₂ := sixNodeAffineHalfSecondJet (U 2)
  let e₁ := deriv (H 1) 0
  let e₂ := deriv (H 2) 0
  let e₃ := deriv (H 3) 0
  let eta₁ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 1) 0
  let eta₂ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 2) 0
  let eta₃ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 3) 0
  have hH : 0 < C := by
    simpa [C] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun F : ℝ[X] ↦ F.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul], zero_add] at hnode
    rw [threeStepWeightPolynomial_eval, hi, zero_mul] at hnode
    exact hH.ne' (by simpa [C] using hnode.symm)
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) (by simpa [C, v, T] using hH)
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  obtain ⟨henergy, hreturn, hpivot, hUw, hUv⟩ :=
    fiveNode_continued_fixedSheet_base_coordinates
      hmu hw hsum hfixed
  have hTv : T v = w := by
    simpa [R, T, v, threeStepWeightReturn] using hreturn
  have hsumv : ∑ i : Fin 5, v i = 1 := by
    simpa [v, T] using threeStepWeightMap_sum hH.ne'
  have hfixedv :
      threeStepWeightPolynomial mu v *
          threeStepWeightPolynomial mu (T v) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu v) := by
    rw [hTv, henergy]
    simpa [v, T, mul_comm] using hfixed
  have hevalv (i : Fin 5) : threeStepWeightEval mu v (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun F : ℝ[X] ↦ F.eval (mu i)) hfixedv
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul], zero_add] at hnode
    rw [threeStepWeightPolynomial_eval, hi, zero_mul] at hnode
    exact hJ.ne' hnode.symm
  have hfixedOrdinary : P * Q = D + Polynomial.C C := by
    simpa [P, Q, D, D5, Lr, C, v, T,
      fiveNodeCompletedNodalPolynomial_eq_lagrange, mul_comm] using hfixed
  have hD5 : D5.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D5, Lagrange.natDegree_nodal]
  have hWzero (m : Fin 4) :
      W (m : ℕ) 0 = fiveNodeCanonicalWeightOrbit mu w (m : ℕ) := by
    dsimp only [W]
    congr 2
    funext i
    simp [line]
  have hWbase (m : Fin 4) : W (m : ℕ) 0 =
      if (m : ℕ) = 0 ∨ (m : ℕ) = 2 then w else v := by
    rw [hWzero]
    fin_cases m <;>
      simp [fiveNodeCanonicalWeightOrbit, T, v, hTv]
  have hdetPhase (m : Fin 4) :
      (finiteMomentGram 3 mu (W (m : ℕ) 0)).det ≠ 0 := by
    rw [hWbase]
    split <;> assumption
  have henergyPhase (m : Fin 4) :
      threeStepWeightEnergy mu (W (m : ℕ) 0) ≠ 0 := by
    rw [hWbase]
    split
    · exact hH.ne'
    · exact hJ.ne'
  have hpositiveBase (m : Fin 4) : ∀ i, 0 < W (m : ℕ) 0 i := by
    rw [hWbase]
    split <;> assumption
  have hevalBase (m : Fin 4) :
      ∀ i, threeStepWeightEval mu (W (m : ℕ) 0) (mu i) ≠ 0 := by
    rw [hWbase]
    split <;> assumption
  let W₀ : ℝ → Fin 5 → ℝ := line
  let W₁ : ℝ → Fin 5 → ℝ := fun s ↦ T (W₀ s)
  let W₂ : ℝ → Fin 5 → ℝ := fun s ↦ T (W₁ s)
  let W₃ : ℝ → Fin 5 → ℝ := fun s ↦ T (W₂ s)
  have hW₀diff : ContDiffAt ℝ ⊤ W₀ 0 := by
    change ContDiffAt ℝ ⊤ (fun s : ℝ ↦ fun i ↦ w i + s * z i) 0
    fun_prop
  have hT₀ : ContDiffAt ℝ ⊤ T w := by
    simpa [T] using contDiffAt_threeStepWeightMap mu hdet hH.ne'
  have hT₁ : ContDiffAt ℝ ⊤ T v := by
    simpa [T] using contDiffAt_threeStepWeightMap mu hdetv hJ.ne'
  have hW₀base : W₀ 0 = w := by simp [W₀, line]
  have hW₁diff : ContDiffAt ℝ ⊤ W₁ 0 := by
    have hout : ContDiffAt ℝ ⊤ T (W₀ 0) := by
      simpa [hW₀base] using hT₀
    exact hout.comp 0 hW₀diff
  have hW₁base : W₁ 0 = v := by simp [W₁, W₀, line, v, T]
  have hW₂diff : ContDiffAt ℝ ⊤ W₂ 0 := by
    have hout : ContDiffAt ℝ ⊤ T (W₁ 0) := by
      simpa [hW₁base] using hT₁
    exact hout.comp 0 hW₁diff
  have hW₂base : W₂ 0 = w := by simp [W₂, hW₁base, hTv]
  have hW₃diff : ContDiffAt ℝ ⊤ W₃ 0 := by
    have hout : ContDiffAt ℝ ⊤ T (W₂ 0) := by
      simpa [hW₂base] using hT₀
    exact hout.comp 0 hW₂diff
  have hWdiff (m : Fin 4) : ContDiffAt ℝ ⊤ (W (m : ℕ)) 0 := by
    fin_cases m
    · simpa [W, W₀, line] using hW₀diff
    · simpa [W, W₀, W₁, fiveNodeCanonicalWeightOrbit, T] using hW₁diff
    · simpa [W, W₀, W₁, W₂, fiveNodeCanonicalWeightOrbit, T] using hW₂diff
    · simpa [W, W₀, W₁, W₂, W₃,
        fiveNodeCanonicalWeightOrbit, T] using hW₃diff
  let z₁ := (fderiv ℝ T w) z
  let z₂ := (fderiv ℝ T v) z₁
  let z₃ := (fderiv ℝ T w) z₂
  have hW₀deriv : HasDerivAt W₀ z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hW₁deriv : HasDerivAt W₁ z₁ 0 := by
    change HasDerivAt (T ∘ W₀) z₁ 0
    have hout : HasFDerivAt T (fderiv ℝ T w) (W₀ 0) := by
      simpa [hW₀base] using hT₀.differentiableAt (by simp) |>.hasFDerivAt
    exact hout.comp_hasDerivAt 0 hW₀deriv
  have hW₂deriv : HasDerivAt W₂ z₂ 0 := by
    change HasDerivAt (T ∘ W₁) z₂ 0
    have hout : HasFDerivAt T (fderiv ℝ T v) (W₁ 0) := by
      simpa [hW₁base] using hT₁.differentiableAt (by simp) |>.hasFDerivAt
    exact hout.comp_hasDerivAt 0 hW₁deriv
  have hW₃deriv : HasDerivAt W₃ z₃ 0 := by
    change HasDerivAt (T ∘ W₂) z₃ 0
    have hout : HasFDerivAt T (fderiv ℝ T w) (W₂ 0) := by
      simpa [hW₂base] using hT₀.differentiableAt (by simp) |>.hasFDerivAt
    exact hout.comp_hasDerivAt 0 hW₂deriv
  have hWderiv (m : Fin 4) : HasDerivAt (W (m : ℕ))
      (match (m : ℕ) with | 0 => z | 1 => z₁ | 2 => z₂ | _ => z₃) 0 := by
    fin_cases m
    · simpa [W, W₀, line] using hW₀deriv
    · simpa [W, W₀, W₁, fiveNodeCanonicalWeightOrbit, T] using hW₁deriv
    · simpa [W, W₀, W₁, W₂, fiveNodeCanonicalWeightOrbit, T] using hW₂deriv
    · simpa [W, W₀, W₁, W₂, W₃,
        fiveNodeCanonicalWeightOrbit, T] using hW₃deriv
  have hpositive (m : Fin 4) :
      ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < W (m : ℕ) s i := by
    rw [Filter.eventually_all]
    intro i
    have ht : Tendsto (fun s ↦ W (m : ℕ) s i) (nhds 0)
        (nhds (W (m : ℕ) 0 i)) :=
      (continuousAt_apply i _).tendsto.comp (hWdiff m).continuousAt.tendsto
    exact ht.eventually (eventually_gt_nhds (hpositiveBase m i))
  have hevalPhase (m : Fin 4) :
      ∀ᶠ s in nhds (0 : ℝ), ∀ i,
        threeStepWeightEval mu (W (m : ℕ) s) (mu i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have ht := ((contDiffAt_threeStepWeightEval mu
      (hdetPhase m) (mu i)).comp 0 (hWdiff m)).continuousAt.tendsto
    exact ht.eventually (eventually_ne_nhds (hevalBase m i))
  have hKdiff (m : Fin 4) (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (Kc (m : ℕ) s).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_fiveNodeContinuedRecoveryQuadratic_coeff
      hmu alpha (hdetPhase m) (henergyPhase m) j
    change ContDiffAt ℝ 2
      ((fun x ↦ (Lr * (Polynomial.X - Polynomial.C
        (fiveNodeCurrentRecoveryPivot mu x))).coeff (j : ℕ)) ∘
          W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have hAdiff (m : Fin 4) (j : Fin 3) : ContDiffAt ℝ 2
      (fun s ↦ (A (m : ℕ) s).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_threeStepWeightPolynomial_coeff mu
      (hdetPhase m) j
    change ContDiffAt ℝ 2
      ((fun x ↦ (threeStepWeightPolynomial mu x).coeff (j : ℕ)) ∘
        W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have hUdiff (m : Fin 4) (hm : (m : ℕ) + 1 < 4) (j : Fin 2) :
      ContDiffAt ℝ 2 (fun s ↦ (U (m : ℕ) s).coeff (j : ℕ)) 0 := by
    let mn : Fin 4 := ⟨(m : ℕ) + 1, hm⟩
    have hout := contDiffAt_fiveNodeContinuedFactorNormalPolynomial_coeff
      hmu alpha (hdetPhase m) (henergyPhase m) (hdetPhase mn) j
    change ContDiffAt ℝ 2
      ((fun x ↦
        (fiveNodeContinuedFactorNormalPolynomial mu alpha x).coeff
          (j : ℕ)) ∘ W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have hHdiff (m : Fin 4) : ContDiffAt ℝ 2 (H (m : ℕ)) 0 := by
    have hout := contDiffAt_threeStepWeightEnergy mu (hdetPhase m)
    change ContDiffAt ℝ 2
      ((threeStepWeightEnergy mu) ∘ W (m : ℕ)) 0
    exact (hout.comp 0 (hWdiff m)).of_le (by simp)
  have hKbase (m : Fin 4) : Kc (m : ℕ) 0 = Kbar := by
    dsimp only [Kc, Kbar, Mr, theta]
    rw [hWbase]
    split
    · rfl
    · rw [hpivot]
  have hAbase (m : Fin 4) : A (m : ℕ) 0 =
      if (m : ℕ) = 0 ∨ (m : ℕ) = 2 then P else Q := by
    dsimp only [A, P, Q]
    rw [hWbase]
    split <;> rfl
  have hUbase (m : Fin 4) : U (m : ℕ) 0 = 0 := by
    dsimp only [U]
    rw [hWbase]
    split
    · exact hUw
    · exact hUv
  have hHbase (m : Fin 4) : H (m : ℕ) 0 = C := by
    dsimp only [H, C]
    rw [hWbase]
    split
    · rfl
    · exact henergy
  have hKmono (n : ℕ) : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Kc n s) 2 :=
    Filter.Eventually.of_forall fun s ↦ by
      simpa [Kc, Lr] using
        (Polynomial.isMonicOfDegree_X_sub_one alpha).mul
          (Polynomial.isMonicOfDegree_X_sub_one
            (fiveNodeCurrentRecoveryPivot mu (W n s)))
  have hAmono (n : ℕ) : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A n s) 3 :=
    Filter.Eventually.of_forall fun s ↦ by
      simpa [A] using threeStepWeightPolynomial_isMonicOfDegree mu (W n s)
  have hUaffine (n : ℕ) : ∀ᶠ s in nhds (0 : ℝ),
      (U n s).natDegree ≤ 1 :=
    Filter.Eventually.of_forall fun s ↦ by
      dsimp only [U]
      rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
      exact Polynomial.natDegree_linear_le
  have hfactor (n : ℕ) (hn : n + 1 < 4) : ∀ᶠ s in nhds (0 : ℝ),
      Kc n s * A n s * A (n + 1) s =
        D * (Kc n s + U n s) +
          Polynomial.C (H (n + 1) s) * Kc (n + 1) s := by
    let ni : Fin 4 := ⟨n, by omega⟩
    filter_upwards [hpositive ni, hevalPhase ni] with s hs he
    have hf := fiveNode_continued_factor_identity_of_positive_regular
      hmu alpha hs he
    dsimp only at hf
    calc
      Kc n s * A n s * A (n + 1) s =
          Lr * ((Polynomial.X - Polynomial.C
              (fiveNodeCurrentRecoveryPivot mu (W n s))) *
            threeStepWeightPolynomial mu (W n s) *
            threeStepWeightPolynomial mu
              (threeStepWeightMap mu (W n s))) := by
            simp [Kc, A, W, fiveNodeCanonicalWeightOrbit]
            ring
      _ = Lr * (D5 *
            ((Polynomial.X - Polynomial.C
                (fiveNodeCurrentRecoveryPivot mu (W n s))) * Lr +
              fiveNodeContinuedFactorNormalPolynomial mu alpha (W n s)) +
          Polynomial.C (threeStepWeightEnergy mu
              (threeStepWeightMap mu (W n s))) *
            (Polynomial.X - Polynomial.C
              (fiveNodeCurrentRecoveryPivot mu
                (threeStepWeightMap mu (W n s))))) := by
            rw [hf]
      _ = D * (Kc n s + U n s) +
          Polynomial.C (H (n + 1) s) * Kc (n + 1) s := by
            simp [D, Kc, U, H, A, W, Lr,
              fiveNodeCanonicalWeightOrbit]
            ring
  have hfirstRaw (n : ℕ) (hn : n + 1 < 4) :=
    let ni : Fin 4 := ⟨n, by omega⟩
    let mi : Fin 4 := ⟨n + 1, hn⟩
    fiveNode_factor_first_identity
      (D := D) (Kbar := Kbar) (Abar := A n 0)
      (Bbar := A (n + 1) 0) (C := C)
      (K := Kc n) (A := A n) (B := A (n + 1))
      (U := U n) (Knext := Kc (n + 1)) (H := H (n + 1))
      (hKmono n) (hAmono n) (hAmono (n + 1)) (hUaffine n)
      (hKmono (n + 1)) (hKdiff ni) (hAdiff ni) (hAdiff mi)
      (hUdiff ni (by simpa [ni] using hn)) (hKdiff mi) (hHdiff mi)
      (hKbase ni) rfl rfl (hUbase ni)
      (hKbase mi) (hHbase mi) (hfactor n hn)
  have hhalfRaw (n : ℕ) (hn : n + 1 < 4) :=
    let ni : Fin 4 := ⟨n, by omega⟩
    let mi : Fin 4 := ⟨n + 1, hn⟩
    sixNode_factor_halfSecond_identity_of_energy_first
      (D := D) (Kbar := Kbar) (Abar := A n 0)
      (Bbar := A (n + 1) 0) (C := C)
      (kappa := fiveNodeQuadraticFirstJet (Kc n))
      (pA := fiveNodeCubicFirstJet (A n))
      (pB := fiveNodeCubicFirstJet (A (n + 1)))
      (kappaNext := fiveNodeQuadraticFirstJet (Kc (n + 1)))
      (energyFirst := deriv (H (n + 1)) 0)
      (K := Kc n) (A := A n) (B := A (n + 1))
      (U := U n) (Knext := Kc (n + 1)) (H := H (n + 1))
      (hKmono n) (hAmono n) (hAmono (n + 1)) (hUaffine n)
      (hKmono (n + 1)) (hKdiff ni) (hAdiff ni) (hAdiff mi)
      (hUdiff ni (by simpa [ni] using hn)) (hKdiff mi) (hHdiff mi)
      (hKbase ni) rfl rfl (hKbase mi) (hHbase mi)
      (fun t ↦ fiveNodeQuadraticFirstJet_eval (hKmono n)
        (fun j ↦ (hKdiff ni j).differentiableAt (by norm_num)) t)
      (fun t ↦ fiveNodeCubicFirstJet_eval (hAmono n)
        (fun j ↦ (hAdiff ni j).differentiableAt (by norm_num)) t)
      (fun t ↦ fiveNodeCubicFirstJet_eval (hAmono (n + 1))
        (fun j ↦ (hAdiff mi j).differentiableAt (by norm_num)) t)
      (fun t ↦ fiveNodeQuadraticFirstJet_eval (hKmono (n + 1))
        (fun j ↦ (hKdiff mi j).differentiableAt (by norm_num)) t)
      rfl (hfactor n hn)
  have hTdiffw : DifferentiableAt ℝ T w :=
    hT₀.differentiableAt (by simp)
  have hTdiffv : DifferentiableAt ℝ T v :=
    hT₁.differentiableAt (by simp)
  have hz₂Return : z₂ = (fderiv ℝ R w) z := by
    have hTout : DifferentiableAt ℝ T (T w) := by
      change DifferentiableAt ℝ T v
      exact hTdiffv
    have hchain := congrArg (fun L ↦ L z)
      (fderiv_comp w hTout hTdiffw)
    change (fderiv ℝ (T ∘ T) w) z = (fderiv ℝ T v) z₁ at hchain
    change z₂ = (fderiv ℝ (T ∘ T) w) z
    exact hchain.symm
  have hRdiffv : DifferentiableAt ℝ R v := by
    have hdetNext :
        (finiteMomentGram 3 mu (threeStepWeightMap mu v)).det ≠ 0 := by
      change (finiteMomentGram 3 mu (T v)).det ≠ 0
      rw [hTv]
      exact hdet
    have henergyNext :
        threeStepWeightEnergy mu (threeStepWeightMap mu v) ≠ 0 := by
      change threeStepWeightEnergy mu (T v) ≠ 0
      rw [hTv]
      exact hH.ne'
    exact (contDiffAt_threeStepWeightReturn mu hdetv hJ.ne'
      hdetNext henergyNext).differentiableAt (by simp [R, T, v])
  have hz₃Return : z₃ = (fderiv ℝ R v) z₁ := by
    have hTout : DifferentiableAt ℝ T (T v) := by
      rw [hTv]
      exact hTdiffw
    have hchain := congrArg (fun L ↦ L z₁)
      (fderiv_comp v hTout hTdiffv)
    change (fderiv ℝ (T ∘ T) v) z₁ =
      (fderiv ℝ T (T v)) ((fderiv ℝ T v) z₁) at hchain
    rw [hTv] at hchain
    change (fderiv ℝ T w) z₂ = (fderiv ℝ (T ∘ T) v) z₁
    exact hchain.symm
  have hp₂ : fiveNodeCubicFirstJet (A 2) = p := by
    dsimp only [p]
    have hjet₂ : fiveNodeCubicFirstJet (A 2) =
        threeStepWeightPolynomialVariation mu w z₂ := by
      dsimp only [A]
      have heq : W 2 = W₂ := by
        funext s i
        simp [W, W₀, W₁, W₂, fiveNodeCanonicalWeightOrbit, T]
      rw [heq]
      exact fiveNodeCubicFirstJet_comp_eq_threeStepWeightPolynomialVariation
        hW₂deriv hW₂base hdet
    have hjet₀ : fiveNodeCubicFirstJet (A 0) =
        threeStepWeightPolynomialVariation mu w z := by
      dsimp only [A]
      have heq : W 0 = W₀ := by
        funext s i
        simp [W, W₀, line, fiveNodeCanonicalWeightOrbit]
      rw [heq]
      exact fiveNodeCubicFirstJet_comp_eq_threeStepWeightPolynomialVariation
        hW₀deriv hW₀base hdet
    rw [hjet₂, hjet₀, hz₂Return]
    exact fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
      hdet hH.ne' hdetv hJ.ne' hsum hfixed
  have hp₃ : fiveNodeCubicFirstJet (A 3) = q := by
    dsimp only [q]
    have hjet₃ : fiveNodeCubicFirstJet (A 3) =
        threeStepWeightPolynomialVariation mu v z₃ := by
      dsimp only [A]
      have heq : W 3 = W₃ := by
        funext s i
        simp [W, W₀, W₁, W₂, W₃, fiveNodeCanonicalWeightOrbit, T]
      rw [heq]
      exact fiveNodeCubicFirstJet_comp_eq_threeStepWeightPolynomialVariation
        hW₃deriv (by simp [W₃, hW₂base, v]) hdetv
    have hjet₁ : fiveNodeCubicFirstJet (A 1) =
        threeStepWeightPolynomialVariation mu v z₁ := by
      dsimp only [A]
      have heq : W 1 = W₁ := by
        funext s i
        simp [W, W₀, W₁, fiveNodeCanonicalWeightOrbit, T]
      rw [heq]
      exact fiveNodeCubicFirstJet_comp_eq_threeStepWeightPolynomialVariation
        hW₁deriv hW₁base hdetv
    rw [hjet₃, hjet₁, hz₃Return]
    have hdetNext :
        (finiteMomentGram 3 mu (threeStepWeightMap mu v)).det ≠ 0 := by
      change (finiteMomentGram 3 mu (T v)).det ≠ 0
      rw [hTv]
      exact hdet
    have henergyNext :
        threeStepWeightEnergy mu (threeStepWeightMap mu v) ≠ 0 := by
      change threeStepWeightEnergy mu (T v) ≠ 0
      rw [hTv]
      exact hH.ne'
    exact fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
      hdetv hJ.ne' hdetNext henergyNext hsumv hfixedv
  have hz₁sum : ∑ i : Fin 5, z₁ i = 0 := by
    exact fiveNode_threeStepWeightMap_fderiv_sum_zero_of_regular hdet hH.ne'
  have hz₂sum : ∑ i : Fin 5, z₂ i = 0 := by
    exact fiveNode_threeStepWeightMap_fderiv_sum_zero_of_regular hdetv hJ.ne'
  have henergyStep0 := fiveNode_energyVariation_step_eq_of_positive_probability
    hw hsum hzsum hdet hH hdetv hJ henergy
  have henergyStep1 := fiveNode_energyVariation_step_eq_of_positive_probability
    hv hsumv hz₁sum hdetv hJ
      (by
        change (finiteMomentGram 3 mu (T v)).det ≠ 0
        rw [hTv]
        exact hdet)
      (by
        change 0 < threeStepWeightEnergy mu (T v)
        rw [hTv]
        exact hH)
      (by
        change threeStepWeightEnergy mu (T v) =
          threeStepWeightEnergy mu v
        rw [hTv]
        exact henergy.symm)
  have henergyStep2 := fiveNode_energyVariation_step_eq_of_positive_probability
    hw hsum hz₂sum hdet hH hdetv hJ henergy
  have he₂ : e₂ = e₁ := by
    rw [show e₂ = (fderiv ℝ (threeStepWeightEnergy mu) w) z₂ by
      exact deriv_threeStepWeightEnergy_comp_eq_fderiv
        (hWderiv (2 : Fin 4)) (by simpa using hWbase (2 : Fin 4)) hdet,
      show e₁ = (fderiv ℝ (threeStepWeightEnergy mu) v) z₁ by
      exact deriv_threeStepWeightEnergy_comp_eq_fderiv
        (hWderiv (1 : Fin 4)) (by simpa using hWbase (1 : Fin 4)) hdetv]
    have hEouter : DifferentiableAt ℝ (threeStepWeightEnergy mu) (T v) := by
      rw [hTv]
      exact (contDiffAt_threeStepWeightEnergy mu hdet).differentiableAt (by simp)
    have hchain := congrArg (fun L ↦ L z₁)
      (fderiv_comp v hEouter hTdiffv)
    simp only [ContinuousLinearMap.comp_apply] at hchain
    rw [hTv] at hchain
    have henergyStep1' :
        (fderiv ℝ ((threeStepWeightEnergy mu) ∘ T) v) z₁ =
          (fderiv ℝ (threeStepWeightEnergy mu) v) z₁ := by
      change (fderiv ℝ
          (fun x ↦ threeStepWeightEnergy mu (threeStepWeightMap mu x)) v) z₁ =
        (fderiv ℝ (threeStepWeightEnergy mu) v) z₁
      exact henergyStep1
    calc
      (fderiv ℝ (threeStepWeightEnergy mu) w) z₂ =
          (fderiv ℝ ((threeStepWeightEnergy mu) ∘ T) v) z₁ := by
            simpa only [z₂] using hchain.symm
      _ = (fderiv ℝ (threeStepWeightEnergy mu) v) z₁ := by
        exact henergyStep1'
  have he₃ : e₃ = e₁ := by
    have he32 : e₃ = e₂ := by
      rw [show e₃ = (fderiv ℝ (threeStepWeightEnergy mu) v) z₃ by
        exact deriv_threeStepWeightEnergy_comp_eq_fderiv
          (hWderiv (3 : Fin 4)) (by simpa using hWbase (3 : Fin 4)) hdetv,
        show e₂ = (fderiv ℝ (threeStepWeightEnergy mu) w) z₂ by
        exact deriv_threeStepWeightEnergy_comp_eq_fderiv
          (hWderiv (2 : Fin 4)) (by simpa using hWbase (2 : Fin 4)) hdet]
      have hEouter : DifferentiableAt ℝ (threeStepWeightEnergy mu) (T w) := by
        simpa [v] using
          (contDiffAt_threeStepWeightEnergy mu hdetv).differentiableAt (by simp)
      have hchain := congrArg (fun L ↦ L z₂)
        (fderiv_comp w hEouter hTdiffw)
      simp only [ContinuousLinearMap.comp_apply] at hchain
      have henergyStep2' :
          (fderiv ℝ ((threeStepWeightEnergy mu) ∘ T) w) z₂ =
            (fderiv ℝ (threeStepWeightEnergy mu) w) z₂ := by
        change (fderiv ℝ
            (fun x ↦ threeStepWeightEnergy mu (threeStepWeightMap mu x)) w) z₂ =
          (fderiv ℝ (threeStepWeightEnergy mu) w) z₂
        exact henergyStep2
      calc
        (fderiv ℝ (threeStepWeightEnergy mu) v) z₃ =
            (fderiv ℝ ((threeStepWeightEnergy mu) ∘ T) w) z₂ := by
              simpa only [v, z₃] using hchain.symm
        _ = (fderiv ℝ (threeStepWeightEnergy mu) w) z₂ := by
          exact henergyStep2'
    exact he32.trans he₂
  have hkroot (m : Fin 3) :
      (fiveNodeQuadraticFirstJet (Kc (m : ℕ))).eval alpha = 0 := by
    rw [← fiveNodeQuadraticFirstJet_eval (hKmono (m : ℕ))
      (fun j ↦ (hKdiff ⟨m, by omega⟩ j).differentiableAt (by norm_num))]
    have heq : (fun s ↦ (Kc (m : ℕ) s).eval alpha) =
        fun _ ↦ (0 : ℝ) := by
      funext s
      simp [Kc, Lr]
    rw [heq, deriv_const]
  have hfirst₀ := hfirstRaw 0 (by omega)
  have hfirst₁ := hfirstRaw 1 (by omega)
  have hhalf₀ := hhalfRaw 0 (by omega)
  have hhalf₁ := hhalfRaw 1 (by omega)
  have hhalf₂ := hhalfRaw 2 (by omega)
  norm_num at hfirst₀ hfirst₁ hhalf₀ hhalf₁ hhalf₂
  have hA0 := hAbase (0 : Fin 4)
  have hA1 := hAbase (1 : Fin 4)
  have hA2 := hAbase (2 : Fin 4)
  have hA3 := hAbase (3 : Fin 4)
  norm_num at hA0 hA1 hA2 hA3
  rw [hA0, hA1] at hfirst₀
  rw [hA1, hA2, hp₂] at hfirst₁
  have hfirstZero : Polynomial.C C * k₀ + Kbar * (p * Q + P * q) =
      D * u₀ + Polynomial.C e₁ * Kbar + Polynomial.C C * k₁ := by
    dsimp only [k₀, k₁, p, q, u₀, e₁]
    linear_combination hfirst₀ - fiveNodeQuadraticFirstJet (Kc 0) *
      hfixedOrdinary
  have hfirstOne : Polynomial.C C * k₁ + Kbar * (p * Q + P * q) =
      D * u₁ + Polynomial.C e₂ * Kbar + Polynomial.C C * k₂ := by
    dsimp only [k₁, k₂, p, q, u₁, e₂]
    have hfixedOrdinaryComm : Q * P = D + Polynomial.C C := by
      simpa only [mul_comm] using hfixedOrdinary
    linear_combination hfirst₁ - fiveNodeQuadraticFirstJet (Kc 1) *
      hfixedOrdinaryComm
  rw [hA0, hA1] at hhalf₀
  rw [hA1, hA2, hp₂] at hhalf₁
  rw [hA2, hA3, hp₂, hp₃] at hhalf₂
  have hresponse := fiveNode_arbitraryTangent_threePhase_halfNormalResponse_eval
    (P := P) (Q := Q) (D5 := D5) (u₀ := u₀) (u₁ := u₁)
    (p := p) (q := q) (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
    (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
    (ell₀ := ell₀) (ell₁ := ell₁) (ell₂ := ell₂) (ell₃ := ell₃)
    (C := C) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃)
    (eta₁ := eta₁) (eta₂ := eta₂) (eta₃ := eta₃)
    (alpha := alpha) (theta := theta)
    (by simpa [P] using threeStepWeightPolynomial_isMonicOfDegree mu w)
    (by simpa [Q] using threeStepWeightPolynomial_isMonicOfDegree mu v)
    hD5 hH.ne' (by simpa [theta] using hgap)
    (fiveNodeAffineFirstJet_natDegree_le_one (U 0))
    (fiveNodeAffineFirstJet_natDegree_le_one (U 1))
    (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 0))
    (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 1))
    (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 2))
    (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 3))
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 0))
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 1))
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 2))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (Kc 0))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (Kc 1))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (Kc 2))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (Kc 3))
    (by simpa [D, Lr] using hfixedOrdinary)
    (hkroot (0 : Fin 3)) (hkroot (1 : Fin 3)) (hkroot (2 : Fin 3))
    (by simpa [Kbar, D, Lr, Mr] using hfirstZero)
    (by simpa [Kbar, D, Lr, Mr] using hfirstOne)
    he₂ he₃
    (by simpa [ell₀, x₀, x₁, k₀, p, q, a₀, e₁, eta₁,
      ell₁, Kbar, D, Lr, Mr] using hhalf₀)
    (by simpa [ell₁, x₁, x₂, k₁, p, q, a₁, e₂, eta₂,
      ell₂, Kbar, D, Lr, Mr] using hhalf₁)
    (by simpa [ell₂, x₂, x₃, k₂, p, q, a₂, e₃, eta₃,
      ell₃, Kbar, D, Lr, Mr] using hhalf₂)
  have hdeltaDeg : (k₁ - k₀).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 1))
        (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 0)))
  have hdeltaRoot : (k₁ - k₀).eval alpha = 0 := by
    dsimp only [k₁, k₀]
    have hkroot₁ := hkroot (1 : Fin 3)
    have hkroot₀ := hkroot (0 : Fin 3)
    norm_num at hkroot₁ hkroot₀
    rw [Polynomial.eval_sub, hkroot₁, hkroot₀, sub_self]
  have hdelta : k₁ - k₀ =
      Polynomial.C ((k₁ - k₀).coeff 1) * Lr := by
    calc
      k₁ - k₀ = Polynomial.C ((k₁ - k₀).coeff 1) *
            (Polynomial.X - Polynomial.C alpha) +
          Polynomial.C ((k₁ - k₀).eval alpha) :=
        affinePolynomial_eq_slope_mul_X_sub_add_eval hdeltaDeg alpha
      _ = Polynomial.C ((k₁ - k₀).coeff 1) * Lr := by
        rw [hdeltaRoot]
        simp [Lr]
  have hshearEval : C * (k₁ - k₀).eval theta =
      -((theta - alpha) * D5.eval theta * u₀.eval theta) := by
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval theta) hfirstZero
    simp [Kbar, Mr, D, Lr] at he
    rw [Polynomial.eval_sub]
    linear_combination -he
  have hshear : C * (k₁ - k₀).coeff 1 =
      -D5.eval theta * u₀.eval theta := by
    rw [hdelta] at hshearEval
    simp [Lr] at hshearEval
    have hne : theta - alpha ≠ 0 := sub_ne_zero.mpr hgap.symm
    apply mul_left_cancel₀ hne
    calc
      (theta - alpha) * (C * (k₁ - k₀).coeff 1) =
          C * ((k₁ - k₀).coeff 1 * (theta - alpha)) := by ring
      _ = -((theta - alpha) * D5.eval theta * u₀.eval theta) :=
        by simpa only [Polynomial.coeff_sub] using hshearEval
      _ = (theta - alpha) * (-D5.eval theta * u₀.eval theta) := by ring
  have hDmonic : D.IsMonicOfDegree 6 := by
    simpa [D, Lr] using
      (Polynomial.isMonicOfDegree_X_sub_one alpha).mul hD5
  have hKmonic : Kbar.IsMonicOfDegree 2 := by
    simpa [Kbar, Lr, Mr] using
      (Polynomial.isMonicOfDegree_X_sub_one alpha).mul
        (Polynomial.isMonicOfDegree_X_sub_one theta)
  have hrec : k₂ - k₁ = k₁ - k₀ :=
    (sixNode_quadraticVariation_phaseAlgebra hH.ne' hDmonic hKmonic
      (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 0))
      (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 1))
      (fiveNodeQuadraticFirstJet_natDegree_le_one (Kc 2))
      hfirstZero hfirstOne).2
  have hk₂zero : (k₂ - k₀).coeff 1 =
      2 * (k₁ - k₀).coeff 1 := by
    have hc := congrArg (fun F : Polynomial ℝ ↦ F.coeff 1) hrec
    simp only [Polynomial.coeff_sub] at hc ⊢
    linarith
  have hpivotDiff (m : Fin 4) : DifferentiableAt ℝ
      (fun s ↦ fiveNodeCurrentRecoveryPivot mu (W (m : ℕ) s)) 0 := by
    exact ((contDiffAt_fiveNodeCurrentRecoveryPivot hmu
      (hdetPhase m) (henergyPhase m)).comp 0 (hWdiff m)).differentiableAt
        (by simp)
  have hgapJet₀ : k₀.coeff 1 =
      deriv (fun s ↦ alpha -
        fiveNodeCurrentRecoveryPivot mu (line s)) 0 := by
    have hraw := fiveNodeQuadraticFirstJet_recoveryGap alpha
      (hpivotDiff (0 : Fin 4))
    norm_num at hraw
    simpa [k₀, Kc, Lr, W, fiveNodeCanonicalWeightOrbit] using hraw
  have hgapJet₂ : k₂.coeff 1 =
      deriv (fun s ↦ alpha - fiveNodeCurrentRecoveryPivot mu
        (threeStepWeightReturn mu (line s))) 0 := by
    have hraw := fiveNodeQuadraticFirstJet_recoveryGap alpha
      (hpivotDiff (2 : Fin 4))
    norm_num at hraw
    simpa [k₂, Kc, Lr, W, fiveNodeCanonicalWeightOrbit,
      threeStepWeightReturn] using hraw
  have hgapShear :
      deriv (fun s ↦ alpha - fiveNodeCurrentRecoveryPivot mu
          (threeStepWeightReturn mu (line s))) 0 -
        deriv (fun s ↦ alpha - fiveNodeCurrentRecoveryPivot mu (line s)) 0 =
          2 * (k₁ - k₀).coeff 1 := by
    rw [← hgapJet₂, ← hgapJet₀]
    simpa only [Polynomial.coeff_sub] using hk₂zero
  constructor
  · change (a₂ - a₀).eval alpha =
      (k₁ - k₀).coeff 1 *
        (2 * u₀.eval alpha / (alpha - theta) -
          u₀.eval theta / (alpha - theta) *
            (P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha))
    exact hresponse
  · constructor
    · change C * (k₁ - k₀).coeff 1 = -D5.eval theta * u₀.eval theta
      exact hshear
    · change
        deriv (fun s ↦ alpha - fiveNodeCurrentRecoveryPivot mu
            (threeStepWeightReturn mu (line s))) 0 -
          deriv (fun s ↦ alpha - fiveNodeCurrentRecoveryPivot mu (line s)) 0 =
            2 * (k₁ - k₀).coeff 1
      exact hgapShear

/-- Collision-safe coefficient in an arbitrary probability
tangent. The coefficient is rank one in the intrinsic current-normal
differential; no pure factor-coordinate tangent, resultant, or separation
of the completion root from the retained nodes is used. -/
theorem
    fiveNodeContinuedTransverseQ_arbitraryTangent_halfSecond_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzsum : ∑ i : Fin 5, z i = 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
    let f : ℝ → ℝ := fun s ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (line s)) -
        fiveNodeContinuedTransverseQ mu alpha (line s)
    (2 : ℝ)⁻¹ * iteratedDeriv 2 f 0 =
      -(fiveNodeMissingRootCurvature
          (threeStepWeightPolynomial mu w)
          (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
          (fiveNodeCompletedNodalPolynomial mu alpha)
          (threeStepWeightEnergy mu w)
          (fiveNodeCurrentRecoveryPivot mu w) alpha *
        ((fderiv ℝ
          (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z) ^ 2 /
        |alpha - fiveNodeCurrentRecoveryPivot mu w| ^ 3) := by
  dsimp only
  let T : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightMap mu
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let v := T w
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let C := threeStepWeightEnergy mu w
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu v
  let D5 := Lagrange.nodal Finset.univ mu
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let U₀ : ℝ → Polynomial ℝ := fun s ↦
    fiveNodeContinuedFactorNormalPolynomial mu alpha (line s)
  let U₂ : ℝ → Polynomial ℝ := fun s ↦
    fiveNodeContinuedFactorNormalPolynomial mu alpha (R (line s))
  let K₀ : ℝ → Polynomial ℝ := fun s ↦
    (Polynomial.X - Polynomial.C alpha) *
      (Polynomial.X - Polynomial.C
        (fiveNodeCurrentRecoveryPivot mu (line s)))
  let K₁ : ℝ → Polynomial ℝ := fun s ↦
    (Polynomial.X - Polynomial.C alpha) *
      (Polynomial.X - Polynomial.C
        (fiveNodeCurrentRecoveryPivot mu (T (line s))))
  let u := fiveNodeAffineFirstJet U₀
  let c := (fiveNodeQuadraticFirstJet K₁ -
    fiveNodeQuadraticFirstJet K₀).coeff 1
  let u₀ : ℝ → ℝ := fun s ↦ (U₀ s).eval alpha
  let u₂ : ℝ → ℝ := fun s ↦ (U₂ s).eval alpha
  let g₀ : ℝ → ℝ := fun s ↦
    alpha - fiveNodeCurrentRecoveryPivot mu (line s)
  let g₂ : ℝ → ℝ := fun s ↦
    alpha - fiveNodeCurrentRecoveryPivot mu (R (line s))
  let g := alpha - theta
  let ratio := P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha
  let model : ℝ → ℝ := fun s ↦
    Real.sign g * (-u₂ s / g₂ s) - Real.sign g * (-u₀ s / g₀ s)
  let f : ℝ → ℝ := fun s ↦
    fiveNodeContinuedTransverseQ mu alpha (R (line s)) -
      fiveNodeContinuedTransverseQ mu alpha (line s)
  have hH : 0 < C := by
    simpa [C] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun F : ℝ[X] ↦ F.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul], zero_add] at hnode
    rw [threeStepWeightPolynomial_eval, hi, zero_mul] at hnode
    exact hH.ne' (by simpa [C] using hnode.symm)
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) (by simpa [C, v, T] using hH)
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  obtain ⟨_henergy, hreturn, _hpivot, hUw, _hUv⟩ :=
    fiveNode_continued_fixedSheet_base_coordinates hmu hw hsum hfixed
  have hRw : R w = w := by
    simpa only [R] using hreturn
  have hlineZero : line 0 = w := by
    funext i
    simp [line]
  have hlineDeriv : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hlineSmooth : ContDiffAt ℝ ⊤ line 0 := by
    rw [contDiffAt_pi]
    intro i
    dsimp [line]
    fun_prop
  have hRsmooth : ContDiffAt ℝ ⊤ R w := by
    simpa [R, v, T] using
      contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne'
  have hRlineSmooth : ContDiffAt ℝ ⊤ (R ∘ line) 0 := by
    have hout : ContDiffAt ℝ ⊤ R (line 0) := by
      rw [hlineZero]
      exact hRsmooth
    exact hout.comp 0 hlineSmooth
  have hU₀affine : ∀ᶠ s in nhds (0 : ℝ), (U₀ s).natDegree ≤ 1 :=
    Filter.Eventually.of_forall fun s ↦ by
      dsimp only [U₀]
      rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
      exact Polynomial.natDegree_linear_le
  have hU₂affine : ∀ᶠ s in nhds (0 : ℝ), (U₂ s).natDegree ≤ 1 :=
    Filter.Eventually.of_forall fun s ↦ by
      dsimp only [U₂]
      rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
      exact Polynomial.natDegree_linear_le
  have hU₀coeff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U₀ s).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_fiveNodeContinuedFactorNormalPolynomial_coeff
      hmu alpha hdet hH.ne' hdetv j
    have hout' : ContDiffAt ℝ ⊤
        (fun x ↦
          (fiveNodeContinuedFactorNormalPolynomial mu alpha x).coeff
            (j : ℕ)) (line 0) := by
      rw [hlineZero]
      exact hout
    exact (hout'.comp 0 hlineSmooth).of_le (by norm_num)
  have hU₂coeff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U₂ s).coeff (j : ℕ)) 0 := by
    have hout := contDiffAt_fiveNodeContinuedFactorNormalPolynomial_coeff
      hmu alpha hdet hH.ne' hdetv j
    have hout' : ContDiffAt ℝ ⊤
        (fun x ↦
          (fiveNodeContinuedFactorNormalPolynomial mu alpha x).coeff
            (j : ℕ)) ((R ∘ line) 0) := by
      rw [Function.comp_apply, hlineZero, hRw]
      exact hout
    exact (hout'.comp 0 hRlineSmooth).of_le (by norm_num)
  have hu₀smooth : ContDiffAt ℝ 2 u₀ 0 := by
    exact contDiffAt_affinePolynomialCurve_eval hU₀affine hU₀coeff alpha
  have hu₂smooth : ContDiffAt ℝ 2 u₂ 0 := by
    exact contDiffAt_affinePolynomialCurve_eval hU₂affine hU₂coeff alpha
  have hu₀zero : u₀ 0 = 0 := by
    dsimp only [u₀, U₀]
    rw [hlineZero, hUw]
    simp
  have hu₂zero : u₂ 0 = 0 := by
    dsimp only [u₂, U₂]
    rw [hlineZero, hRw, hUw]
    simp
  have hu₀first : deriv u₀ 0 = u.eval alpha := by
    simpa only [u₀, u] using
      (fiveNodeAffineFirstJet_eval hU₀affine
        (fun j ↦ (hU₀coeff j).differentiableAt (by norm_num)) alpha)
  have hUsmooth : ContDiffAt ℝ ⊤
      (fiveNodeContinuedFactorNormalAtMissingRoot mu alpha) w :=
    contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
      hmu alpha hdet hH.ne' hdetv
  have hnormalIncrementSmooth : DifferentiableAt ℝ
      (fun x ↦
        fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (R x) -
          fiveNodeContinuedFactorNormalAtMissingRoot mu alpha x) w := by
    have hUR : ContDiffAt ℝ ⊤
        ((fiveNodeContinuedFactorNormalAtMissingRoot mu alpha) ∘ R) w := by
      have hout : ContDiffAt ℝ ⊤
          (fiveNodeContinuedFactorNormalAtMissingRoot mu alpha) (R w) := by
        rw [hRw]
        exact hUsmooth
      exact hout.comp w hRsmooth
    exact (hUR.sub hUsmooth).differentiableAt (by simp)
  have hnormalIncrementFderiv :
      (fderiv ℝ (fun x ↦
        fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (R x) -
          fiveNodeContinuedFactorNormalAtMissingRoot mu alpha x) w) z = 0 := by
    simpa only [R] using
      fiveNodeContinuedFactorNormalAtMissingRoot_returnIncrement_fderiv_apply_eq_zero
        hmu alpha hw hsum heval hfixed
  have hnormalIncrementFirst : HasDerivAt
      (fun s ↦ u₂ s - u₀ s) 0 0 := by
    have hchain := hnormalIncrementSmooth.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hlineDeriv hlineZero.symm
    rw [hnormalIncrementFderiv] at hchain
    have heq : (fun s ↦ u₂ s - u₀ s) =
        (fun x ↦
          fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (R x) -
            fiveNodeContinuedFactorNormalAtMissingRoot mu alpha x) ∘ line := by
      funext s
      simp only [Function.comp_apply, u₂, u₀, U₂, U₀]
      rw [fiveNodeContinuedFactorNormalPolynomial_eval_missingRoot,
        fiveNodeContinuedFactorNormalPolynomial_eval_missingRoot]
    rw [heq]
    exact hchain
  have hu₀has : HasDerivAt u₀ (u.eval alpha) 0 := by
    rw [← hu₀first]
    exact hu₀smooth.differentiableAt (by norm_num) |>.hasDerivAt
  have hu₂has : HasDerivAt u₂ (u.eval alpha) 0 := by
    have hadd := hnormalIncrementFirst.add hu₀has
    have heq : u₂ =ᶠ[nhds 0] (fun s ↦ u₂ s - u₀ s) + u₀ :=
      Filter.Eventually.of_forall fun s ↦ by
        simp only [Pi.add_apply]
        ring
    simpa only [zero_add] using hadd.congr_of_eventuallyEq heq
  have hu₂first : deriv u₂ 0 = u.eval alpha := hu₂has.deriv
  have hresponseRaw :=
    fiveNode_regularArbitraryTangent_halfNormalReturnIncrement_eval
      hmu hw hsum hzsum hfixed hgap
  dsimp only at hresponseRaw
  have hnormalBridge :
      (sixNodeAffineHalfSecondJet U₂ -
          sixNodeAffineHalfSecondJet U₀).eval alpha =
        (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ u₂ s - u₀ s) 0 := by
    rw [Polynomial.eval_sub,
      sixNodeAffineHalfSecondJet_eval hU₂affine hU₂coeff alpha,
      sixNodeAffineHalfSecondJet_eval hU₀affine hU₀coeff alpha]
    rw [show (fun s ↦ u₂ s - u₀ s) = u₂ - u₀ by rfl,
      iteratedDeriv_sub hu₂smooth hu₀smooth]
    ring
  have hnormalResponse :
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ u₂ s - u₀ s) 0 =
        c * (2 * u.eval alpha / g - u.eval theta / g * ratio) := by
    rw [← hnormalBridge]
    simpa only [U₂, U₀, line, R, K₁, K₀, T, u, c, g, theta,
      ratio, P, Q, v] using hresponseRaw.1
  have hshear : C * c = -D5.eval theta * u.eval theta := by
    simpa only [C, c, K₁, K₀, T, line, D5, theta, u, U₀] using
      hresponseRaw.2.1
  have hgapResponse : deriv g₂ 0 - deriv g₀ 0 = 2 * c := by
    simpa only [g₂, g₀, c, K₁, K₀, T, R, line] using
      hresponseRaw.2.2
  have huTheta : u.eval theta =
      (fderiv ℝ
        (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z := by
    simpa only [u, U₀, line, theta] using
      fiveNodeAffineFirstJet_eval_currentPivot_eq_fderiv_currentNormal
        hmu alpha hdet hH.ne' hdetv hUw
  have hpivotSmooth : ContDiffAt ℝ ⊤
      (fiveNodeCurrentRecoveryPivot mu) w :=
    contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne'
  have hg₀smooth : ContDiffAt ℝ 2 g₀ 0 := by
    have hout : ContDiffAt ℝ 2
        (fun x ↦ alpha - fiveNodeCurrentRecoveryPivot mu x) (line 0) := by
      rw [hlineZero]
      exact (contDiffAt_const.sub hpivotSmooth).of_le (by norm_num)
    exact hout.comp 0 (hlineSmooth.of_le (by norm_num))
  have hg₂smooth : ContDiffAt ℝ 2 g₂ 0 := by
    have hout : ContDiffAt ℝ 2
        (fun x ↦ alpha - fiveNodeCurrentRecoveryPivot mu x)
          ((R ∘ line) 0) := by
      rw [Function.comp_apply, hlineZero, hRw]
      exact (contDiffAt_const.sub hpivotSmooth).of_le (by norm_num)
    exact hout.comp 0 (hRlineSmooth.of_le (by norm_num))
  have hg₀base : g₀ 0 = g := by simp [g₀, g, theta, line]
  have hg₂base : g₂ 0 = g := by
    simp [g₂, g, theta, line, hRw]
  have hgne : g ≠ 0 := by
    simpa [g, theta] using sub_ne_zero.mpr hgap
  have horiented := half_iteratedDeriv_two_orientedTransverseIncrement_of_common_first
    (g := g) (orientation := Real.sign g)
    (uFirst := u.eval alpha) (gapFirst := 2 * c)
    (normalHalf := c *
      (2 * u.eval alpha / g - u.eval theta / g * ratio))
    hu₀smooth hu₂smooth hg₀smooth hg₂smooth hg₀base hg₂base hgne
    hu₀zero hu₂zero hu₀first hu₂first hgapResponse hnormalResponse
  have hcancel := orientedTransverse_halfSecond_of_affineNormalResponse
    (g := g) (orientation := Real.sign g)
    (uAlpha := u.eval alpha) (uTheta := u.eval theta)
    (responseScale := c) (ratio := ratio)
    (normalHalf := c *
      (2 * u.eval alpha / g - u.eval theta / g * ratio))
    (gapFirst := 2 * c)
    (transverseHalf := (2 : ℝ)⁻¹ * iteratedDeriv 2 model 0)
    hgne rfl rfl (by simpa only [model] using horiented)
  have hc : c = -D5.eval theta * u.eval theta / C := by
    apply (eq_div_iff hH.ne').2
    simpa only [mul_comm] using hshear
  have hcancel' : (2 : ℝ)⁻¹ * iteratedDeriv 2 model 0 =
      Real.sign g * (-D5.eval theta * u.eval theta / C) *
        u.eval theta * ratio / g ^ 2 := by
    rw [hc] at hcancel
    exact hcancel
  have hintrinsic :=
    orientedTransverse_halfSecond_eq_neg_curvature_mul_sq_div_absGapCubed
      hgne hH.ne' hcancel'
  have hsign₀ : ∀ᶠ s in nhds (0 : ℝ), Real.sign (g₀ s) = Real.sign g := by
    rcases lt_or_gt_of_ne hgne with hneg | hpos
    · filter_upwards
        [hg₀smooth.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₀base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₀smooth.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₀base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hsign₂ : ∀ᶠ s in nhds (0 : ℝ), Real.sign (g₂ s) = Real.sign g := by
    rcases lt_or_gt_of_ne hgne with hneg | hpos
    · filter_upwards
        [hg₂smooth.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₂base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₂smooth.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₂base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hqeq : f =ᶠ[nhds 0] model := by
    filter_upwards [hsign₀, hsign₂] with s hs₀ hs₂
    unfold f model fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
    dsimp only [u₀, u₂, U₀, U₂, g₀, g₂, R]
    rw [fiveNodeContinuedFactorNormalPolynomial_eval_missingRoot,
      fiveNodeContinuedFactorNormalPolynomial_eval_missingRoot, hs₀, hs₂]
  have hcurvature :
      fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) C theta alpha =
        g * D5.eval theta / C * ratio := by
    simp only [fiveNodeMissingRootCurvature,
      fiveNodeCompletedNodalPolynomial_eq_lagrange,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    dsimp only [P, Q, C, theta, D5, g, ratio]
    ring
  rw [hqeq.iteratedDeriv_eq 2]
  rw [hintrinsic, ← hcurvature, huTheta]

/-- Hadamard-coefficient form of collision-safe square division for an arbitrary
probability tangent. -/
theorem
    fiveNodeContinuedTransverseQ_arbitraryTangent_hadamardCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzsum : ∑ i : Fin 5, z i = 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
    let f : ℝ → ℝ := fun s ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (line s)) -
        fiveNodeContinuedTransverseQ mu alpha (line s)
    secondOrderHadamardCoefficient f 0 1 0 =
      -(fiveNodeMissingRootCurvature
          (threeStepWeightPolynomial mu w)
          (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
          (fiveNodeCompletedNodalPolynomial mu alpha)
          (threeStepWeightEnergy mu w)
          (fiveNodeCurrentRecoveryPivot mu w) alpha *
        ((fderiv ℝ
          (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z) ^ 2 /
        |alpha - fiveNodeCurrentRecoveryPivot mu w| ^ 3) := by
  dsimp only
  rw [secondOrderHadamardCoefficient_zero_real_eq_half_iteratedDeriv]
  exact
    fiveNodeContinuedTransverseQ_arbitraryTangent_halfSecond_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
      hmu hw hsum hzsum hfixed hgap

/-- The intrinsic probability-chart coefficient is the same collision-safe
coefficient. This is the linear-restriction bridge needed by scalar
submersion square division. -/
theorem
    fiveNodeContinuedTransverseQ_probabilityChart_hadamardCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (z : FiveNodeProbabilityTangent) :
    secondOrderHadamardCoefficient
        (fun u : FiveNodeProbabilityTangent ↦
          fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu
                (fiveNodeProbabilityAffineChart w u)) -
            fiveNodeContinuedTransverseQ mu alpha
              (fiveNodeProbabilityAffineChart w u))
        0 z 0 =
      -(fiveNodeMissingRootCurvature
          (threeStepWeightPolynomial mu w)
          (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
          (fiveNodeCompletedNodalPolynomial mu alpha)
          (threeStepWeightEnergy mu w)
          (fiveNodeCurrentRecoveryPivot mu w) alpha *
        ((fderiv ℝ
          (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z.1) ^ 2 /
        |alpha - fiveNodeCurrentRecoveryPivot mu w| ^ 3) := by
  let T : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightMap mu
  let R : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightReturn mu
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let F : (Fin 5 → ℝ) → ℝ := fun x ↦ q (R x) - q x
  let fT : FiveNodeProbabilityTangent → ℝ := fun u ↦
    F (fiveNodeProbabilityAffineChart w u)
  let v := T w
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun G : ℝ[X] ↦ G.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul], zero_add] at hnode
    rw [threeStepWeightPolynomial_eval, hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) (by simpa [v, T] using hH)
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa only [R, v, T] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hRsmooth : ContDiffAt ℝ 2 R w := by
    simpa only [R, v, T] using
      (contDiffAt_threeStepWeightReturn mu
        hdet hH.ne' hdetv hJ.ne').of_le (by norm_num)
  have hqsmooth : ContDiffAt ℝ 2 q w := by
    simpa only [q] using
      (contDiffAt_fiveNodeContinuedTransverseQ
        hmu hdet hH.ne' hdetv hgap).of_le (by norm_num)
  have hqRsmooth : ContDiffAt ℝ 2 (q ∘ R) w := by
    have hout : ContDiffAt ℝ 2 q (R w) := by
      rw [hreturn]
      exact hqsmooth
    exact hout.comp w hRsmooth
  have hFsmooth : ContDiffAt ℝ 2 F w := by
    simpa only [F, Function.comp_def] using hqRsmooth.sub hqsmooth
  have hchartSmooth : ContDiffAt ℝ 2
      (fiveNodeProbabilityAffineChart w) 0 := by
    have hconst : ContDiff ℝ ⊤
        (fun _ : FiveNodeProbabilityTangent ↦ w) := contDiff_const
    have hsubtype : ContDiff ℝ ⊤
        (fun u : FiveNodeProbabilityTangent ↦ (u.1 : Fin 5 → ℝ)) :=
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.contDiff
    change ContDiffAt ℝ 2
      (fun u : FiveNodeProbabilityTangent ↦ w + u.1) 0
    exact (hconst.add hsubtype).contDiffAt.of_le (by norm_num)
  have hfTsmooth : ContDiffAt ℝ 2 fT 0 := by
    have houter : ContDiffAt ℝ 2 F
        (fiveNodeProbabilityAffineChart w 0) := by
      rw [fiveNodeProbabilityAffineChart_zero]
      exact hFsmooth
    exact houter.comp 0 hchartSmooth
  let L : ℝ →L[ℝ] FiveNodeProbabilityTangent :=
    ContinuousLinearMap.toSpanSingleton ℝ z
  have hrestrict :=
    secondOrderHadamardCoefficient_comp_continuousLinearMap_zero
      (f := fT) L hfTsmooth (1 : ℝ)
  have hLone : L (1 : ℝ) = z := by
    simp [L]
  have hweight (s : ℝ) : fiveNodeProbabilityAffineChart w (L s) =
      (fun i ↦ w i + s * z.1 i) := by
    funext i
    simp [fiveNodeProbabilityAffineChart, L, smul_eq_mul]
  have hline : (fun s : ℝ ↦ fT (L s)) = fun s ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (fun i ↦ w i + s * z.1 i)) -
        fiveNodeContinuedTransverseQ mu alpha
          (fun i ↦ w i + s * z.1 i) := by
    funext s
    simp only [fT, F, q, R]
    rw [hweight]
  rw [hline, hLone] at hrestrict
  rw [← hrestrict]
  exact
    fiveNodeContinuedTransverseQ_arbitraryTangent_hadamardCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
      hmu hw hsum (by simpa [fiveNodeWeightSumLinear] using z.property)
        hfixed hgap

/-! ## Stable comparison with the boundary-regular conormal -/

/-- At a positive fixed pair, the collision-safe current-pivot normal and
the canonical regular normal have proportional differentials. The displayed
factor is the intrinsic moment/pivot scale before its recovered-pair
simplification. Keeping this identity at the level of differentials is what
allows the endpoint conormal direction to be. -/
theorem
    fderiv_fiveNodeContinuedFactorNormalAtCurrentPivot_eq_momentScale_smul_canonical
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w)) :
    fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w =
      (threeStepWeightEnergy mu (threeStepWeightMap mu w) /
          fiveNodeMomentCurvature mu w
            (fiveNodeCurrentRecoveryPivot mu w) /
          (Lagrange.nodal Finset.univ mu).eval
            (fiveNodeCurrentRecoveryPivot mu w)) •
        fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w := by
  let normal := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let canonical := fiveNodeCanonicalRegularNormal mu
  let theta := fiveNodeCurrentRecoveryPivot mu
  let curvature : (Fin 5 → ℝ) → ℝ := fun x ↦
    fiveNodeMomentCurvature mu x (theta x)
  let partnerEnergy : (Fin 5 → ℝ) → ℝ := fun x ↦
    threeStepWeightEnergy mu (threeStepWeightMap mu x)
  let D := Lagrange.nodal Finset.univ mu
  let nodalValue : (Fin 5 → ℝ) → ℝ := fun x ↦ D.eval (theta x)
  let scale : (Fin 5 → ℝ) → ℝ := fun x ↦
    partnerEnergy x / curvature x / nodalValue x
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) :
      threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i),
      hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  let v := threeStepWeightMap mu w
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetNext : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have htheta : theta w = fiveNodePivot mu w :=
    fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw
  have hgap (i : Fin 5) : mu i - theta w ≠ 0 := by
    intro hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [show mu i - fiveNodePivot mu w = mu i - theta w by rw [htheta],
      hzero] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hcurvaturePos : 0 < curvature w := by
    have hterm (i : Fin 5) : 0 < w i / (mu i - theta w) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hgap i))
    dsimp only [curvature, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le)
        (Finset.mem_univ 0))
  have hDvalue : nodalValue w ≠ 0 := by
    dsimp only [nodalValue]
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hgap i)).symm
  have hthetaSmooth : ContDiffAt ℝ ⊤ theta w := by
    simpa only [theta] using
      contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne'
  have hcurvatureSmooth : ContDiffAt ℝ ⊤ curvature w := by
    dsimp only [curvature, fiveNodeMomentCurvature]
    apply ContDiffAt.sum
    intro i _
    have hcoord : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x i) w :=
      contDiffAt_apply ℝ (fun _ ↦ ℝ) i w
    have hden : ContDiffAt ℝ ⊤ (fun x ↦ mu i - theta x) w :=
      contDiffAt_const.sub hthetaSmooth
    exact hcoord.div (hden.pow 2) (pow_ne_zero 2 (hgap i))
  have hmapSmooth : ContDiffAt ℝ ⊤ (threeStepWeightMap mu) w :=
    contDiffAt_threeStepWeightMap mu hdet hH.ne'
  have hpartnerEnergySmooth : ContDiffAt ℝ ⊤ partnerEnergy w := by
    have houter := contDiffAt_threeStepWeightEnergy mu hdetNext
    simpa only [partnerEnergy, v, Function.comp_def] using
      houter.comp w hmapSmooth
  have hnodalValueSmooth : ContDiffAt ℝ ⊤ nodalValue w := by
    have houter : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ D.eval t) (theta w) := by
      simpa [Polynomial.aeval_def] using
        (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) D ⊤).contDiffAt
    simpa only [nodalValue, Function.comp_def] using
      houter.comp w hthetaSmooth
  have hscaleSmooth : ContDiffAt ℝ ⊤ scale w := by
    dsimp only [scale]
    exact (hpartnerEnergySmooth.div hcurvatureSmooth hcurvaturePos.ne').div
      hnodalValueSmooth hDvalue
  have hnormalSmooth : ContDiffAt ℝ ⊤ normal w := by
    simpa only [normal, v] using
      contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot
        alpha hdet hH.ne' hdetNext
  have hcanonicalSmooth : ContDiffAt ℝ ⊤ canonical w := by
    simpa only [canonical] using
      contDiffAt_fiveNodeCanonicalRegularNormal hdet
        (by simpa only [threeStepWeightPolynomial_eval] using heval)
  have hcurrentZero : normal w = 0 := by
    dsimp only [normal]
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
      fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hcanonicalZero : canonical w = 0 := by
    dsimp only [canonical]
    rw [fiveNodeCanonicalRegularNormal_eq_momentNormal hmu hw
      (by simpa only [threeStepWeightPolynomial_eval] using heval)]
    exact
      (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
        hmu alpha hw heval).1 (by simpa only [normal] using hcurrentZero)
  have hpositiveEventually : ∀ᶠ x in nhds w, ∀ i, 0 < x i := by
    exact Filter.eventually_all.mpr fun i ↦ by
      have hi : ContinuousAt (fun x : Fin 5 → ℝ ↦ x i) w :=
        (contDiffAt_apply ℝ (fun _ ↦ ℝ) (n := 1) i w).continuousAt
      exact hi.tendsto.eventually (eventually_gt_nhds (hw i))
  have hevalEventually : ∀ᶠ x in nhds w,
      ∀ i, threeStepWeightEval mu x (mu i) ≠ 0 := by
    exact Filter.eventually_all.mpr fun i ↦
      (contDiffAt_threeStepWeightEval mu hdet (mu i)).continuousAt.tendsto.eventually
        (eventually_ne_nhds (heval i))
  have hnormalEq : normal =ᶠ[nhds w] fun x ↦ scale x * canonical x := by
    filter_upwards [hpositiveEventually, hevalEventually] with x hxpos hxeval
    have hpivotX := fiveNodeCurrentRecoveryPivot_eq_pivot hmu hxpos
    have hnormalX :=
      fiveNodeContinuedFactorNormalAtCurrentPivot_eq_pivotDisplacement
        hmu alpha hxpos hxeval
    have hcanonicalX :=
      fiveNodeCanonicalRegularNormal_eq_momentNormal hmu hxpos
        (by simpa only [threeStepWeightPolynomial_eval] using hxeval)
    dsimp only [normal, scale, partnerEnergy, curvature, nodalValue,
      canonical, theta, D]
    rw [hnormalX, hcanonicalX, hpivotX]
    unfold fiveNodePivotDisplacement
    ring
  have hprodDeriv :=
    hscaleSmooth.differentiableAt (by simp) |>.hasFDerivAt.mul
      (hcanonicalSmooth.differentiableAt (by simp) |>.hasFDerivAt)
  have hprodDeriv' : HasFDerivAt (scale * canonical)
      (scale w • fderiv ℝ canonical w) w := by
    simpa only [hcanonicalZero, zero_smul, add_zero] using hprodDeriv
  have hnormalDeriv : HasFDerivAt normal
      (scale w • fderiv ℝ canonical w) w :=
    hprodDeriv'.congr_of_eventuallyEq hnormalEq
  have hderivEq : fderiv ℝ normal w =
      scale w • fderiv ℝ canonical w := by
    exact (hnormalSmooth.differentiableAt (by simp) |>.hasFDerivAt).unique
      hnormalDeriv
  simpa only [normal, canonical, scale, partnerEnergy, curvature,
    nodalValue, theta, D, v] using hderivEq

/-- Recovered-pair form of the preceding differential comparison.  The
apparently singular product of moment curvature and nodal evaluation
collapses to the endpoint-stable value `-H / Q(theta)`. -/
theorem
    fderiv_fiveNodeContinuedFactorNormalAtCurrentPivot_eq_neg_energy_div_partnerEval_smul_canonical
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H)
    (hfactor : P * Q - Polynomial.C H =
      Lagrange.nodal Finset.univ mu * (Polynomial.X - Polynomial.C alpha))
    (hrec : ∀ i,
      w i = fiveNodeNodalWeight mu i * (mu i - theta) * Q.eval (mu i)) :
    fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w =
      (-H / Q.eval theta) •
        fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w := by
  obtain ⟨hPcanonical, henergy, hQcanonical, hproduct, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hmu hw hP hQ hH
      hfactor hrec
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hH.ne' hi.symm
  have hmap := fiveNode_threeStepWeightPolynomial_map_eq_unnormalized
    hmu hw (by
      intro i
      rw [hPcanonical]
      exact hPne i)
  have hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w) := by
    rw [hPcanonical, hmap, hQcanonical, henergy]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    exact sub_eq_iff_eq_add.mp hfactor
  have htheta : fiveNodeCurrentRecoveryPivot mu w = theta :=
    fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
      hmu hw hP hQ hH hfactor hrec
  have hgap : ∀ i : Fin 5, theta ≠ mu i :=
    fiveNode_positive_recovery_parameter_ne_nodes hw hrec
  have hDtheta :
      (Lagrange.nodal Finset.univ mu).eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact hgap i
  have hcurvature : fiveNodeMomentCurvature mu w theta =
      -Q.eval theta / (Lagrange.nodal Finset.univ mu).eval theta := by
    unfold fiveNodeMomentCurvature
    calc
      ∑ i : Fin 5, w i / (mu i - theta) ^ 2 =
          ∑ i : Fin 5,
            fiveNodeNodalWeight mu i * Q.eval (mu i) /
              (mu i - theta) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hrec i]
        have hne : mu i - theta ≠ 0 :=
          sub_ne_zero.mpr (hgap i).symm
        field_simp [hne]
      _ = -Q.eval theta /
          (Lagrange.nodal Finset.univ mu).eval theta := by
        exact fiveNode_nodalWeight_eval_div_sub_sum hmu hgap
          (by rw [hQ.natDegree_eq]; omega)
  have hcurvaturePos : 0 < fiveNodeMomentCurvature mu w theta := by
    have hterm (i : Fin 5) : 0 < w i / (mu i - theta) ^ 2 := by
      exact div_pos (hw i)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (hgap i).symm))
    unfold fiveNodeMomentCurvature
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le)
        (Finset.mem_univ 0))
  have hQtheta : Q.eval theta ≠ 0 := by
    intro hz
    rw [hz, neg_zero, zero_div] at hcurvature
    exact hcurvaturePos.ne' hcurvature
  have henergyMap :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) = H := by
    have henergyNe : threeStepWeightEnergy mu w ≠ 0 := by
      rw [henergy]
      exact hH.ne'
    rw [fiveNode_threeStepWeightEnergy_map_eq_of_regular_fixedSheet
      henergyNe hsum hfixed, henergy]
  rw [fderiv_fiveNodeContinuedFactorNormalAtCurrentPivot_eq_momentScale_smul_canonical
    hmu hw hfixed]
  rw [htheta, henergyMap, hcurvature]
  congr 1
  field_simp [hQtheta, hDtheta]

/-- The radial derivative of the canonical regular normal vanishes at every
regular zero, including a regular boundary point with one zero weight. -/
theorem fderiv_fiveNodeCanonicalRegularNormal_radial_eq_zero_of_regular
    {mu w : Fin 5 → ℝ}
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (heval : ∀ i,
      (threeStepWeightPolynomial mu w).eval (mu i) ≠ 0)
    (hzero : fiveNodeCanonicalRegularNormal mu w = 0) :
    (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) w = 0 := by
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * w i
  have hline : HasDerivAt line w 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (w i)) using 1
    simp
  have hdiff : DifferentiableAt ℝ
      (fiveNodeCanonicalRegularNormal mu) w :=
    (contDiffAt_fiveNodeCanonicalRegularNormal hdet heval).differentiableAt
      (by simp)
  have hcomp : HasDerivAt
      (fun s ↦ fiveNodeCanonicalRegularNormal mu (line s))
      ((fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) w) 0 := by
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
  have hcpos : ∀ᶠ s in nhds (0 : ℝ), 0 < 1 + s := by
    filter_upwards
      [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    linarith
  have heq :
      (fun s ↦ fiveNodeCanonicalRegularNormal mu (line s)) =ᶠ[nhds 0]
        (fun _ ↦ 0) := by
    filter_upwards [hcpos] with s hs
    have hmatrix : finiteMomentGram 3 mu
        (fun i ↦ (1 + s) * w i) =
        (1 + s) • finiteMomentGram 3 mu w := by
      ext j k
      unfold finiteMomentGram
      change (∑ i, (1 + s) * w i * mu i ^ ((j : ℕ) + (k : ℕ))) =
        (1 + s) * ∑ i, w i * mu i ^ ((j : ℕ) + (k : ℕ))
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hdetScaled :
        (finiteMomentGram 3 mu (fun i ↦ (1 + s) * w i)).det ≠ 0 := by
      rw [hmatrix, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hs.ne') hdet
    have hlineEq : line s = fun i ↦ (1 + s) * w i := by
      funext i
      dsimp [line]
      ring
    rw [hlineEq, fiveNodeCanonicalRegularNormal_const_mul
      hs.ne' hdet hdetScaled, hzero, mul_zero]
  have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) 0
  exact (hcomp.congr_of_eventuallyEq heq.symm).unique hconst

/-- A retained zero weight stays exactly zero in the finite-external
returned core.  Consequently every external first variation is tangent to
that face. -/
theorem fiveNodeExternalReturnedCoreRescaled_apply_eq_zero_of_weight_eq_zero
    {kappa : Type*} [Fintype kappa] [DecidableEq kappa]
    {mu w : Fin 5 → ℝ} (eta : kappa → ℝ) (C0 : ℝ)
    {j : Fin 5} (hzero : w j = 0) (E : kappa → ℝ) :
    fiveNodeExternalReturnedCoreRescaled mu eta w C0 E j = 0 := by
  unfold fiveNodeExternalReturnedCoreRescaled
    fiveNodeExternalReturnedCoreShape fiveNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  simp [fiveNodeExternalAmbientWeight, hzero]

/-- A nonzero finite-external conormal at a regular boundary fixed point
produces normalized probability tangents for the face coordinate and the
canonical normal coordinate.  The normal tangent remains in the zero-weight
face; radial subtraction enforces the probability constraint without
changing the conormal derivative. -/
theorem
    fiveNodeCanonicalRegularNormal_exists_probabilityPair_of_externalConormal
    {kappa : Type*} [Fintype kappa] [DecidableEq kappa]
    {mu w : Fin 5 → ℝ} (eta : kappa → ℝ) {C0 : ℝ}
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (heval : ∀ i,
      (threeStepWeightPolynomial mu w).eval (mu i) ≠ 0)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hnormalZero : fiveNodeCanonicalRegularNormal mu w = 0)
    {j : Fin 5} (hwj : w j = 0)
    (hC0 : C0 ≠ 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial mu w).eval (mu i) *
        (threeStepWeightPolynomial mu
          (threeStepUnnormalizedNextWeight mu w)).eval (mu i) = C0)
    (hregular : FiveNodeExternalReturnedJointRegular
      mu eta C0 (w, 0))
    (k : kappa)
    (hconormal :
      (fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormalJoint
          mu eta C0) (w, 0))
          (fiveNodeExternalJointDirection k) ≠ 0) :
    ∃ vS vN : FiveNodeProbabilityTangent,
      vS.1 j = 1 ∧ vN.1 j = 0 ∧
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vS.1 = 0 ∧
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vN.1 = 1 := by
  let external : kappa → ℝ := Pi.single k 1
  let core : (kappa → ℝ) → Fin 5 → ℝ := fun E ↦
    fiveNodeExternalReturnedCoreRescaled mu eta w C0 E
  let normal := fiveNodeCanonicalRegularNormal mu
  let embed : (kappa → ℝ) → FiveNodeExternalReturnPoint kappa :=
    fun E ↦ (w, E)
  have hembed : ContDiffAt ℝ ⊤ embed 0 := by
    dsimp only [embed]
    fun_prop
  have hcoreSmooth : ContDiffAt ℝ ⊤ core 0 := by
    have hjoint :=
      contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
        mu eta C0 hregular
    have hcomp := hjoint.comp (0 : kappa → ℝ) hembed
    simpa only [core, embed,
      fiveNodeExternalReturnedCoreRescaledJoint, Function.comp_def] using hcomp
  have hcoreZero : core 0 = w := by
    simpa only [core] using
      fiveNodeExternalReturnedCoreRescaled_zero_of_product hC0 hproduct
  let zRaw : Fin 5 → ℝ := (fderiv ℝ core 0) external
  have hzRawj : zRaw j = 0 := by
    have hcomponent : (fun E ↦ core E j) = fun _ ↦ (0 : ℝ) := by
      funext E
      exact fiveNodeExternalReturnedCoreRescaled_apply_eq_zero_of_weight_eq_zero
        eta C0 hwj E
    have hactual := hasFDerivAt_pi'.1
      (hcoreSmooth.differentiableAt (by simp) |>.hasFDerivAt) j
    have hzeroDeriv : HasFDerivAt (fun _ : kappa → ℝ ↦ (0 : ℝ)) 0 0 :=
      hasFDerivAt_const (𝕜 := ℝ) (x := (0 : kappa → ℝ)) 0
    rw [hcomponent] at hactual
    have heq := hactual.unique hzeroDeriv
    have happ := congrArg (fun L : (kappa → ℝ) →L[ℝ] ℝ ↦
      L external) heq
    change ((fderiv ℝ core 0) external) j = 0 at happ
    simpa only [zRaw] using happ
  have hnormalSmooth : ContDiffAt ℝ ⊤ normal w := by
    simpa only [normal] using
      contDiffAt_fiveNodeCanonicalRegularNormal hdet heval
  have hsliceDerivative :
      (fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormal mu eta w C0) 0)
          external =
        (fderiv ℝ normal w) zRaw := by
    have hnormalSmoothCore : ContDiffAt ℝ ⊤ normal (core 0) := by
      rw [hcoreZero]
      exact hnormalSmooth
    have hchain := congrArg
      (fun L : (kappa → ℝ) →L[ℝ] ℝ ↦ L external)
      (fderiv_comp (0 : kappa → ℝ)
        (hnormalSmoothCore.differentiableAt (by simp))
        (hcoreSmooth.differentiableAt (by simp)))
    rw [ContinuousLinearMap.comp_apply] at hchain
    change (fderiv ℝ (normal ∘ core) 0) external =
      (fderiv ℝ normal (core 0)) zRaw at hchain
    rw [hcoreZero] at hchain
    have hfun :
        fiveNodeExternalReturnedRescaledRegularNormal mu eta w C0 =
          normal ∘ core := by
      rfl
    rw [hfun]
    exact hchain
  have hfixedPartial :=
    fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
      mu eta C0 w 0 hregular k
  have hzRawNormal : (fderiv ℝ normal w) zRaw ≠ 0 := by
    rw [← hsliceDerivative, ← hfixedPartial]
    simpa only [external] using hconormal
  have hradial : (fderiv ℝ normal w) w = 0 := by
    simpa only [normal] using
      fderiv_fiveNodeCanonicalRegularNormal_radial_eq_zero_of_regular
        hdet heval hnormalZero
  let mass := ∑ i : Fin 5, zRaw i
  let z0 : Fin 5 → ℝ := zRaw - mass • w
  have hz0sum : ∑ i : Fin 5, z0 i = 0 := by
    dsimp only [z0]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hsum]
    dsimp only [mass]
    ring
  have hz0j : z0 j = 0 := by
    simp only [z0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hzRawj, hwj,
      mul_zero, sub_zero]
  have hz0Normal : (fderiv ℝ normal w) z0 ≠ 0 := by
    have heq : (fderiv ℝ normal w) z0 =
        (fderiv ℝ normal w) zRaw := by
      dsimp only [z0]
      rw [map_sub, map_smul, hradial, smul_eq_mul, mul_zero, sub_zero]
    rw [heq]
    exact hzRawNormal
  let z : FiveNodeProbabilityTangent := ⟨z0, by
    change ∑ i : Fin 5, z0 i = 0
    exact hz0sum⟩
  let normalValue := (fderiv ℝ normal w) z.1
  have hnormalValue : normalValue ≠ 0 := by
    simpa only [normalValue, z] using hz0Normal
  let vN : FiveNodeProbabilityTangent := normalValue⁻¹ • z
  have hvNj : vN.1 j = 0 := by
    simp only [vN, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, z, hz0j,
      mul_zero]
  have hvNNormal : (fderiv ℝ normal w) vN.1 = 1 := by
    change (fderiv ℝ normal w) (normalValue⁻¹ • z.1) = 1
    rw [map_smul]
    change normalValue⁻¹ * normalValue = 1
    exact inv_mul_cancel₀ hnormalValue
  let faceRaw : Fin 5 → ℝ := Pi.single j 1 - w
  have hfaceRawSum : ∑ i : Fin 5, faceRaw i = 0 := by
    dsimp only [faceRaw]
    simp only [Pi.sub_apply]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  let face : FiveNodeProbabilityTangent := ⟨faceRaw, by
    change ∑ i : Fin 5, faceRaw i = 0
    exact hfaceRawSum⟩
  have hfacej : face.1 j = 1 := by
    simp [face, faceRaw, hwj]
  let faceNormal := (fderiv ℝ normal w) face.1
  let vS : FiveNodeProbabilityTangent := face - faceNormal • vN
  have hvSj : vS.1 j = 1 := by
    simp only [vS, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, hfacej, hvNj, mul_zero, sub_zero]
  have hvSNormal : (fderiv ℝ normal w) vS.1 = 0 := by
    change (fderiv ℝ normal w)
      (face.1 - faceNormal • vN.1) = 0
    rw [map_sub, map_smul, hvNNormal]
    change faceNormal - faceNormal * 1 = 0
    ring
  exact ⟨vS, vN, hvSj, hvNj, hvSNormal, hvNNormal⟩

/-! ## One-sided endpoint square division -/

/-- A continuous germ which vanishes on the strictly positive side of its
last coordinate also vanishes on the zero face.  Continuity is required on
a whole neighborhood, as supplied below by the `C³` return germ. -/
private theorem eventually_eq_zero_on_zero_face_of_positive_side
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × ℝ → ℝ} {p₀ : P}
    (hg : ∀ᶠ x in nhds (p₀, 0), ContinuousAt g x)
    (hpos : ∀ᶠ x in nhds (p₀, 0), 0 < x.2 → g x = 0) :
    ∀ᶠ p in nhds p₀, g (p, 0) = 0 := by
  rcases mem_nhds_iff.mp hpos with ⟨U, hUSub, hUOpen, hbaseU⟩
  have hUNhds : U ∈ nhds (p₀, (0 : ℝ)) := hUOpen.mem_nhds hbaseU
  have hinsert : Tendsto (fun p : P ↦ (p, (0 : ℝ)))
      (nhds p₀) (nhds (p₀, 0)) := by
    have hc : ContinuousAt (fun p : P ↦ (p, (0 : ℝ))) p₀ := by
      fun_prop
    simpa using hc.tendsto
  have hUFace := hinsert.eventually hUNhds
  have hgFace := hinsert.eventually hg
  filter_upwards [hUFace, hgFace] with p hpU hgp
  let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let v : ℕ → P × ℝ := fun n ↦ (p, t n)
  have ht : Tendsto t atTop (nhds 0) := by
    simpa only [t, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hv : Tendsto v atTop (nhds (p, 0)) :=
    tendsto_const_nhds.prodMk_nhds ht
  have hzeroAlong : ∀ᶠ n in atTop, g (v n) = 0 := by
    have hvMem : ∀ᶠ n in atTop, v n ∈ U :=
      hv.eventually (hUOpen.mem_nhds hpU)
    filter_upwards [hvMem] with n hn
    exact hUSub hn (by
      dsimp only [v, t]
      positivity)
  have hlim : Tendsto (fun n ↦ g (v n)) atTop (nhds (g (p, 0))) :=
    hgp.tendsto.comp hv
  have hlimZero : Tendsto (fun n ↦ g (v n)) atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    exact hzeroAlong.mono fun _ hn ↦ hn.symm
  exact tendsto_nhds_unique hlim hlimZero

/-- Coordinate form of the endpoint Hadamard normal form.  The first real
coordinate `s` is the nonnegative face mass and the last coordinate `z` is
the canonical normal.  The fixed sheet is only assumed for `s > 0`; its
zero-endpoint first jet follows by continuity, while exact face vanishing
supplies the additional factor `s`. -/
private theorem exists_continuousAt_face_mul_sq_factor_last_two_of_oneSided
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {f : (P × ℝ) × ℝ → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ 3 f ((p₀, 0), 0))
    (hfixed : ∀ᶠ x in nhds ((p₀, 0), 0),
      0 < x.1.2 → x.2 = 0 → f x = 0 ∧ fderiv ℝ f x = 0)
    (hface : ∀ᶠ x in nhds ((p₀, 0), 0),
      x.1.2 = 0 → f x = 0) :
    ∃ coefficient unit : (P × ℝ) × ℝ → ℝ,
      ContinuousAt coefficient ((p₀, 0), 0) ∧
      ContinuousAt unit ((p₀, 0), 0) ∧
      (∀ᶠ x in nhds ((p₀, 0), 0), ContinuousAt coefficient x) ∧
      (∀ᶠ x in nhds ((p₀, 0), 0),
        coefficient x = x.1.2 * unit x) ∧
      ∀ᶠ x in nhds ((p₀, 0), 0),
        0 ≤ x.1.2 → f x = x.2 ^ 2 * coefficient x := by
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  let insertZ : P × ℝ → (P × ℝ) × ℝ := fun ps ↦ (ps, 0)
  let eZ : (P × ℝ) × ℝ := (0, 1)
  have hinsertZ : Tendsto insertZ (nhds (p₀, 0)) (nhds base) := by
    change Tendsto insertZ (nhds (p₀, 0)) (nhds (insertZ (p₀, 0)))
    have hc : ContinuousAt insertZ (p₀, 0) := by
      dsimp only [insertZ]
      fun_prop
    simpa using hc.tendsto
  have hfixedZ : ∀ᶠ ps in nhds (p₀, 0),
      0 < ps.2 →
        f (ps, 0) = 0 ∧ fderiv ℝ f (ps, 0) eZ = 0 := by
    have h := hinsertZ.eventually hfixed
    filter_upwards [h] with ps hps hs
    have hz := hps hs rfl
    refine ⟨hz.1, ?_⟩
    rw [hz.2]
    simp
  let derivZ : P × ℝ → ℝ := fun ps ↦
    (fderiv ℝ f (ps, 0)) eZ
  have hfAround : ∀ᶠ x in nhds base, ContDiffAt ℝ 2 f x :=
    (hf.of_le (by norm_num)).eventually (by simp)
  have hfAroundZ : ∀ᶠ ps in nhds (p₀, 0),
      ContDiffAt ℝ 2 f (ps, 0) := hinsertZ.eventually hfAround
  have hderivZContinuous : ∀ᶠ ps in nhds (p₀, 0),
      ContinuousAt derivZ ps := by
    filter_upwards [hfAroundZ] with ps hfps
    have houter : ContinuousAt (fun x ↦ (fderiv ℝ f x) eZ) (ps, 0) :=
      (hfps.continuousAt_fderiv (by norm_num)).clm_apply
        (by fun_prop : ContinuousAt (fun _ : (P × ℝ) × ℝ ↦ eZ) (ps, 0))
    have hi : ContinuousAt insertZ ps := by
      dsimp only [insertZ]
      fun_prop
    simpa only [derivZ, insertZ, Function.comp_def] using
      ContinuousAt.comp'
        (f := insertZ)
        (g := fun x ↦ (fderiv ℝ f x) eZ)
        houter hi
  have hderivZPos : ∀ᶠ ps in nhds (p₀, 0),
      0 < ps.2 → derivZ ps = 0 := by
    filter_upwards [hfixedZ] with ps hps hs
    exact (hps hs).2
  have hderivZZero : ∀ᶠ p in nhds p₀, derivZ (p, 0) = 0 :=
    eventually_eq_zero_on_zero_face_of_positive_side
      hderivZContinuous hderivZPos
  have hfaceZ : ∀ᶠ ps in nhds (p₀, 0),
      ps.2 = 0 → f (ps, 0) = 0 := by
    have h := hinsertZ.eventually hface
    filter_upwards [h] with ps hps hs
    exact hps hs
  have hzeroJet : ∀ᶠ ps in nhds (p₀, 0),
      0 ≤ ps.2 →
        f (ps, 0) = 0 ∧ fderiv ℝ f (ps, 0) eZ = 0 := by
    have hzeroPull : ∀ᶠ ps in nhds (p₀, 0),
        ps.2 = 0 → derivZ ps = 0 := by
      have hfst : Tendsto (fun ps : P × ℝ ↦ ps.1)
          (nhds (p₀, 0)) (nhds p₀) := by
        have hc : ContinuousAt (fun ps : P × ℝ ↦ ps.1) (p₀, 0) := by
          fun_prop
        simpa using hc.tendsto
      have h := hfst.eventually hderivZZero
      filter_upwards [h] with ps hps hs
      have hp : ps = (ps.1, 0) := by ext <;> simp [hs]
      rw [hp]
      exact hps
    filter_upwards [hfixedZ, hfaceZ, hzeroPull] with ps hpos hfaceps hzero hn
    rcases eq_or_lt_of_le hn with heq | hs
    · have hs0 : ps.2 = 0 := heq.symm
      exact ⟨hfaceps hs0, by simpa only [derivZ] using hzero hs0⟩
    · exact hpos hs
  let q := parameterizedSecondOrderHadamardCoefficient f
  have hq : ContDiffAt ℝ 1 q base := by
    have hq' :=
      contDiffAt_parameterizedSecondOrderHadamardCoefficient
        (P := P × ℝ) (F := ℝ) (n := 1)
        (by convert hf using 1 <;> norm_num)
    exact (hq'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (↑(1 : ℕ) : WithTop ℕ∞)))
  have hsmooth : ∀ᶠ x in nhds base, ContDiffAt ℝ 2 f x := hfAround
  let line : (((P × ℝ) × ℝ) × ℝ) → (P × ℝ) × ℝ :=
    fun y ↦ (y.1.1, y.2 * y.1.2)
  have hsegments : ∀ᶠ x in nhds base,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (line (x, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line (base, t) := by
      dsimp only [line]
      fun_prop
    have hlineBase : line (base, t) = base := by simp [line, base]
    change Tendsto line (nhds (base, t)) (nhds (line (base, t))) at hcont
    rw [hlineBase] at hcont
    exact hcont hsmooth
  have hfactorNonneg : ∀ᶠ x in nhds base,
      0 ≤ x.1.2 → f x = x.2 ^ 2 * q x := by
    have hfst : Tendsto (fun x : (P × ℝ) × ℝ ↦ x.1)
        (nhds base) (nhds (p₀, 0)) := by
      change Tendsto (fun x : (P × ℝ) × ℝ ↦ x.1)
        (nhds base) (nhds base.1)
      have hc : ContinuousAt (fun x : (P × ℝ) × ℝ ↦ x.1) base := by
        fun_prop
      simpa using hc.tendsto
    have hjets := hfst.eventually hzeroJet
    filter_upwards [hsegments, hjets] with x hx hj hn
    have hjet := hj hn
    have hTaylor := map_add_smul_eq_sq_smul_secondOrderHadamard
      (f := f) (x := (x.1, 0)) (e := eZ) (a := x.2)
      (by
        intro t ht
        have hlineEq :
            (x.1, 0) + t • (x.2 • eZ) = line (x, t) := by
          rcases x with ⟨ps, z⟩
          simp [line, eZ, smul_eq_mul]
        rw [hlineEq]
        exact hx t ht)
      hjet.1 hjet.2
    have hxEq : (x.1, 0) + x.2 • eZ = x := by
      rcases x with ⟨ps, z⟩
      simp [eZ, smul_eq_mul]
    rw [hxEq] at hTaylor
    simpa only [q, parameterizedSecondOrderHadamardCoefficient, eZ,
      smul_eq_mul] using hTaylor
  let insertS : P × ℝ → (P × ℝ) × ℝ :=
    fun pz ↦ ((pz.1, 0), pz.2)
  let qFace : P × ℝ → ℝ := fun pz ↦ q (insertS pz)
  have hinsertS : Tendsto insertS (nhds (p₀, 0)) (nhds base) := by
    change Tendsto insertS (nhds (p₀, 0)) (nhds (insertS (p₀, 0)))
    have hc : ContinuousAt insertS (p₀, 0) := by
      dsimp only [insertS]
      fun_prop
    simpa using hc.tendsto
  have hqFace : ContDiffAt ℝ 1 qFace (p₀, 0) := by
    have hi : ContDiffAt ℝ 1 insertS (p₀, 0) := by
      dsimp only [insertS]
      fun_prop
    simpa only [qFace, Function.comp_def] using hq.comp (p₀, 0) hi
  have hqFaceSq : ∀ᶠ pz in nhds (p₀, 0),
      pz.2 ^ 2 * qFace pz = 0 := by
    have hfac := hinsertS.eventually hfactorNonneg
    have hzero := hinsertS.eventually hface
    filter_upwards [hfac, hzero] with pz hfacpz hzeropz
    have hfactorAt := hfacpz (show 0 ≤ (0 : ℝ) by norm_num)
    have hzeroAt := hzeropz rfl
    change f (insertS pz) = pz.2 ^ 2 * qFace pz at hfactorAt
    rw [hzeroAt] at hfactorAt
    exact hfactorAt.symm
  have hqFaceZero : ∀ᶠ pz in nhds (p₀, 0), qFace pz = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hqFace hqFaceSq
  let swap : (P × ℝ) × ℝ → (P × ℝ) × ℝ :=
    fun x ↦ ((x.1.1, x.2), x.1.2)
  let qSwap : (P × ℝ) × ℝ → ℝ := fun x ↦ q (swap x)
  have hswapBase : swap base = base := by rfl
  have hswap : ContDiffAt ℝ 1 swap base := by
    dsimp only [swap]
    fun_prop
  have hqSwap : ContDiffAt ℝ 1 qSwap base := by
    have houter : ContDiffAt ℝ 1 q (swap base) := by
      rw [hswapBase]
      exact hq
    simpa only [qSwap, Function.comp_def] using houter.comp base hswap
  have hqSwapFace : ∀ᶠ pz in nhds (p₀, 0), qSwap (pz, 0) = 0 := by
    simpa only [qSwap, swap, qFace, insertS] using hqFaceZero
  obtain ⟨unitSwap, hunitSwap, hunitFactor⟩ :=
    exists_contDiffAt_factor_last
      (P := P × ℝ) (F := ℝ) (n := 0) hqSwap hqSwapFace
  let unit : (P × ℝ) × ℝ → ℝ := fun x ↦ unitSwap (swap x)
  have hunit : ContinuousAt unit base := by
    have houter : ContinuousAt unitSwap (swap base) := by
      rw [hswapBase]
      exact hunitSwap.continuousAt
    simpa only [unit, Function.comp_def] using
      ContinuousAt.comp' houter hswap.continuousAt
  have hswapT : Tendsto swap (nhds base) (nhds base) := by
    simpa only [hswapBase] using hswap.continuousAt.tendsto
  have hunitFactor' := hswapT.eventually hunitFactor
  have hqFactor : ∀ᶠ x in nhds base, q x = x.1.2 * unit x := by
    filter_upwards [hunitFactor'] with x hu
    have hswapSwap : swap (swap x) = x := by
      rcases x with ⟨⟨p, s⟩, z⟩
      rfl
    change q (swap (swap x)) = (swap x).2 * unitSwap (swap x) at hu
    rw [hswapSwap] at hu
    simpa only [swap, unit] using hu
  have hqContinuous : ∀ᶠ x in nhds base, ContinuousAt q x := by
    have hqAround : ∀ᶠ x in nhds base, ContDiffAt ℝ 1 q x :=
      hq.eventually (by norm_num)
    exact hqAround.mono fun _ hx ↦ hx.continuousAt
  exact ⟨q, unit, hq.continuousAt, hunit, hqContinuous,
    hqFactor, hfactorNonneg⟩

/-- Transport the one-sided coordinate normal form through a smooth local
pair-normal chart.  This version is relative to the side
`s ≥ 0`; no extension of the fixed-sheet identities to signed weights is
used. -/
private theorem
    exists_continuousAt_face_mul_sq_factor_of_submersion_chart_oneSided
    {E P : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {chart : E → (P × ℝ) × ℝ} {f : E → ℝ} {x₀ : E}
    {chart' : E ≃L[ℝ] (P × ℝ) × ℝ}
    (hchart : ContDiffAt ℝ 3 chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] (P × ℝ) × ℝ) x₀)
    (hbaseS : (chart x₀).1.2 = 0)
    (hbaseZ : (chart x₀).2 = 0)
    (hf : ContDiffAt ℝ 3 f x₀)
    (hfixed : ∀ᶠ x in nhds x₀,
      0 < (chart x).1.2 → (chart x).2 = 0 →
        f x = 0 ∧ fderiv ℝ f x = 0)
    (hface : ∀ᶠ x in nhds x₀,
      (chart x).1.2 = 0 → f x = 0) :
    ∃ coefficient unit : E → ℝ,
      ContinuousAt coefficient x₀ ∧
      ContinuousAt unit x₀ ∧
      (∀ᶠ x in nhds x₀, ContinuousAt coefficient x) ∧
      (∀ᶠ x in nhds x₀,
        coefficient x = (chart x).1.2 * unit x) ∧
      ∀ᶠ x in nhds x₀, 0 ≤ (chart x).1.2 →
        f x = (chart x).2 ^ 2 * coefficient x := by
  have hthree : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : (P × ℝ) × ℝ → E :=
    hchart.localInverse hchart' hthree
  let p₀ : P := (chart x₀).1.1
  let pulled : (P × ℝ) × ℝ → ℝ := fun p ↦ f (inverse p)
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  have hbaseEq : base = chart x₀ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simpa [base, p₀] using hbaseS.symm
    · simpa [base] using hbaseZ.symm
  have hinverseBase : inverse (chart x₀) = x₀ := by
    dsimp only [inverse]
    exact hchart.localInverse_apply_image hchart' hthree
  have hinverseSmooth : ContDiffAt ℝ 3 inverse (chart x₀) := by
    dsimp only [inverse]
    exact hchart.to_localInverse hchart' hthree
  have hpulled : ContDiffAt ℝ 3 pulled base := by
    have hf' : ContDiffAt ℝ 3 f (inverse (chart x₀)) := by
      simpa only [hinverseBase] using hf
    have hcomp : ContDiffAt ℝ 3 (fun p ↦ f (inverse p)) (chart x₀) :=
      hf'.comp (chart x₀) hinverseSmooth
    simpa only [pulled, hbaseEq] using hcomp
  have hstrict := hchart.hasStrictFDerivAt' hchart' hthree
  have hright : ∀ᶠ p in nhds (chart x₀), chart (inverse p) = p := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_right_inverse
  have hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseTendsto : Tendsto inverse (nhds (chart x₀)) (nhds x₀) := by
    simpa only [hinverseBase] using hinverseSmooth.continuousAt.tendsto
  have hfAround : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 1 f x :=
    (hf.of_le (by norm_num)).eventually (by simp)
  have hfInverse : ∀ᶠ p in nhds (chart x₀),
      ContDiffAt ℝ 1 f (inverse p) := hinverseTendsto.eventually hfAround
  have hinverseAround : ∀ᶠ p in nhds (chart x₀),
      ContDiffAt ℝ 1 inverse p :=
    (hinverseSmooth.of_le (by norm_num)).eventually (by simp)
  have hfixedInverse : ∀ᶠ p in nhds (chart x₀),
      0 < p.1.2 → p.2 = 0 →
        pulled p = 0 ∧ fderiv ℝ pulled p = 0 := by
    have hfixed' := hinverseTendsto.eventually hfixed
    filter_upwards [hright, hfixed', hfInverse, hinverseAround] with
      p hp hfp hfs hinvs hs hz
    have hs' : 0 < (chart (inverse p)).1.2 := by rw [hp]; exact hs
    have hz' : (chart (inverse p)).2 = 0 := by rw [hp]; exact hz
    have hzero := hfp hs' hz'
    refine ⟨by simpa only [pulled] using hzero.1, ?_⟩
    have hcomp := fderiv_comp p
      (hfs.differentiableAt (by norm_num))
      (hinvs.differentiableAt (by norm_num))
    have hfun : pulled = f ∘ inverse := by rfl
    rw [hfun, hcomp, hzero.2]
    simp
  have hfaceInverse : ∀ᶠ p in nhds (chart x₀),
      p.1.2 = 0 → pulled p = 0 := by
    have hface' := hinverseTendsto.eventually hface
    filter_upwards [hright, hface'] with p hp hfp hs
    have hs' : (chart (inverse p)).1.2 = 0 := by rw [hp]; exact hs
    simpa only [pulled] using hfp hs'
  have hfixedBase : ∀ᶠ p in nhds base,
      0 < p.1.2 → p.2 = 0 →
        pulled p = 0 ∧ fderiv ℝ pulled p = 0 := by
    rw [hbaseEq]
    exact hfixedInverse
  have hfaceBase : ∀ᶠ p in nhds base,
      p.1.2 = 0 → pulled p = 0 := by
    rw [hbaseEq]
    exact hfaceInverse
  obtain ⟨coefficient₀, unit₀, hcoefficient₀, hunit₀,
      hcoefficientContinuous₀, hcoefficientFactor₀, hfactor₀⟩ :=
    exists_continuousAt_face_mul_sq_factor_last_two_of_oneSided
      hpulled hfixedBase hfaceBase
  let coefficient : E → ℝ := fun x ↦ coefficient₀ (chart x)
  let unit : E → ℝ := fun x ↦ unit₀ (chart x)
  have hcoefficient : ContinuousAt coefficient x₀ := by
    have houter : ContinuousAt coefficient₀ (chart x₀) := by
      rw [← hbaseEq]
      exact hcoefficient₀
    exact houter.comp hchart.continuousAt
  have hunit : ContinuousAt unit x₀ := by
    have houter : ContinuousAt unit₀ (chart x₀) := by
      rw [← hbaseEq]
      exact hunit₀
    exact houter.comp hchart.continuousAt
  have hchartAround : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 1 chart x :=
    (hchart.of_le (by norm_num)).eventually (by norm_num)
  have hcoefficientContinuousAtChart : ∀ᶠ x in nhds x₀,
      ContinuousAt coefficient₀ (chart x) := by
    have hnear : ∀ᶠ p in nhds (chart x₀), ContinuousAt coefficient₀ p := by
      rw [← hbaseEq]
      exact hcoefficientContinuous₀
    exact hchart.continuousAt.tendsto.eventually hnear
  have hcoefficientContinuous : ∀ᶠ x in nhds x₀,
      ContinuousAt coefficient x := by
    filter_upwards [hchartAround, hcoefficientContinuousAtChart] with x hx hc
    exact hc.comp hx.continuousAt
  have hcoefficientFactor : ∀ᶠ x in nhds x₀,
      coefficient x = (chart x).1.2 * unit x := by
    have hfactorAtChart : ∀ᶠ p in nhds (chart x₀),
        coefficient₀ p = p.1.2 * unit₀ p := by
      rw [← hbaseEq]
      exact hcoefficientFactor₀
    have hfactorChart := hchart.continuousAt.tendsto.eventually hfactorAtChart
    filter_upwards [hfactorChart] with x hx
    simpa only [coefficient, unit] using hx
  refine ⟨coefficient, unit, hcoefficient, hunit,
    hcoefficientContinuous, hcoefficientFactor, ?_⟩
  have hfactorChart : ∀ᶠ x in nhds x₀,
      0 ≤ (chart x).1.2 →
        pulled (chart x) =
          (chart x).2 ^ 2 * coefficient₀ (chart x) := by
    have hfactorAtChart : ∀ᶠ p in nhds (chart x₀),
        0 ≤ p.1.2 → pulled p = p.2 ^ 2 * coefficient₀ p := by
      rw [← hbaseEq]
      exact hfactor₀
    exact hchart.continuousAt.tendsto.eventually hfactorAtChart
  filter_upwards [hfactorChart, hleft] with x hx hinv
  intro hn
  have hx' := hx hn
  change f (inverse (chart x)) =
      (chart x).2 ^ 2 * coefficient₀ (chart x) at hx'
  rw [hinv] at hx'
  simpa only [coefficient] using hx'

/-- Automatic pair-submersion form of the one-sided endpoint normal form.
The two chosen vectors normalize the face and canonical normals to the
identity matrix. -/
private theorem
    exists_continuousAt_face_mul_sq_factor_of_pair_submersion_oneSided
    {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {normalS normalZ f : E → ℝ} {x₀ vS vZ : E}
    (hnormalS : ContDiffAt ℝ 3 normalS x₀)
    (hnormalZ : ContDiffAt ℝ 3 normalZ x₀)
    (hnormalS0 : normalS x₀ = 0)
    (hnormalZ0 : normalZ x₀ = 0)
    (hSS : fderiv ℝ normalS x₀ vS = 1)
    (hSZ : fderiv ℝ normalS x₀ vZ = 0)
    (hZS : fderiv ℝ normalZ x₀ vS = 0)
    (hZZ : fderiv ℝ normalZ x₀ vZ = 1)
    (hf : ContDiffAt ℝ 3 f x₀)
    (hfixed : ∀ᶠ x in nhds x₀,
      0 < normalS x → normalZ x = 0 →
        f x = 0 ∧ fderiv ℝ f x = 0)
    (hface : ∀ᶠ x in nhds x₀, normalS x = 0 → f x = 0) :
    ∃ coefficient unit : E → ℝ,
      ContinuousAt coefficient x₀ ∧
      ContinuousAt unit x₀ ∧
      (∀ᶠ x in nhds x₀, ContinuousAt coefficient x) ∧
      (∀ᶠ x in nhds x₀,
        coefficient x = normalS x * unit x) ∧
      ∀ᶠ x in nhds x₀, 0 ≤ normalS x →
        f x = normalZ x ^ 2 * coefficient x := by
  let LS : E →L[ℝ] ℝ := fderiv ℝ normalS x₀
  let LZ : E →L[ℝ] ℝ := fderiv ℝ normalZ x₀
  have hLSvS : LS vS = 1 := by simpa only [LS] using hSS
  have hLSvZ : LS vZ = 0 := by simpa only [LS] using hSZ
  have hLZvS : LZ vS = 0 := by simpa only [LZ] using hZS
  have hLZvZ : LZ vZ = 1 := by simpa only [LZ] using hZZ
  let L : E →L[ℝ] ℝ × ℝ := LS.prod LZ
  let projectionAmbient : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E - LS.smulRight vS - LZ.smulRight vZ
  have hprojectionKernel : ∀ x : E,
      projectionAmbient x ∈ LinearMap.ker L.toLinearMap := by
    intro x
    apply Prod.ext
    · change LS (projectionAmbient x) = 0
      simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        map_sub, map_smul, hLSvS, hLSvZ, smul_eq_mul, mul_one,
        mul_zero, sub_zero, sub_self]
    · change LZ (projectionAmbient x) = 0
      simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        map_sub, map_smul, hLZvS, hLZvZ, smul_eq_mul, mul_zero,
        sub_zero, mul_one, sub_self]
  let projection : E →L[ℝ] LinearMap.ker L.toLinearMap :=
    projectionAmbient.codRestrict (LinearMap.ker L.toLinearMap)
      hprojectionKernel
  let split : E →L[ℝ] (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    (projection.prod LS).prod LZ
  have hsplit_injective : Function.Injective split := by
    intro x y hxy
    have hproj : projection x = projection y :=
      congrArg (fun q ↦ q.1.1) hxy
    have hS : LS x = LS y := congrArg (fun q ↦ q.1.2) hxy
    have hZ : LZ x = LZ y := congrArg Prod.snd hxy
    have hambient : projectionAmbient x = projectionAmbient y := by
      exact Subtype.ext_iff.mp hproj
    dsimp only [projectionAmbient] at hambient
    simp only [ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] at hambient
    rw [hS, hZ] at hambient
    exact sub_left_injective (sub_left_injective hambient)
  have hsplit_surjective : Function.Surjective split := by
    rintro ⟨⟨p, s⟩, z⟩
    refine ⟨(p : E) + s • vS + z • vZ, ?_⟩
    have hpS : LS (p : E) = 0 := by
      have hp := congrArg Prod.fst p.property
      simpa [L] using hp
    have hpZ : LZ (p : E) = 0 := by
      have hp := congrArg Prod.snd p.property
      simpa [L] using hp
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        change projectionAmbient ((p : E) + s • vS + z • vZ) = (p : E)
        simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          hpS, hpZ, hLSvS, hLSvZ, hLZvS, hLZvZ, zero_add,
          smul_eq_mul, mul_one, mul_zero, add_zero]
        module
      · change LS ((p : E) + s • vS + z • vZ) = s
        rw [map_add, map_add, map_smul, map_smul, hpS, hLSvS, hLSvZ]
        simp
    · change LZ ((p : E) + s • vS + z • vZ) = z
      rw [map_add, map_add, map_smul, map_smul, hpZ, hLZvS, hLZvZ]
      simp
  let splitEquiv : E ≃ₗ[ℝ]
      (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    LinearEquiv.ofBijective split.toLinearMap
      ⟨hsplit_injective, hsplit_surjective⟩
  let splitCLE : E ≃L[ℝ]
      (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    splitEquiv.toContinuousLinearEquiv
  let chart : E → (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    fun x ↦ ((projection (x - x₀), normalS x), normalZ x)
  have hnormalSDeriv : HasFDerivAt normalS LS x₀ := by
    exact hnormalS.differentiableAt (by norm_num) |>.hasFDerivAt
  have hnormalZDeriv : HasFDerivAt normalZ LZ x₀ := by
    exact hnormalZ.differentiableAt (by norm_num) |>.hasFDerivAt
  have hprojectionDeriv :
      HasFDerivAt (fun x : E ↦ projection (x - x₀)) projection x₀ := by
    exact projection.hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).sub_const x₀)
  have hchartDeriv : HasFDerivAt chart split x₀ :=
    (hprojectionDeriv.prodMk hnormalSDeriv).prodMk hnormalZDeriv
  have hsplitCLE :
      (splitCLE : E →L[ℝ]
        (LinearMap.ker L.toLinearMap × ℝ) × ℝ) = split := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hchartDeriv' : HasFDerivAt chart
      (splitCLE : E →L[ℝ]
        (LinearMap.ker L.toLinearMap × ℝ) × ℝ) x₀ := by
    simpa only [hsplitCLE] using hchartDeriv
  have hchartSmooth : ContDiffAt ℝ 3 chart x₀ := by
    dsimp only [chart]
    exact (by fun_prop : ContDiffAt ℝ 3
      (fun x : E ↦ projection (x - x₀)) x₀).prodMk hnormalS |>.prodMk hnormalZ
  have hchartS : (chart x₀).1.2 = 0 := by
    simpa only [chart] using hnormalS0
  have hchartZ : (chart x₀).2 = 0 := by
    simpa only [chart] using hnormalZ0
  simpa only [chart] using
    (exists_continuousAt_face_mul_sq_factor_of_submersion_chart_oneSided
      hchartSmooth hchartDeriv' hchartS hchartZ hf hfixed hface)

/-- Concrete endpoint factorization in the five-node probability
chart. The face coordinate is the vanishing retained weight and the second
normal is the collision-safe canonical regular normal. Fixed-sheet
vanishing is used only where the face weight is strictly positive. -/
theorem
    fiveNodeContinuedTransverseQ_boundary_probabilityChart_exists_face_canonicalNormal_sq_factor
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (j : Fin 5)
    (hwj : w j = 0)
    (hwpos : ∀ i, i ≠ j → 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormalZero : fiveNodeCanonicalRegularNormal mu w = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (vS vN : FiveNodeProbabilityTangent)
    (hvSj : vS.1 j = 1)
    (hvNj : vN.1 j = 0)
    (hvSNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vS.1 = 0)
    (hvNNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vN.1 = 1) :
    ∃ coefficient unit : FiveNodeProbabilityTangent → ℝ,
      ContinuousAt coefficient 0 ∧
      ContinuousAt unit 0 ∧
      (∀ᶠ u in nhds 0, ContinuousAt coefficient u) ∧
      (∀ᶠ u in nhds 0,
        coefficient u = fiveNodeProbabilityAffineChart w u j * unit u) ∧
      ∀ᶠ u in nhds 0,
        0 ≤ fiveNodeProbabilityAffineChart w u j →
          fiveNodeContinuedTransverseQ mu alpha
                (threeStepWeightReturn mu
                  (fiveNodeProbabilityAffineChart w u)) -
              fiveNodeContinuedTransverseQ mu alpha
                (fiveNodeProbabilityAffineChart w u) =
            fiveNodeCanonicalRegularNormal mu
                (fiveNodeProbabilityAffineChart w u) ^ 2 * coefficient u := by
  let chart : FiveNodeProbabilityTangent → Fin 5 → ℝ :=
    fiveNodeProbabilityAffineChart w
  let normalS : FiveNodeProbabilityTangent → ℝ := fun u ↦ chart u j
  let normalZ : FiveNodeProbabilityTangent → ℝ :=
    fiveNodeCanonicalRegularNormal mu ∘ chart
  let R : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightReturn mu
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let F : (Fin 5 → ℝ) → ℝ := fun x ↦ q (R x) - q x
  let f : FiveNodeProbabilityTangent → ℝ := F ∘ chart
  have hchartZero : chart 0 = w := by simp [chart]
  have hchartSmooth : ContDiff ℝ ⊤ chart := by
    have hconst : ContDiff ℝ ⊤
        (fun _ : FiveNodeProbabilityTangent ↦ w) := contDiff_const
    have hsubtype : ContDiff ℝ ⊤
        (fun u : FiveNodeProbabilityTangent ↦ (u.1 : Fin 5 → ℝ)) :=
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.contDiff
    change ContDiff ℝ ⊤ (fun u : FiveNodeProbabilityTangent ↦ w + u.1)
    exact hconst.add hsubtype
  have hchartTendsto : Tendsto chart (nhds 0) (nhds w) := by
    have hc : ContinuousAt chart (0 : FiveNodeProbabilityTangent) :=
      hchartSmooth.continuous.continuousAt
    change Tendsto chart (nhds 0) (nhds (chart 0)) at hc
    rw [hchartZero] at hc
    exact hc
  have hreturn : R w = w := by
    simpa only [R] using
      fiveNode_threeStepWeightReturn_eq_self_of_regular_zeroWeight
        hmu j hdet henergy hdetNext henergyNext hsum hwj
  have hRsmooth : ContDiffAt ℝ ⊤ R w := by
    simpa only [R] using
      contDiffAt_threeStepWeightReturn mu
        hdet henergy hdetNext henergyNext
  have hqsmooth : ContDiffAt ℝ ⊤ q w := by
    simpa only [q] using
      contDiffAt_fiveNodeContinuedTransverseQ
        hmu hdet henergy hdetNext hgap
  have hqRsmooth : ContDiffAt ℝ ⊤ (q ∘ R) w := by
    have houter : ContDiffAt ℝ ⊤ q (R w) := by
      rw [hreturn]
      exact hqsmooth
    exact houter.comp w hRsmooth
  have hFsmooth : ContDiffAt ℝ ⊤ F w := by
    simpa only [F, Function.comp_def] using hqRsmooth.sub hqsmooth
  have hfSmooth : ContDiffAt ℝ 3 f 0 := by
    have houter : ContDiffAt ℝ 3 F (chart 0) := by
      rw [hchartZero]
      exact hFsmooth.of_le (by norm_num)
    exact houter.comp 0 (hchartSmooth.contDiffAt.of_le (by norm_num))
  have hnormalSSmooth : ContDiffAt ℝ 3 normalS 0 := by
    dsimp only [normalS]
    exact (contDiffAt_apply ℝ (fun _ ↦ ℝ) (n := 3) j (chart 0)).comp 0
      (hchartSmooth.contDiffAt.of_le (by norm_num))
  have hcanonicalSmooth : ContDiffAt ℝ ⊤
      (fiveNodeCanonicalRegularNormal mu) w :=
    contDiffAt_fiveNodeCanonicalRegularNormal hdet
      (by simpa only [threeStepWeightPolynomial_eval] using heval)
  have hnormalZSmooth : ContDiffAt ℝ 3 normalZ 0 := by
    have houter : ContDiffAt ℝ 3
        (fiveNodeCanonicalRegularNormal mu) (chart 0) := by
      rw [hchartZero]
      exact hcanonicalSmooth.of_le (by norm_num)
    exact houter.comp 0 (hchartSmooth.contDiffAt.of_le (by norm_num))
  have hnormalSZero : normalS 0 = 0 := by
    simp [normalS, chart, hwj]
  have hnormalZZero : normalZ 0 = 0 := by
    simp [normalZ, hchartZero, hnormalZero]
  have hchartDeriv : HasFDerivAt chart
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL 0 := by
    simpa only [chart] using hasFDerivAt_fiveNodeProbabilityAffineChart w 0
  have hnormalSFDeriv :
      HasFDerivAt normalS
        ((fderiv ℝ (fun x : Fin 5 → ℝ ↦ x j) w).comp
          (LinearMap.ker fiveNodeWeightSumLinear).subtypeL) 0 := by
    have houter : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x j)
        (fderiv ℝ (fun x : Fin 5 → ℝ ↦ x j) w) (chart 0) := by
      rw [hchartZero]
      exact (contDiffAt_apply ℝ (fun _ ↦ ℝ) (n := 1) j w).differentiableAt
        (by norm_num) |>.hasFDerivAt
    simpa only [normalS, Function.comp_def] using houter.comp 0 hchartDeriv
  have hnormalS_apply (v : FiveNodeProbabilityTangent) :
      (fderiv ℝ normalS 0) v = v.1 j := by
    rw [hnormalSFDeriv.fderiv]
    change (fderiv ℝ (fun x : Fin 5 → ℝ ↦ x j) w) v.1 = v.1 j
    rw [fderiv_apply differentiableAt_id j]
    simp
  have hnormalZFDeriv : HasFDerivAt normalZ
      ((fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w).comp
        (LinearMap.ker fiveNodeWeightSumLinear).subtypeL) 0 := by
    have houter : HasFDerivAt (fiveNodeCanonicalRegularNormal mu)
        (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) (chart 0) := by
      rw [hchartZero]
      exact hcanonicalSmooth.differentiableAt (by simp) |>.hasFDerivAt
    simpa only [normalZ] using houter.comp 0 hchartDeriv
  have hnormalZ_apply (v : FiveNodeProbabilityTangent) :
      (fderiv ℝ normalZ 0) v =
        (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) v.1 := by
    rw [hnormalZFDeriv.fderiv]
    rfl
  have hSS : (fderiv ℝ normalS 0) vS = 1 := by
    rw [hnormalS_apply, hvSj]
  have hSZ : (fderiv ℝ normalS 0) vN = 0 := by
    rw [hnormalS_apply, hvNj]
  have hZS : (fderiv ℝ normalZ 0) vS = 0 := by
    rw [hnormalZ_apply, hvSNormal]
  have hZZ : (fderiv ℝ normalZ 0) vN = 1 := by
    rw [hnormalZ_apply, hvNNormal]
  have hotherPositive : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      ∀ i, i ≠ j → 0 < chart u i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hij : i = j
    · filter_upwards [] with u hi
      exact False.elim (hi hij)
    · have hi : ContinuousAt (fun x : Fin 5 → ℝ ↦ x i) w :=
        (contDiffAt_apply ℝ (fun _ ↦ ℝ) (n := 1) i w).continuousAt
      have hiChart : Tendsto (fun u ↦ chart u i) (nhds 0) (nhds (w i)) :=
        hi.tendsto.comp hchartTendsto
      exact (hiChart.eventually (eventually_gt_nhds (hwpos i hij))).mono
        (fun _ hu _ ↦ hu)
  have hevalNear : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      ∀ i, threeStepWeightEval mu (chart u) (mu i) ≠ 0 := by
    exact hchartTendsto.eventually (Filter.eventually_all.mpr fun i ↦
      (contDiffAt_threeStepWeightEval mu hdet (mu i)).continuousAt.tendsto.eventually
        (eventually_ne_nhds (heval i)))
  have hgapNear : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      alpha ≠ fiveNodeCurrentRecoveryPivot mu (chart u) := by
    have hsmooth : ContDiffAt ℝ ⊤
        (fun x ↦ alpha - fiveNodeCurrentRecoveryPivot mu x) w :=
      contDiffAt_const.sub
        (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet henergy)
    have hne : alpha - fiveNodeCurrentRecoveryPivot mu w ≠ 0 :=
      sub_ne_zero.mpr hgap
    filter_upwards [hchartTendsto
      (hsmooth.continuousAt.eventually_ne hne)] with u hu
    exact sub_ne_zero.mp hu
  have hregularNear : ∀ᶠ u in nhds (0 : FiveNodeProbabilityTangent),
      (finiteMomentGram 3 mu (chart u)).det ≠ 0 ∧
      threeStepWeightEnergy mu (chart u) ≠ 0 ∧
      (finiteMomentGram 3 mu (threeStepWeightMap mu (chart u))).det ≠ 0 ∧
      threeStepWeightEnergy mu (threeStepWeightMap mu (chart u)) ≠ 0 := by
    let T : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightMap mu
    have hTSmooth : ContDiffAt ℝ ⊤ T w := by
      simpa only [T] using contDiffAt_threeStepWeightMap mu hdet henergy
    have hd : ∀ᶠ x in nhds w, (finiteMomentGram 3 mu x).det ≠ 0 :=
      (contDiff_finiteMomentGram_det 3 mu).continuous.continuousAt.eventually_ne hdet
    have hH : ∀ᶠ x in nhds w, threeStepWeightEnergy mu x ≠ 0 :=
      (contDiffAt_threeStepWeightEnergy mu hdet).continuousAt.eventually_ne henergy
    have hdT : ∀ᶠ x in nhds w,
        (finiteMomentGram 3 mu (T x)).det ≠ 0 := by
      exact ((contDiff_finiteMomentGram_det 3 mu).continuous.continuousAt.comp
        hTSmooth.continuousAt).eventually_ne hdetNext
    have hHT : ∀ᶠ x in nhds w,
        threeStepWeightEnergy mu (T x) ≠ 0 := by
      have houter := contDiffAt_threeStepWeightEnergy mu hdetNext
      exact (houter.comp w hTSmooth).continuousAt.eventually_ne henergyNext
    have hall : ∀ᶠ x in nhds w,
        (finiteMomentGram 3 mu x).det ≠ 0 ∧
        threeStepWeightEnergy mu x ≠ 0 ∧
        (finiteMomentGram 3 mu (T x)).det ≠ 0 ∧
        threeStepWeightEnergy mu (T x) ≠ 0 := by
      filter_upwards [hd, hH, hdT, hHT] with x hdx hHx hdTx hHTx
      exact ⟨hdx, hHx, hdTx, hHTx⟩
    simpa only [T] using hchartTendsto.eventually hall
  have hmass (u : FiveNodeProbabilityTangent) :
      ∑ i : Fin 5, chart u i = 1 := by
    have hu : ∑ i : Fin 5, u.1 i = 0 := by
      simpa [fiveNodeWeightSumLinear] using u.property
    simp only [chart, fiveNodeProbabilityAffineChart, Pi.add_apply,
      Finset.sum_add_distrib, hsum, hu, add_zero]
  have hfixedSheet : ∀ᶠ u in nhds 0,
      0 < normalS u → normalZ u = 0 →
        f u = 0 ∧ fderiv ℝ f u = 0 := by
    filter_upwards [hotherPositive, hevalNear, hgapNear] with
      u hother hueval hugap hfacePos huNormal
    have hpositive : ∀ i, 0 < chart u i := by
      intro i
      by_cases hij : i = j
      · subst i
        simpa only [normalS] using hfacePos
      · exact hother i hij
    have hcanonicalZero : fiveNodeCanonicalRegularNormal mu (chart u) = 0 := by
      simpa only [normalZ, Function.comp_apply] using huNormal
    have hmomentZero : fiveNodeMomentNormal mu (chart u)
        (fiveNodePivot mu (chart u)) = 0 := by
      rw [← fiveNodeCanonicalRegularNormal_eq_momentNormal
        hmu hpositive (by
          simpa only [threeStepWeightPolynomial_eval] using hueval)]
      exact hcanonicalZero
    have hcurrentZero : fiveNodeContinuedFactorNormalAtCurrentPivot
        mu alpha (chart u) = 0 :=
      (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
        hmu alpha hpositive hueval).2 hmomentZero
    have hreturnU : R (chart u) = chart u := by
      simpa only [R] using
        fiveNode_threeStepWeightReturn_eq_self_of_currentFactorNormal_eq_zero
          hmu alpha hpositive (hmass u) hueval hcurrentZero
    have hFzero : F (chart u) = 0 := by
      simp [F, hreturnU]
    have hFderivZero : fderiv ℝ F (chart u) = 0 := by
      apply ContinuousLinearMap.ext
      intro dx
      simpa only [F, q, R, ContinuousLinearMap.zero_apply] using
        fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_currentNormal_eq_zero
          hmu alpha hpositive (hmass u) hueval hcurrentZero hugap (z := dx)
    have hHpos : 0 < threeStepWeightEnergy mu (chart u) :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hpositive
    let vu := threeStepWeightMap mu (chart u)
    have hvupos (i : Fin 5) : 0 < vu i :=
      threeStepWeightMap_pos (hpositive i) (hueval i) hHpos
    have hJpos : 0 < threeStepWeightEnergy mu vu :=
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hvupos
    have hdetU : (finiteMomentGram 3 mu (chart u)).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu hpositive
    have hdetVU : (finiteMomentGram 3 mu vu).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu hvupos
    have hRUSmooth : ContDiffAt ℝ 1 R (chart u) := by
      simpa only [R, vu] using
        (contDiffAt_threeStepWeightReturn mu
          hdetU hHpos.ne' hdetVU hJpos.ne').of_le (by norm_num)
    have hqUSmooth : ContDiffAt ℝ 1 q (chart u) := by
      simpa only [q] using
        (contDiffAt_fiveNodeContinuedTransverseQ
          hmu hdetU hHpos.ne' hdetVU hugap).of_le (by norm_num)
    have hqRUSmooth : ContDiffAt ℝ 1 (q ∘ R) (chart u) := by
      have houter : ContDiffAt ℝ 1 q (R (chart u)) := by
        rw [hreturnU]
        exact hqUSmooth
      exact houter.comp (chart u) hRUSmooth
    have hFUSmooth : ContDiffAt ℝ 1 F (chart u) := by
      simpa only [F, Function.comp_def] using hqRUSmooth.sub hqUSmooth
    have hchartAt := hasFDerivAt_fiveNodeProbabilityAffineChart w u
    have hfDerivZero : HasFDerivAt f
        (0 : FiveNodeProbabilityTangent →L[ℝ] ℝ) u := by
      have hcomp := hFUSmooth.differentiableAt (by norm_num) |>.hasFDerivAt.comp
        u hchartAt
      rw [hFderivZero] at hcomp
      simpa only [f, F, chart, ContinuousLinearMap.zero_comp] using hcomp
    refine ⟨?_, hfDerivZero.fderiv⟩
    simpa only [f, Function.comp_apply] using hFzero
  have hfaceSheet : ∀ᶠ u in nhds 0,
      normalS u = 0 → f u = 0 := by
    filter_upwards [hregularNear] with u hreg huFace
    have hzeroWeight : chart u j = 0 := by
      simpa only [normalS] using huFace
    have hreturnFace :=
      fiveNode_threeStepWeightReturn_eq_self_of_regular_zeroWeight
        hmu j hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
          (hmass u) hzeroWeight
    simp [f, F, q, R, chart, Function.comp_apply, hreturnFace]
  simpa only [normalS, normalZ, f, F, q, R, chart, Function.comp_apply] using
    (exists_continuousAt_face_mul_sq_factor_of_pair_submersion_oneSided
      hnormalSSmooth hnormalZSmooth hnormalSZero hnormalZZero
        hSS hSZ hZS hZZ hfSmooth hfixedSheet hfaceSheet)

/-- The square coefficient supplied by the boundary chart is intrinsic at
every nearby positive fixed pair. Hence it is exactly the collision-safe
curvature coefficient computed with any tangent normalized for the
canonical regular normal. The statement is local at `u`;
an endpoint argument obtains this germ by placing `u` in the open set
underlying the one-sided factorization above. -/
theorem
    fiveNodeContinuedTransverseQ_boundaryCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (u : FiveNodeProbabilityTangent)
    (hpositive : ∀ i, 0 < fiveNodeProbabilityAffineChart w u i)
    (hsum : ∑ i : Fin 5, fiveNodeProbabilityAffineChart w u i = 1)
    (hfixed :
      threeStepWeightPolynomial mu (fiveNodeProbabilityAffineChart w u) *
          threeStepWeightPolynomial mu
            (threeStepWeightMap mu (fiveNodeProbabilityAffineChart w u)) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C
            (threeStepWeightEnergy mu (fiveNodeProbabilityAffineChart w u)))
    (hgap : alpha ≠
      fiveNodeCurrentRecoveryPivot mu (fiveNodeProbabilityAffineChart w u))
    (hnormalZero : fiveNodeCanonicalRegularNormal mu
      (fiveNodeProbabilityAffineChart w u) = 0)
    (coefficient : FiveNodeProbabilityTangent → ℝ)
    (hcoefficient : ContinuousAt coefficient u)
    (hfactor : ∀ᶠ y in nhds u,
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w y)) -
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w y) =
        fiveNodeCanonicalRegularNormal mu
            (fiveNodeProbabilityAffineChart w y) ^ 2 * coefficient y)
    (v : FiveNodeProbabilityTangent)
    (hvNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu)
        (fiveNodeProbabilityAffineChart w u)) v.1 = 1) :
    coefficient u =
      -(fiveNodeMissingRootCurvature
          (threeStepWeightPolynomial mu
            (fiveNodeProbabilityAffineChart w u))
          (threeStepWeightPolynomial mu
            (threeStepWeightMap mu (fiveNodeProbabilityAffineChart w u)))
          (fiveNodeCompletedNodalPolynomial mu alpha)
          (threeStepWeightEnergy mu (fiveNodeProbabilityAffineChart w u))
          (fiveNodeCurrentRecoveryPivot mu
            (fiveNodeProbabilityAffineChart w u)) alpha *
        ((fderiv ℝ
          (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha)
          (fiveNodeProbabilityAffineChart w u)) v.1) ^ 2 /
        |alpha - fiveNodeCurrentRecoveryPivot mu
          (fiveNodeProbabilityAffineChart w u)| ^ 3) := by
  let x : Fin 5 → ℝ := fiveNodeProbabilityAffineChart w u
  let chart : FiveNodeProbabilityTangent → Fin 5 → ℝ :=
    fiveNodeProbabilityAffineChart x
  let normal : FiveNodeProbabilityTangent → ℝ :=
    fiveNodeCanonicalRegularNormal mu ∘ chart
  let R : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightReturn mu
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let F : (Fin 5 → ℝ) → ℝ := fun z ↦ q (R z) - q z
  let f : FiveNodeProbabilityTangent → ℝ := F ∘ chart
  let quotient : FiveNodeProbabilityTangent → ℝ :=
    fun z ↦ coefficient (u + z)
  have hx : x = fiveNodeProbabilityAffineChart w u := rfl
  have hchartZero : chart 0 = x := by simp [chart]
  have htranslate (z : FiveNodeProbabilityTangent) :
      fiveNodeProbabilityAffineChart w (u + z) = chart z := by
    ext i
    simp [chart, x, fiveNodeProbabilityAffineChart, add_assoc]
  have hH : 0 < threeStepWeightEnergy mu x := by
    exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu
      (by simpa only [x] using hpositive)
  have heval (i : Fin 5) : threeStepWeightEval mu x (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun G : ℝ[X] ↦ G.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul], zero_add] at hnode
    have hnode' :
        (threeStepWeightPolynomial mu x).eval (mu i) *
            (threeStepWeightPolynomial mu
              (threeStepWeightMap mu x)).eval (mu i) =
          threeStepWeightEnergy mu x := by
      simpa only [x] using hnode
    rw [threeStepWeightPolynomial_eval, hi, zero_mul] at hnode'
    exact hH.ne' hnode'.symm
  let xNext := threeStepWeightMap mu x
  have hxNextPositive (i : Fin 5) : 0 < xNext i := by
    exact threeStepWeightMap_pos
      (by simpa only [x] using hpositive i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu xNext :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hxNextPositive
  have hdet : (finiteMomentGram 3 mu x).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu
      (by simpa only [x] using hpositive)
  have hdetNext : (finiteMomentGram 3 mu xNext).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hxNextPositive
  have hreturn : R x = x := by
    simpa only [R, x, xNext] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' (by simpa only [x] using hsum)
          (by simpa only [x] using hfixed)
  have hnormalSmooth : ContDiffAt ℝ 2 normal 0 := by
    have houter : ContDiffAt ℝ 2
        (fiveNodeCanonicalRegularNormal mu) (chart 0) := by
      rw [hchartZero]
      exact (contDiffAt_fiveNodeCanonicalRegularNormal hdet
        (by simpa only [threeStepWeightPolynomial_eval] using heval)).of_le
          (by norm_num)
    have hchartSmooth : ContDiffAt ℝ 2 chart 0 := by
      have hconst : ContDiff ℝ ⊤
          (fun _ : FiveNodeProbabilityTangent ↦ x) := contDiff_const
      have hsubtype : ContDiff ℝ ⊤
          (fun z : FiveNodeProbabilityTangent ↦ (z.1 : Fin 5 → ℝ)) :=
        (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.contDiff
      change ContDiffAt ℝ 2 (fun z : FiveNodeProbabilityTangent ↦ x + z.1) 0
      exact (hconst.add hsubtype).contDiffAt.of_le (by norm_num)
    exact houter.comp 0 hchartSmooth
  have hnormal0 : normal 0 = 0 := by
    simp [normal, hchartZero, x, hnormalZero]
  have hv : (fderiv ℝ normal 0) v = 1 := by
    have hchartDeriv := hasFDerivAt_fiveNodeProbabilityAffineChart x 0
    have houter : HasFDerivAt (fiveNodeCanonicalRegularNormal mu)
        (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) x) (chart 0) := by
      rw [hchartZero]
      exact (contDiffAt_fiveNodeCanonicalRegularNormal hdet
        (by simpa only [threeStepWeightPolynomial_eval] using heval))
          |>.differentiableAt (by simp) |>.hasFDerivAt
    have hcomp := houter.comp 0 hchartDeriv
    rw [hcomp.fderiv]
    change (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) x) v.1 = 1
    simpa only [x] using hvNormal
  have hRsmooth : ContDiffAt ℝ 2 R x := by
    simpa only [R, xNext] using
      (contDiffAt_threeStepWeightReturn mu
        hdet hH.ne' hdetNext hJ.ne').of_le (by norm_num)
  have hqsmooth : ContDiffAt ℝ 2 q x := by
    simpa only [q, x] using
      (contDiffAt_fiveNodeContinuedTransverseQ
        hmu hdet hH.ne' hdetNext hgap).of_le (by norm_num)
  have hqRsmooth : ContDiffAt ℝ 2 (q ∘ R) x := by
    have houter : ContDiffAt ℝ 2 q (R x) := by
      rw [hreturn]
      exact hqsmooth
    exact houter.comp x hRsmooth
  have hFsmooth : ContDiffAt ℝ 2 F x := by
    simpa only [F, Function.comp_def] using hqRsmooth.sub hqsmooth
  have hchartSmooth : ContDiffAt ℝ 2 chart 0 := by
    have hconst : ContDiff ℝ ⊤
        (fun _ : FiveNodeProbabilityTangent ↦ x) := contDiff_const
    have hsubtype : ContDiff ℝ ⊤
        (fun z : FiveNodeProbabilityTangent ↦ (z.1 : Fin 5 → ℝ)) :=
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.contDiff
    change ContDiffAt ℝ 2 (fun z : FiveNodeProbabilityTangent ↦ x + z.1) 0
    exact (hconst.add hsubtype).contDiffAt.of_le (by norm_num)
  have hfSmooth : ContDiffAt ℝ 2 f 0 := by
    have houter : ContDiffAt ℝ 2 F (chart 0) := by
      rw [hchartZero]
      exact hFsmooth
    exact houter.comp 0 hchartSmooth
  have hf0 : f 0 = 0 := by
    simp [f, F, hchartZero, hreturn]
  have hnormalPolynomial :
      fiveNodeContinuedFactorNormalPolynomial mu alpha x = 0 := by
    rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
    unfold fiveNodeVirtualCubicProductDefect
    rw [show threeStepWeightPolynomial mu x *
        threeStepWeightPolynomial mu (threeStepWeightMap mu x) =
          fiveNodeCompletedNodalPolynomial mu alpha +
            Polynomial.C (threeStepWeightEnergy mu x) by
      simpa only [x] using hfixed]
    simp
  have hcurrentNormalZero :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha x = 0 := by
    rw [← fiveNodeContinuedFactorNormalPolynomial_eval_currentPivot]
    rw [hnormalPolynomial]
    simp
  have hFderivZero : fderiv ℝ F x = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simpa only [F, q, R, ContinuousLinearMap.zero_apply] using
      fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_currentNormal_eq_zero
        hmu alpha (by simpa only [x] using hpositive)
          (by simpa only [x] using hsum) heval hcurrentNormalZero
          (by simpa only [x] using hgap) (z := z)
  have hfv : (fderiv ℝ f 0) v = 0 := by
    have houter : HasFDerivAt F (fderiv ℝ F x) (chart 0) := by
      rw [hchartZero]
      exact hFsmooth.differentiableAt (by norm_num) |>.hasFDerivAt
    have hcomp := houter.comp 0
      (hasFDerivAt_fiveNodeProbabilityAffineChart x 0)
    rw [hFderivZero] at hcomp
    rw [hcomp.fderiv]
    simp
  have hquotient : ContinuousAt quotient 0 := by
    have hadd : ContinuousAt (fun z : FiveNodeProbabilityTangent ↦ u + z) 0 := by
      fun_prop
    have hbase : u + (0 : FiveNodeProbabilityTangent) = u := by simp
    change ContinuousAt (coefficient ∘ fun z : FiveNodeProbabilityTangent ↦ u + z) 0
    exact hcoefficient.comp_of_eq hadd hbase
  have hfactorTranslated : ∀ᶠ z in nhds 0,
      f z = normal z ^ 2 * quotient z := by
    have hadd : Tendsto (fun z : FiveNodeProbabilityTangent ↦ u + z)
        (nhds 0) (nhds u) := by
      have hc : ContinuousAt
          (fun z : FiveNodeProbabilityTangent ↦ u + z) 0 := by
        fun_prop
      simpa only [add_zero] using hc.tendsto
    have h := hadd.eventually hfactor
    filter_upwards [h] with z hz
    simpa only [f, F, q, R, normal, quotient, Function.comp_apply,
      htranslate z] using hz
  have hcoefficientIntrinsic :
      quotient 0 = secondOrderHadamardCoefficient f 0 v 0 :=
    sq_factor_coefficient_at_base hnormalSmooth hnormal0 hv hfSmooth hf0 hfv
      hquotient hfactorTranslated
  have hB811 :=
    fiveNodeContinuedTransverseQ_probabilityChart_hadamardCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
      hmu (by simpa only [x] using hpositive)
        (by simpa only [x] using hsum)
        (by simpa only [x] using hfixed)
        (by simpa only [x] using hgap) v
  calc
    coefficient u = quotient 0 := by simp [quotient]
    _ = secondOrderHadamardCoefficient f 0 v 0 := hcoefficientIntrinsic
    _ = _ := by
      have hfEq : f = fun z : FiveNodeProbabilityTangent ↦
          q (R (chart z)) - q (chart z) := by rfl
      rw [hfEq]
      simpa only [q, R, chart, x] using hB811

/-- Recovered-pair form of the preceding intrinsic coefficient identity.
The canonical-normal normalization converts the current-normal derivative
to the endpoint-stable scalar `-H / Q(theta)`. -/
theorem
    fiveNodeContinuedTransverseQ_boundaryCoefficient_eq_neg_recoveredCurvature_mul_energyDivPartner_sq_div_absGapCubed
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (u : FiveNodeProbabilityTangent)
    (hpositive : ∀ i, 0 < fiveNodeProbabilityAffineChart w u i)
    (hsum : ∑ i : Fin 5, fiveNodeProbabilityAffineChart w u i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H)
    (hfactorPolynomial : P * Q - Polynomial.C H =
      Lagrange.nodal Finset.univ mu * (Polynomial.X - Polynomial.C alpha))
    (hrecovery : ∀ i,
      fiveNodeProbabilityAffineChart w u i =
        fiveNodeNodalWeight mu i * (mu i - theta) * Q.eval (mu i))
    (hgap : alpha ≠ theta)
    (coefficient : FiveNodeProbabilityTangent → ℝ)
    (hcoefficient : ContinuousAt coefficient u)
    (hfactor : ∀ᶠ y in nhds u,
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w y)) -
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w y) =
        fiveNodeCanonicalRegularNormal mu
            (fiveNodeProbabilityAffineChart w y) ^ 2 * coefficient y)
    (v : FiveNodeProbabilityTangent)
    (hvNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu)
        (fiveNodeProbabilityAffineChart w u)) v.1 = 1) :
    coefficient u =
      -(fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H theta alpha *
        (H / Q.eval theta) ^ 2 / |alpha - theta| ^ 3) := by
  let x : Fin 5 → ℝ := fiveNodeProbabilityAffineChart w u
  obtain ⟨hPcanonical, henergy, hQraw, hproduct, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hmu
      (by simpa only [x] using hpositive) hP hQ hH hfactorPolynomial
      (by simpa only [x] using hrecovery)
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hH.ne' hi.symm
  have hmap := fiveNode_threeStepWeightPolynomial_map_eq_unnormalized
    hmu (by simpa only [x] using hpositive) (by
      intro i
      rw [hPcanonical]
      exact hPne i)
  have hQcanonical :
      threeStepWeightPolynomial mu (threeStepWeightMap mu x) = Q := by
    rw [hmap]
    exact hQraw
  have hfixed :
      threeStepWeightPolynomial mu x *
          threeStepWeightPolynomial mu (threeStepWeightMap mu x) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu x) := by
    rw [hPcanonical, hQcanonical, henergy]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    exact sub_eq_iff_eq_add.mp hfactorPolynomial
  have htheta : fiveNodeCurrentRecoveryPivot mu x = theta :=
    fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
      hmu (by simpa only [x] using hpositive) hP hQ hH
        hfactorPolynomial (by simpa only [x] using hrecovery)
  have heval (i : Fin 5) : threeStepWeightEval mu x (mu i) ≠ 0 := by
    rw [← threeStepWeightPolynomial_eval, hPcanonical]
    exact hPne i
  have hcurrentZero :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha x = 0 := by
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
      fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hcanonicalZero : fiveNodeCanonicalRegularNormal mu x = 0 := by
    rw [fiveNodeCanonicalRegularNormal_eq_momentNormal hmu
      (by simpa only [x] using hpositive)
      (by simpa only [threeStepWeightPolynomial_eval] using heval)]
    exact
      (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
        hmu alpha (by simpa only [x] using hpositive) heval).1 hcurrentZero
  have hgapCurrent : alpha ≠ fiveNodeCurrentRecoveryPivot mu x := by
    rw [htheta]
    exact hgap
  have hgeneric :=
    fiveNodeContinuedTransverseQ_boundaryCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
      hmu u hpositive hsum (by simpa only [x] using hfixed)
        (by simpa only [x] using hgapCurrent)
        (by simpa only [x] using hcanonicalZero)
        coefficient hcoefficient hfactor v hvNormal
  have hscale :=
    fderiv_fiveNodeContinuedFactorNormalAtCurrentPivot_eq_neg_energy_div_partnerEval_smul_canonical
      hmu (by simpa only [x] using hpositive)
        (by simpa only [x] using hsum) hP hQ hH hfactorPolynomial
        (by simpa only [x] using hrecovery)
  have hcurrentDeriv :
      (fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) x) v.1 =
        -H / Q.eval theta := by
    rw [hscale, ContinuousLinearMap.smul_apply, hvNormal]
    ring
  have hcurrentSquare : (-H / Q.eval theta) ^ 2 =
      (H / Q.eval theta) ^ 2 := by ring
  simpa only [x, hPcanonical, hQcanonical, henergy, htheta,
    hcurrentDeriv, hcurrentSquare] using hgeneric

/-- Automatic non-self-dual form of the recovered coefficient identity.
The normalized canonical direction is constructed from the current-normal
submersion; no tangent is left in the interface. -/
theorem
    fiveNodeContinuedTransverseQ_boundaryCoefficient_eq_neg_recoveredCurvature_of_cubics_ne
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (u : FiveNodeProbabilityTangent)
    (hpositive : ∀ i, 0 < fiveNodeProbabilityAffineChart w u i)
    (hsum : ∑ i : Fin 5, fiveNodeProbabilityAffineChart w u i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hPQ : P ≠ Q) (hH : 0 < H)
    (hfactorPolynomial : P * Q - Polynomial.C H =
      Lagrange.nodal Finset.univ mu * (Polynomial.X - Polynomial.C alpha))
    (hrecovery : ∀ i,
      fiveNodeProbabilityAffineChart w u i =
        fiveNodeNodalWeight mu i * (mu i - theta) * Q.eval (mu i))
    (hgap : alpha ≠ theta)
    (coefficient : FiveNodeProbabilityTangent → ℝ)
    (hcoefficient : ContinuousAt coefficient u)
    (hfactor : ∀ᶠ y in nhds u,
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w y)) -
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w y) =
        fiveNodeCanonicalRegularNormal mu
            (fiveNodeProbabilityAffineChart w y) ^ 2 * coefficient y) :
    coefficient u =
      -(fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H theta alpha *
        (H / Q.eval theta) ^ 2 / |alpha - theta| ^ 3) := by
  let x : Fin 5 → ℝ := fiveNodeProbabilityAffineChart w u
  obtain ⟨hPcanonical, henergy, hQraw, hproduct, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hmu
      (by simpa only [x] using hpositive) hP hQ hH hfactorPolynomial
      (by simpa only [x] using hrecovery)
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hH.ne' hi.symm
  have hmap := fiveNode_threeStepWeightPolynomial_map_eq_unnormalized
    hmu (by simpa only [x] using hpositive) (by
      intro i
      rw [hPcanonical]
      exact hPne i)
  have hQcanonical :
      threeStepWeightPolynomial mu (threeStepWeightMap mu x) = Q := by
    rw [hmap]
    exact hQraw
  have hfixed :
      threeStepWeightPolynomial mu x *
          threeStepWeightPolynomial mu (threeStepWeightMap mu x) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu x) := by
    rw [hPcanonical, hQcanonical, henergy]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    exact sub_eq_iff_eq_add.mp hfactorPolynomial
  have hnonselfdual :
      threeStepWeightPolynomial mu x ≠
        threeStepWeightPolynomial mu (threeStepWeightMap mu x) := by
    rw [hPcanonical, hQcanonical]
    exact hPQ
  obtain ⟨z0, hzsum, hzCurrent⟩ :=
    fiveNodeContinuedCurrentNormal_exists_probabilityDirection_of_cubics_ne
      hmu alpha (by simpa only [x] using hpositive)
        (by simpa only [x] using hsum) hfixed hnonselfdual
  let z : FiveNodeProbabilityTangent := ⟨z0, by
    change ∑ i : Fin 5, z0 i = 0
    exact hzsum⟩
  have hzCurrent' :
      (fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) x)
          z.1 = 1 := by
    simpa only [z] using hzCurrent
  have hscale :=
    fderiv_fiveNodeContinuedFactorNormalAtCurrentPivot_eq_neg_energy_div_partnerEval_smul_canonical
      hmu (by simpa only [x] using hpositive)
        (by simpa only [x] using hsum) hP hQ hH hfactorPolynomial
        (by simpa only [x] using hrecovery)
  let canonicalValue :=
    (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) x) z.1
  have hscaleApply : 1 = (-H / Q.eval theta) * canonicalValue := by
    have happ := congrArg
      (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ ↦ L z.1) hscale
    rw [hzCurrent'] at happ
    simpa only [canonicalValue, ContinuousLinearMap.smul_apply,
      smul_eq_mul] using happ
  have hcanonicalValue : canonicalValue ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hscaleApply
    norm_num at hscaleApply
  let v : FiveNodeProbabilityTangent := canonicalValue⁻¹ • z
  have hvNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) x) v.1 = 1 := by
    change (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) x)
      (canonicalValue⁻¹ • z.1) = 1
    rw [map_smul]
    change canonicalValue⁻¹ * canonicalValue = 1
    exact inv_mul_cancel₀ hcanonicalValue
  exact
    fiveNodeContinuedTransverseQ_boundaryCoefficient_eq_neg_recoveredCurvature_mul_energyDivPartner_sq_div_absGapCubed
      hmu u hpositive hsum hP hQ hH hfactorPolynomial hrecovery hgap
        coefficient hcoefficient hfactor v (by simpa only [x] using hvNormal)

/-- Quantitative endpoint cancellation on the left.  The vanishing face
mass cancels exactly one copy of the closed-interval curvature factor; the
remaining endpoint distance and the transverse scale stay uniformly
positive. -/
private theorem endpoint_left_unit_limit_neg
    {ell r c0 a scale0 unit0 : ℝ}
    {theta curvature scale unit : ℕ → ℝ}
    (hler : ell < r) (hc0 : 0 < c0) (ha : 0 < a)
    (hscale0 : 0 < scale0)
    (htheta : Tendsto theta atTop (nhds ell))
    (hscale : Tendsto scale atTop (nhds scale0))
    (hunit : Tendsto unit atTop (nhds unit0))
    (hthetaIoo : ∀ᶠ n in atTop, theta n ∈ Set.Ioo ell r)
    (hcurvature : ∀ᶠ n in atTop,
      c0 * ((theta n - ell) * (r - theta n)) ≤ curvature n)
    (hidentity : ∀ᶠ n in atTop,
      (a * (theta n - ell)) * unit n = -(curvature n * scale n)) :
    unit0 < 0 := by
  let delta := c0 * (r - ell) * scale0 / (4 * a)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    positivity
  have hthetaFar : ∀ᶠ n in atTop,
      (r - ell) / 2 < r - theta n := by
    have hlim : Tendsto (fun n ↦ r - theta n) atTop (nhds (r - ell)) :=
      tendsto_const_nhds.sub htheta
    exact hlim.eventually (eventually_gt_nhds (by linarith))
  have hscaleFar : ∀ᶠ n in atTop, scale0 / 2 < scale n :=
    hscale.eventually (eventually_gt_nhds (by linarith))
  have hunitBound : ∀ᶠ n in atTop, unit n ≤ -delta := by
    filter_upwards [hthetaFar, hscaleFar, hthetaIoo, hcurvature,
      hidentity] with n hnTheta hnScale hnIoo hnCurvature hnIdentity
    have hd : 0 < theta n - ell := sub_pos.mpr hnIoo.1
    have he : 0 < r - theta n := sub_pos.mpr hnIoo.2
    have hscalePos : 0 < scale n := lt_trans (by linarith) hnScale
    have hproduct :
        ((r - ell) / 2) * (scale0 / 2) <
          (r - theta n) * scale n := by
      exact (mul_lt_mul_of_pos_right hnTheta (by positivity)).trans
        (mul_lt_mul_of_pos_left hnScale he)
    have hc0d : 0 < c0 * (theta n - ell) := mul_pos hc0 hd
    have hlower :
        c0 * (theta n - ell) *
            (((r - ell) / 2) * (scale0 / 2)) <
          c0 * (theta n - ell) * ((r - theta n) * scale n) :=
      mul_lt_mul_of_pos_left hproduct hc0d
    have hcurvScale :
        c0 * ((theta n - ell) * (r - theta n)) * scale n ≤
          curvature n * scale n :=
      mul_le_mul_of_nonneg_right hnCurvature hscalePos.le
    have hmain :
        c0 * (theta n - ell) * (r - ell) * scale0 / 4 <
          curvature n * scale n := by
      have hlower' :
          c0 * (theta n - ell) * (r - ell) * scale0 / 4 <
            c0 * ((theta n - ell) * (r - theta n)) * scale n := by
        calc
          c0 * (theta n - ell) * (r - ell) * scale0 / 4 =
              c0 * (theta n - ell) *
                (((r - ell) / 2) * (scale0 / 2)) := by ring
          _ < c0 * (theta n - ell) *
                ((r - theta n) * scale n) := hlower
          _ = c0 * ((theta n - ell) * (r - theta n)) * scale n := by ring
      exact lt_of_lt_of_le hlower' hcurvScale
    have hdeltaMul :
        delta * (a * (theta n - ell)) =
          c0 * (theta n - ell) * (r - ell) * scale0 / 4 := by
      dsimp only [delta]
      field_simp [ha.ne']
      <;> ring
    have hfacePos : 0 < a * (theta n - ell) := mul_pos ha hd
    have hmul :
        (a * (theta n - ell)) * unit n <
          (a * (theta n - ell)) * (-delta) := by
      rw [hnIdentity]
      rw [show (a * (theta n - ell)) * (-delta) =
          -(delta * (a * (theta n - ell))) by ring, hdeltaMul]
      linarith
    exact (lt_of_mul_lt_mul_left hmul hfacePos.le).le
  have hlimitBound : unit0 ≤ -delta := le_of_tendsto hunit hunitBound
  linarith

/-- Reflected quantitative endpoint cancellation at the right endpoint. -/
private theorem endpoint_right_unit_limit_neg
    {ell r c0 a scale0 unit0 : ℝ}
    {theta curvature scale unit : ℕ → ℝ}
    (hler : ell < r) (hc0 : 0 < c0) (ha : 0 < a)
    (hscale0 : 0 < scale0)
    (htheta : Tendsto theta atTop (nhds r))
    (hscale : Tendsto scale atTop (nhds scale0))
    (hunit : Tendsto unit atTop (nhds unit0))
    (hthetaIoo : ∀ᶠ n in atTop, theta n ∈ Set.Ioo ell r)
    (hcurvature : ∀ᶠ n in atTop,
      c0 * ((theta n - ell) * (r - theta n)) ≤ curvature n)
    (hidentity : ∀ᶠ n in atTop,
      (a * (r - theta n)) * unit n = -(curvature n * scale n)) :
    unit0 < 0 := by
  let delta := c0 * (r - ell) * scale0 / (4 * a)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    positivity
  have hthetaFar : ∀ᶠ n in atTop,
      (r - ell) / 2 < theta n - ell := by
    have hlim : Tendsto (fun n ↦ theta n - ell) atTop (nhds (r - ell)) :=
      htheta.sub tendsto_const_nhds
    exact hlim.eventually (eventually_gt_nhds (by linarith))
  have hscaleFar : ∀ᶠ n in atTop, scale0 / 2 < scale n :=
    hscale.eventually (eventually_gt_nhds (by linarith))
  have hunitBound : ∀ᶠ n in atTop, unit n ≤ -delta := by
    filter_upwards [hthetaFar, hscaleFar, hthetaIoo, hcurvature,
      hidentity] with n hnTheta hnScale hnIoo hnCurvature hnIdentity
    have hd : 0 < theta n - ell := sub_pos.mpr hnIoo.1
    have he : 0 < r - theta n := sub_pos.mpr hnIoo.2
    have hscalePos : 0 < scale n := lt_trans (by linarith) hnScale
    have hproduct :
        ((r - ell) / 2) * (scale0 / 2) <
          (theta n - ell) * scale n := by
      exact (mul_lt_mul_of_pos_right hnTheta (by positivity)).trans
        (mul_lt_mul_of_pos_left hnScale hd)
    have hc0e : 0 < c0 * (r - theta n) := mul_pos hc0 he
    have hlower :
        c0 * (r - theta n) *
            (((r - ell) / 2) * (scale0 / 2)) <
          c0 * (r - theta n) * ((theta n - ell) * scale n) :=
      mul_lt_mul_of_pos_left hproduct hc0e
    have hcurvScale :
        c0 * ((theta n - ell) * (r - theta n)) * scale n ≤
          curvature n * scale n :=
      mul_le_mul_of_nonneg_right hnCurvature hscalePos.le
    have hmain :
        c0 * (r - theta n) * (r - ell) * scale0 / 4 <
          curvature n * scale n := by
      have hlower' :
          c0 * (r - theta n) * (r - ell) * scale0 / 4 <
            c0 * ((theta n - ell) * (r - theta n)) * scale n := by
        calc
          c0 * (r - theta n) * (r - ell) * scale0 / 4 =
              c0 * (r - theta n) *
                (((r - ell) / 2) * (scale0 / 2)) := by ring
          _ < c0 * (r - theta n) *
                ((theta n - ell) * scale n) := hlower
          _ = c0 * ((theta n - ell) * (r - theta n)) * scale n := by ring
      exact lt_of_lt_of_le hlower' hcurvScale
    have hdeltaMul :
        delta * (a * (r - theta n)) =
          c0 * (r - theta n) * (r - ell) * scale0 / 4 := by
      dsimp only [delta]
      field_simp [ha.ne']
      <;> ring
    have hfacePos : 0 < a * (r - theta n) := mul_pos ha he
    have hmul :
        (a * (r - theta n)) * unit n <
          (a * (r - theta n)) * (-delta) := by
      rw [hnIdentity]
      rw [show (a * (r - theta n)) * (-delta) =
          -(delta * (a * (r - theta n))) by ring, hdeltaMul]
      linarith
    exact (lt_of_mul_lt_mul_left hmul hfacePos.le).le
  have hlimitBound : unit0 ≤ -delta := le_of_tendsto hunit hunitBound
  linarith

/-- A recovered fixed-sheet approximation turns the left endpoint
factorization into an actual one-sided decrement.  All cubic expressions
remain in their collision-safe form; in particular no coprimality or root
separation is used. -/
private theorem
    eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_boundary_probabilityChart_left
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha ell r H : ℝ} {P Q : ℝ[X]} {j : Fin 5}
    (hler : ell < r) (hposition : alpha < ell ∨ r < alpha)
    (hwj : w j = 0) (hwpos : ∀ i, i ≠ j → 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormalZero : fiveNodeCanonicalRegularNormal mu w = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (vS vN : FiveNodeProbabilityTangent)
    (hvSj : vS.1 j = 1) (hvNj : vN.1 j = 0)
    (hvSNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vS.1 = 0)
    (hvNNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vN.1 = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hPQ : P ≠ Q) (hH : 0 < H)
    (hfactorPolynomial : P * Q - Polynomial.C H =
      Lagrange.nodal Finset.univ mu * (Polynomial.X - Polynomial.C alpha))
    (weights : ℕ → Fin 5 → ℝ) (pivot : ℕ → ℝ)
    (hweights : Tendsto weights atTop (nhds w))
    (hpivot : Tendsto pivot atTop (nhds ell))
    (hweightsPos : ∀ n i, 0 < weights n i)
    (hweightsSum : ∀ n, ∑ i : Fin 5, weights n i = 1)
    (hrecovery : ∀ n i, weights n i = fiveNodeNodalWeight mu i *
      (mu i - pivot n) * Q.eval (mu i))
    (hmuJ : mu j = ell)
    (hpivotIoo : ∀ n, pivot n ∈ Set.Ioo ell r)
    (hQell : Q.eval ell ≠ 0)
    {c0 : ℝ} (hc0 : 0 < c0)
    (hcurvature : ∀ t ∈ Set.Icc ell r,
      c0 * ((t - ell) * (r - t)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H t alpha) :
    ∀ᶠ u : FiveNodeProbabilityTangent in nhds 0,
      0 ≤ fiveNodeProbabilityAffineChart w u j →
        fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w u)) ≤
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w u) := by
  obtain ⟨coefficient, unit, hcoefficient0, hunit0,
      hcoefficientNear, hcoefficientFace, hfactor⟩ :=
    fiveNodeContinuedTransverseQ_boundary_probabilityChart_exists_face_canonicalNormal_sq_factor
      hmu alpha j hwj hwpos hsum hdet henergy hdetNext henergyNext
        heval hnormalZero hgap vS vN hvSj hvNj hvSNormal hvNNormal
  let z : ℕ → FiveNodeProbabilityTangent := fun n ↦
    ⟨weights n - w, by
      change ∑ i : Fin 5, (weights n i - w i) = 0
      rw [Finset.sum_sub_distrib, hweightsSum n, hsum]
      ring⟩
  have hchart (n : ℕ) :
      fiveNodeProbabilityAffineChart w (z n) = weights n := by
    funext i
    simp [z, fiveNodeProbabilityAffineChart]
  have hz : Tendsto z atTop (nhds 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ weights n - w) atTop
      (nhds (0 : Fin 5 → ℝ))
    have hz' : Tendsto (fun n ↦ weights n - w) atTop (nhds (w - w)) :=
      hweights.sub tendsto_const_nhds
    simpa only [sub_self] using hz'
  let a := -(fiveNodeNodalWeight mu j * Q.eval (mu j))
  have hface (n : ℕ) : weights n j = a * (pivot n - ell) := by
    rw [hrecovery n j]
    dsimp only [a]
    rw [hmuJ]
    ring
  have ha : 0 < a := by
    have hp := hweightsPos 0 j
    rw [hface 0] at hp
    by_contra hnot
    have hanonpos : a ≤ 0 := le_of_not_gt hnot
    have hdist : 0 ≤ pivot 0 - ell := sub_nonneg.mpr (hpivotIoo 0).1.le
    have := mul_nonpos_of_nonpos_of_nonneg hanonpos hdist
    linarith
  have halphaEll : alpha ≠ ell := by
    rcases hposition with hleft | hright
    · exact ne_of_lt hleft
    · exact ne_of_gt (lt_trans hler hright)
  let scale : ℝ → ℝ := fun t ↦
    (H / Q.eval t) ^ 2 / |alpha - t| ^ 3
  have hQcontinuous : ContinuousAt (fun t : ℝ ↦ Q.eval t) ell := by
    simpa [Polynomial.aeval_def] using
      (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) Q ⊤).contDiffAt.continuousAt
  have habsContinuous : ContinuousAt (fun t : ℝ ↦ |alpha - t|) ell :=
    (continuousAt_const.sub continuousAt_id).abs
  have hscaleContinuous : ContinuousAt scale ell := by
    dsimp only [scale]
    exact ((continuousAt_const.div hQcontinuous hQell).pow 2).div
      (habsContinuous.pow 3)
      (pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr halphaEll)))
  have hscale : Tendsto (fun n ↦ scale (pivot n)) atTop
      (nhds (scale ell)) := hscaleContinuous.tendsto.comp hpivot
  have hscale0 : 0 < scale ell := by
    dsimp only [scale]
    positivity
  have hunit : Tendsto (fun n ↦ unit (z n)) atTop (nhds (unit 0)) :=
    hunit0.tendsto.comp hz
  rcases mem_nhds_iff.mp hfactor with
    ⟨U, hUSub, hUOpen, hzeroU⟩
  have hzU : ∀ᶠ n in atTop, z n ∈ U :=
    hz.eventually (hUOpen.mem_nhds hzeroU)
  have hzCoefficient : ∀ᶠ n in atTop, ContinuousAt coefficient (z n) :=
    hz.eventually hcoefficientNear
  have hzFace : ∀ᶠ n in atTop,
      coefficient (z n) =
        fiveNodeProbabilityAffineChart w (z n) j * unit (z n) :=
    hz.eventually hcoefficientFace
  have hfaceContinuous : Continuous
      (fun y : FiveNodeProbabilityTangent ↦
        fiveNodeProbabilityAffineChart w y j) := by
    change Continuous (fun y : FiveNodeProbabilityTangent ↦ w j + y.1 j)
    exact continuous_const.add ((continuous_apply j).comp
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.continuous)
  have hidentity : ∀ᶠ n in atTop,
      (a * (pivot n - ell)) * unit (z n) =
        -(fiveNodeMissingRootCurvature P Q
            (fiveNodeCompletedNodalPolynomial mu alpha) H (pivot n) alpha *
          scale (pivot n)) := by
    filter_upwards [hzU, hzCoefficient, hzFace] with
      n hnU hnCoefficient hnFace
    have hpositiveFace :
        0 < fiveNodeProbabilityAffineChart w (z n) j := by
      rw [hchart n]
      exact hweightsPos n j
    have hfactorAt : ∀ᶠ y in nhds (z n),
        fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu
                (fiveNodeProbabilityAffineChart w y)) -
            fiveNodeContinuedTransverseQ mu alpha
              (fiveNodeProbabilityAffineChart w y) =
          fiveNodeCanonicalRegularNormal mu
              (fiveNodeProbabilityAffineChart w y) ^ 2 * coefficient y := by
      filter_upwards [hUOpen.mem_nhds hnU,
        hfaceContinuous.continuousAt.tendsto.eventually
          (eventually_gt_nhds hpositiveFace)] with y hyU hyFace
      exact hUSub hyU hyFace.le
    have hgapPivot : alpha ≠ pivot n := by
      rcases hposition with hleft | hright
      · exact ne_of_lt (lt_trans hleft (hpivotIoo n).1)
      · exact ne_of_gt (lt_trans (hpivotIoo n).2 hright)
    have hcoefficientFormula :=
      fiveNodeContinuedTransverseQ_boundaryCoefficient_eq_neg_recoveredCurvature_of_cubics_ne
        hmu (z n) (by simpa only [hchart n] using hweightsPos n)
          (by simpa only [hchart n] using hweightsSum n)
          hP hQ hPQ hH hfactorPolynomial
          (by simpa only [hchart n] using hrecovery n)
          hgapPivot coefficient hnCoefficient hfactorAt
    calc
      (a * (pivot n - ell)) * unit (z n) = coefficient (z n) := by
        rw [← hface n, ← hchart n]
        exact hnFace.symm
      _ = _ := by
        rw [hcoefficientFormula]
        dsimp only [scale]
        ring
  have hthetaIoo : ∀ᶠ n in atTop, pivot n ∈ Set.Ioo ell r :=
    Filter.Eventually.of_forall hpivotIoo
  have hcurvatureEventually : ∀ᶠ n in atTop,
      c0 * ((pivot n - ell) * (r - pivot n)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H (pivot n) alpha :=
    Filter.Eventually.of_forall fun n ↦
      hcurvature (pivot n) ⟨(hpivotIoo n).1.le, (hpivotIoo n).2.le⟩
  have hunitNeg : unit 0 < 0 :=
    endpoint_left_unit_limit_neg hler hc0 ha hscale0 hpivot hscale hunit
      hthetaIoo hcurvatureEventually hidentity
  have hunitNear : ∀ᶠ y in nhds (0 : FiveNodeProbabilityTangent),
      unit y < 0 := hunit0.tendsto.eventually (eventually_lt_nhds hunitNeg)
  filter_upwards [hunitNear, hcoefficientFace, hfactor] with
      y hyUnit hyFace hyFactor hfaceNonneg
  have hcoefficientNonpos : coefficient y ≤ 0 := by
    rw [hyFace]
    exact mul_nonpos_of_nonneg_of_nonpos hfaceNonneg hyUnit.le
  have hdiffNonpos :
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w y)) -
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w y) ≤ 0 := by
    rw [hyFactor hfaceNonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hcoefficientNonpos
  linarith

/-- Right-endpoint reflection of the preceding local decrement theorem. -/
private theorem
    eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_boundary_probabilityChart_right
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha ell r H : ℝ} {P Q : ℝ[X]} {j : Fin 5}
    (hler : ell < r) (hposition : alpha < ell ∨ r < alpha)
    (hwj : w j = 0) (hwpos : ∀ i, i ≠ j → 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormalZero : fiveNodeCanonicalRegularNormal mu w = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (vS vN : FiveNodeProbabilityTangent)
    (hvSj : vS.1 j = 1) (hvNj : vN.1 j = 0)
    (hvSNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vS.1 = 0)
    (hvNNormal :
      (fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w) vN.1 = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hPQ : P ≠ Q) (hH : 0 < H)
    (hfactorPolynomial : P * Q - Polynomial.C H =
      Lagrange.nodal Finset.univ mu * (Polynomial.X - Polynomial.C alpha))
    (weights : ℕ → Fin 5 → ℝ) (pivot : ℕ → ℝ)
    (hweights : Tendsto weights atTop (nhds w))
    (hpivot : Tendsto pivot atTop (nhds r))
    (hweightsPos : ∀ n i, 0 < weights n i)
    (hweightsSum : ∀ n, ∑ i : Fin 5, weights n i = 1)
    (hrecovery : ∀ n i, weights n i = fiveNodeNodalWeight mu i *
      (mu i - pivot n) * Q.eval (mu i))
    (hmuJ : mu j = r)
    (hpivotIoo : ∀ n, pivot n ∈ Set.Ioo ell r)
    (hQr : Q.eval r ≠ 0)
    {c0 : ℝ} (hc0 : 0 < c0)
    (hcurvature : ∀ t ∈ Set.Icc ell r,
      c0 * ((t - ell) * (r - t)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H t alpha) :
    ∀ᶠ u : FiveNodeProbabilityTangent in nhds 0,
      0 ≤ fiveNodeProbabilityAffineChart w u j →
        fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w u)) ≤
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w u) := by
  obtain ⟨coefficient, unit, hcoefficient0, hunit0,
      hcoefficientNear, hcoefficientFace, hfactor⟩ :=
    fiveNodeContinuedTransverseQ_boundary_probabilityChart_exists_face_canonicalNormal_sq_factor
      hmu alpha j hwj hwpos hsum hdet henergy hdetNext henergyNext
        heval hnormalZero hgap vS vN hvSj hvNj hvSNormal hvNNormal
  let z : ℕ → FiveNodeProbabilityTangent := fun n ↦
    ⟨weights n - w, by
      change ∑ i : Fin 5, (weights n i - w i) = 0
      rw [Finset.sum_sub_distrib, hweightsSum n, hsum]
      ring⟩
  have hchart (n : ℕ) :
      fiveNodeProbabilityAffineChart w (z n) = weights n := by
    funext i
    simp [z, fiveNodeProbabilityAffineChart]
  have hz : Tendsto z atTop (nhds 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ weights n - w) atTop
      (nhds (0 : Fin 5 → ℝ))
    have hz' : Tendsto (fun n ↦ weights n - w) atTop (nhds (w - w)) :=
      hweights.sub tendsto_const_nhds
    simpa only [sub_self] using hz'
  let a := fiveNodeNodalWeight mu j * Q.eval (mu j)
  have hface (n : ℕ) : weights n j = a * (r - pivot n) := by
    rw [hrecovery n j]
    dsimp only [a]
    rw [hmuJ]
    ring
  have ha : 0 < a := by
    have hp := hweightsPos 0 j
    rw [hface 0] at hp
    by_contra hnot
    have hanonpos : a ≤ 0 := le_of_not_gt hnot
    have hdist : 0 ≤ r - pivot 0 := sub_nonneg.mpr (hpivotIoo 0).2.le
    have := mul_nonpos_of_nonpos_of_nonneg hanonpos hdist
    linarith
  have halphaR : alpha ≠ r := by
    rcases hposition with hleft | hright
    · exact ne_of_lt (lt_trans hleft hler)
    · exact ne_of_gt hright
  let scale : ℝ → ℝ := fun t ↦
    (H / Q.eval t) ^ 2 / |alpha - t| ^ 3
  have hQcontinuous : ContinuousAt (fun t : ℝ ↦ Q.eval t) r := by
    simpa [Polynomial.aeval_def] using
      (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) Q ⊤).contDiffAt.continuousAt
  have habsContinuous : ContinuousAt (fun t : ℝ ↦ |alpha - t|) r :=
    (continuousAt_const.sub continuousAt_id).abs
  have hscaleContinuous : ContinuousAt scale r := by
    dsimp only [scale]
    exact ((continuousAt_const.div hQcontinuous hQr).pow 2).div
      (habsContinuous.pow 3)
      (pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr halphaR)))
  have hscale : Tendsto (fun n ↦ scale (pivot n)) atTop
      (nhds (scale r)) := hscaleContinuous.tendsto.comp hpivot
  have hscale0 : 0 < scale r := by
    dsimp only [scale]
    positivity
  have hunit : Tendsto (fun n ↦ unit (z n)) atTop (nhds (unit 0)) :=
    hunit0.tendsto.comp hz
  rcases mem_nhds_iff.mp hfactor with
    ⟨U, hUSub, hUOpen, hzeroU⟩
  have hzU : ∀ᶠ n in atTop, z n ∈ U :=
    hz.eventually (hUOpen.mem_nhds hzeroU)
  have hzCoefficient : ∀ᶠ n in atTop, ContinuousAt coefficient (z n) :=
    hz.eventually hcoefficientNear
  have hzFace : ∀ᶠ n in atTop,
      coefficient (z n) =
        fiveNodeProbabilityAffineChart w (z n) j * unit (z n) :=
    hz.eventually hcoefficientFace
  have hfaceContinuous : Continuous
      (fun y : FiveNodeProbabilityTangent ↦
        fiveNodeProbabilityAffineChart w y j) := by
    change Continuous (fun y : FiveNodeProbabilityTangent ↦ w j + y.1 j)
    exact continuous_const.add ((continuous_apply j).comp
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.continuous)
  have hidentity : ∀ᶠ n in atTop,
      (a * (r - pivot n)) * unit (z n) =
        -(fiveNodeMissingRootCurvature P Q
            (fiveNodeCompletedNodalPolynomial mu alpha) H (pivot n) alpha *
          scale (pivot n)) := by
    filter_upwards [hzU, hzCoefficient, hzFace] with
      n hnU hnCoefficient hnFace
    have hpositiveFace :
        0 < fiveNodeProbabilityAffineChart w (z n) j := by
      rw [hchart n]
      exact hweightsPos n j
    have hfactorAt : ∀ᶠ y in nhds (z n),
        fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu
                (fiveNodeProbabilityAffineChart w y)) -
            fiveNodeContinuedTransverseQ mu alpha
              (fiveNodeProbabilityAffineChart w y) =
          fiveNodeCanonicalRegularNormal mu
              (fiveNodeProbabilityAffineChart w y) ^ 2 * coefficient y := by
      filter_upwards [hUOpen.mem_nhds hnU,
        hfaceContinuous.continuousAt.tendsto.eventually
          (eventually_gt_nhds hpositiveFace)] with y hyU hyFace
      exact hUSub hyU hyFace.le
    have hgapPivot : alpha ≠ pivot n := by
      rcases hposition with hleft | hright
      · exact ne_of_lt (lt_trans hleft (hpivotIoo n).1)
      · exact ne_of_gt (lt_trans (hpivotIoo n).2 hright)
    have hcoefficientFormula :=
      fiveNodeContinuedTransverseQ_boundaryCoefficient_eq_neg_recoveredCurvature_of_cubics_ne
        hmu (z n) (by simpa only [hchart n] using hweightsPos n)
          (by simpa only [hchart n] using hweightsSum n)
          hP hQ hPQ hH hfactorPolynomial
          (by simpa only [hchart n] using hrecovery n)
          hgapPivot coefficient hnCoefficient hfactorAt
    calc
      (a * (r - pivot n)) * unit (z n) = coefficient (z n) := by
        rw [← hface n, ← hchart n]
        exact hnFace.symm
      _ = _ := by
        rw [hcoefficientFormula]
        dsimp only [scale]
        ring
  have hthetaIoo : ∀ᶠ n in atTop, pivot n ∈ Set.Ioo ell r :=
    Filter.Eventually.of_forall hpivotIoo
  have hcurvatureEventually : ∀ᶠ n in atTop,
      c0 * ((pivot n - ell) * (r - pivot n)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H (pivot n) alpha :=
    Filter.Eventually.of_forall fun n ↦
      hcurvature (pivot n) ⟨(hpivotIoo n).1.le, (hpivotIoo n).2.le⟩
  have hunitNeg : unit 0 < 0 :=
    endpoint_right_unit_limit_neg hler hc0 ha hscale0 hpivot hscale hunit
      hthetaIoo hcurvatureEventually hidentity
  have hunitNear : ∀ᶠ y in nhds (0 : FiveNodeProbabilityTangent),
      unit y < 0 := hunit0.tendsto.eventually (eventually_lt_nhds hunitNeg)
  filter_upwards [hunitNear, hcoefficientFace, hfactor] with
      y hyUnit hyFace hyFactor hfaceNonneg
  have hcoefficientNonpos : coefficient y ≤ 0 := by
    rw [hyFace]
    exact mul_nonpos_of_nonneg_of_nonpos hfaceNonneg hyUnit.le
  have hdiffNonpos :
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w y)) -
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w y) ≤ 0 := by
    rw [hyFactor hfaceNonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hcoefficientNonpos
  linarith

/-- A non-self-dual positive fixed pair with positive missing-root curvature
has a continued-`q` decrement on a full relative neighborhood in
the probability hyperplane. The normalized current-normal direction is
constructed intrinsically, so this remains valid at common cubic roots and
missing-root/node collisions. -/
theorem
    eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_probabilityChart_of_cubics_ne_of_curvature_pos
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (hnonselfdual : threeStepWeightPolynomial mu w ≠
      threeStepWeightPolynomial mu (threeStepWeightMap mu w))
    (hcurvature : 0 < fiveNodeMissingRootCurvature
      (threeStepWeightPolynomial mu w)
      (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
      (fiveNodeCompletedNodalPolynomial mu alpha)
      (threeStepWeightEnergy mu w)
      (fiveNodeCurrentRecoveryPivot mu w) alpha) :
    ∀ᶠ u : FiveNodeProbabilityTangent in nhds 0,
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu
            (fiveNodeProbabilityAffineChart w u)) ≤
        fiveNodeContinuedTransverseQ mu alpha
          (fiveNodeProbabilityAffineChart w u) := by
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun G : ℝ[X] ↦ G.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul], zero_add] at hnode
    rw [threeStepWeightPolynomial_eval, hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  have hnormalPolynomial :
      fiveNodeContinuedFactorNormalPolynomial mu alpha w = 0 := by
    rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
    unfold fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hnormalZero :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0 := by
    rw [← fiveNodeContinuedFactorNormalPolynomial_eval_currentPivot]
    rw [hnormalPolynomial]
    simp
  obtain ⟨z₀, hz₀sum, hz₀Normal⟩ :=
    fiveNodeContinuedCurrentNormal_exists_probabilityDirection_of_cubics_ne
      hmu alpha hw hsum hfixed hnonselfdual
  let z : FiveNodeProbabilityTangent := ⟨z₀, by
    change ∑ i : Fin 5, z₀ i = 0
    exact hz₀sum⟩
  have hzNormal :
      (fderiv ℝ
        (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z.1 = 1 := by
    simpa only [z] using hz₀Normal
  have hcoefficient :=
    fiveNodeContinuedTransverseQ_probabilityChart_hadamardCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
      hmu hw hsum hfixed hgap z
  have hcoefficientNeg :
      secondOrderHadamardCoefficient
        (fun u : FiveNodeProbabilityTangent ↦
          fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu
                (fiveNodeProbabilityAffineChart w u)) -
            fiveNodeContinuedTransverseQ mu alpha
              (fiveNodeProbabilityAffineChart w u))
        0 z 0 < 0 := by
    rw [hcoefficient, hzNormal]
    have habs : 0 < |alpha - fiveNodeCurrentRecoveryPivot mu w| :=
      abs_pos.mpr (sub_ne_zero.mpr hgap)
    norm_num only [one_pow, mul_one]
    exact neg_lt_zero.mpr (div_pos hcurvature (pow_pos habs 3))
  exact
    eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_probabilityChart
      hmu alpha hw hsum heval hnormalZero hgap z hzNormal hcoefficientNeg

/-- Every completion cluster point has a relative probability-chart
neighborhood on which the two-block return does not increase the
continued transverse quotient. At an interior point this is the strict
curvature theorem; at an endpoint the face factor is cancelled by positive
recovered approximants. The endpoint coordinate pair is supplied by the
strict cluster conormal law. -/
theorem
    eventually_fiveNodeCompletion_cluster_returnIncrement_nonpos_on_probabilityChart_of_positiveOmega
    {kappa : Type*} [Fintype kappa] [DecidableEq kappa]
    {lam : kappa → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → kappa → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w₀ w : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    let mu := orderedCompletionSpectrum hlam data hcard
    ∀ᶠ u : FiveNodeProbabilityTangent in nhds 0,
      (∀ i, 0 ≤ fiveNodeProbabilityAffineChart w u i) →
        fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu
              (fiveNodeProbabilityAffineChart w u)) ≤
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w u) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  let H := data.energy
  let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
  let raw := threeStepUnnormalizedNextWeight mu w
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorCommon :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa only [← hnodal] using hfactor
  have hfactorPolynomial : P * Q - C H =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, H, threeStepCompletionPolynomial] using hfactorCommon
  have hP : P.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cEven
  have hQ : Q.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cOdd
  have hPQ : P ≠ Q := by
    simpa only [P, Q] using
      threeStepLimitPolynomials_ne_of_completionNeutralIndices_nonempty
        data hneutral
  obtain ⟨theta₀, htheta₀, hgeom, hrec₀⟩ :=
    fiveNodeCompletion_positiveOmega_commonSecondKindInterlacing
      hlam hblock hnonzero data hcard hfactorCommon hw₀Cluster hw₀pos
  obtain ⟨hw, hdet, hPcanonical, henergy, hdetRaw,
      hQraw, hprod⟩ :=
    fiveNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero data hcard hwCluster
  have hmass : ∑ i : Fin 5, w i = 1 :=
    (fiveNodeCompletion_cluster_mem_stdSimplex
      hlam hnonzero data hcard hwCluster).2
  have hmass₀ : ∑ i : Fin 5, w₀ i = 1 :=
    (fiveNodeCompletion_cluster_mem_stdSimplex
      hlam hnonzero data hcard hw₀Cluster).2
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprod i
    rw [hz, zero_mul] at hi
    exact data.energy_pos.ne' hi.symm
  have hQne (i : Fin 5) : Q.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprod i
    rw [hz, mul_zero] at hi
    exact data.energy_pos.ne' hi.symm
  have hrawRecovery : ∀ i,
      w i * P.eval (mu i) = H *
        fiveNodeNodalWeight mu i * (mu i - theta) := by
    intro i
    simpa [P, H, mu, theta, threeStepLimitPolynomial_eval] using
      orderedCompletionRetraction_mapClusterPt_recovery
        hlam hblock data hcard hwCluster i
  have hrecovery : ∀ i, w i = fiveNodeNodalWeight mu i *
      (mu i - theta) * Q.eval (mu i) :=
    fiveNode_fixedPair_recovery_of_raw data.energy_pos hrawRecovery hprod
  obtain ⟨weights, pivot, hweights, hpivot, hweightsPos,
      hweightsSum, hweightsRecovery⟩ :=
    fiveNode_recoveredFixedPair_exists_positive_approximation
      hw hmass hw₀pos hmass₀ hrecovery hrec₀
  have hcurrentPivot : fiveNodeCurrentRecoveryPivot mu w = theta := by
    dsimp only [theta]
    unfold fiveNodeCurrentRecoveryPivot fiveNodeCompletionRecoveryPivot
    dsimp only [mu]
    rw [← threeStepWeightPolynomial_eval,
      hPcanonical, threeStepLimitPolynomial_eval, henergy]
  obtain ⟨ell, r, c0, hinterval, hler, hposition,
      hthetaIcc, hpivotIoo, hc0, hcurvature⟩ :
      ∃ ell r c0 : ℝ,
        ((ell = mu 1 ∧ r = mu 2) ∨
          (ell = mu 2 ∧ r = mu 3)) ∧
        ell < r ∧ (alpha < ell ∨ r < alpha) ∧
        theta ∈ Set.Icc ell r ∧
        (∀ n, pivot n ∈ Set.Ioo ell r) ∧
        0 < c0 ∧
        ∀ t ∈ Set.Icc ell r,
          c0 * ((t - ell) * (r - t)) ≤
            fiveNodeMissingRootCurvature P Q
              (fiveNodeCompletedNodalPolynomial mu alpha) H t alpha := by
    cases hgeom with
    | lower hthetaLeft hthetaRight hPinter hQinter =>
        have halpha : mu 2 < alpha := by
          obtain ⟨a, b, d, hfac, ha, hb, hd, hba, had⟩ := hPinter
          exact hb.1.trans hba
        obtain ⟨c0, hc0, hcurv⟩ :=
          exists_fiveNodeMissingRootCurvature_lower_closed_uniform_factor
            hord hPinter hQinter data.energy_pos
        have hthetaClosed : theta ∈ Set.Icc (mu 1) (mu 2) :=
          fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
            hw hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrecovery hrec₀
        have hpivotOpen (n : ℕ) : pivot n ∈ Set.Ioo (mu 1) (mu 2) := by
          have hclosed :=
            fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
              (fun i ↦ (hweightsPos n i).le) hw₀pos
                ⟨hthetaLeft, hthetaRight⟩
                (hweightsRecovery n) hrec₀
          have hne := fiveNode_positive_recovery_parameter_ne_nodes
            (hweightsPos n) (hweightsRecovery n)
          exact ⟨lt_of_le_of_ne hclosed.1 (hne 1).symm,
            lt_of_le_of_ne hclosed.2 (hne 2)⟩
        exact ⟨mu 1, mu 2, c0, Or.inl ⟨rfl, rfl⟩,
          hord.2.1, Or.inr halpha, hthetaClosed, hpivotOpen,
          hc0, hcurv⟩
    | upper hthetaLeft hthetaRight hPinter hQinter =>
        have halpha : alpha < mu 2 := by
          obtain ⟨a, b, d, hfac, ha, hb, hd, hab, hab'⟩ := hPinter
          exact hab'.trans hb.2
        obtain ⟨c0, hc0, hcurv⟩ :=
          exists_fiveNodeMissingRootCurvature_upper_closed_uniform_factor
            hord hPinter hQinter data.energy_pos
        have hthetaClosed : theta ∈ Set.Icc (mu 2) (mu 3) :=
          fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
            hw hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrecovery hrec₀
        have hpivotOpen (n : ℕ) : pivot n ∈ Set.Ioo (mu 2) (mu 3) := by
          have hclosed :=
            fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
              (fun i ↦ (hweightsPos n i).le) hw₀pos
                ⟨hthetaLeft, hthetaRight⟩
                (hweightsRecovery n) hrec₀
          have hne := fiveNode_positive_recovery_parameter_ne_nodes
            (hweightsPos n) (hweightsRecovery n)
          exact ⟨lt_of_le_of_ne hclosed.1 (hne 2).symm,
            lt_of_le_of_ne hclosed.2 (hne 3)⟩
        exact ⟨mu 2, mu 3, c0, Or.inr ⟨rfl, rfl⟩,
          hord.2.2.1, Or.inl halpha, hthetaClosed, hpivotOpen,
          hc0, hcurv⟩
  have hgapTheta : alpha ≠ theta := by
    rcases hposition with hleft | hright
    · exact ne_of_lt (lt_of_lt_of_le hleft hthetaIcc.1)
    · exact ne_of_gt (lt_of_le_of_lt hthetaIcc.2 hright)
  have hgapCurrent : alpha ≠ fiveNodeCurrentRecoveryPivot mu w := by
    rw [hcurrentPivot]
    exact hgapTheta
  have htransverse :=
    fiveNodeCompletion_cluster_zeroExternal_transverseJointRegular
      hlam hblock hnonzero data hcard hwCluster hgapTheta
  have hproductActual : ∀ i,
      (threeStepWeightPolynomial mu w).eval (mu i) *
        (threeStepWeightPolynomial mu raw).eval (mu i) = H := by
    intro i
    rw [hPcanonical, hQraw]
    simpa only [mu, H] using hprod i
  have hreturned : fiveNodeExternalReturnedCoreRescaled
      mu lam w H 0 = w :=
    fiveNodeExternalReturnedCoreRescaled_zero_of_product
      data.energy_pos.ne' hproductActual
  have hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0 := by
    have ht := htransverse.2.2.1
    change (finiteMomentGram 3 mu
      (threeStepWeightMap mu
        (fiveNodeExternalReturnedCoreRescaled mu lam w H 0))).det ≠ 0 at ht
    rw [hreturned] at ht
    exact ht
  have hmapEq : threeStepWeightMap mu w =
      fun i ↦ H⁻¹ * raw i := by
    funext i
    dsimp only [raw, H, threeStepUnnormalizedNextWeight, threeStepWeightMap]
    rw [← threeStepWeightPolynomial_eval, henergy]
    field_simp [data.energy_pos.ne']
  have hdetScaled :
      (finiteMomentGram 3 mu (fun i ↦ H⁻¹ * raw i)).det ≠ 0 := by
    rw [← hmapEq]
    exact hdetNext
  have hQmap :
      threeStepWeightPolynomial mu (threeStepWeightMap mu w) = Q := by
    rw [hmapEq]
    exact (threeStepWeightPolynomial_const_mul
      (inv_ne_zero data.energy_pos.ne') hdetRaw hdetScaled).trans hQraw
  have hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          C (threeStepWeightEnergy mu w) := by
    rw [hPcanonical, hQmap, henergy]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    exact sub_eq_iff_eq_add.mp hfactorPolynomial
  have henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0 := by
    have henergyNe : threeStepWeightEnergy mu w ≠ 0 := by
      rw [henergy]
      exact data.energy_pos.ne'
    rw [fiveNode_threeStepWeightEnergy_map_eq_of_regular_fixedSheet
      henergyNe hmass hfixed,
      henergy]
    exact data.energy_pos.ne'
  by_cases hpositive : ∀ i, 0 < w i
  · have hthetaOpen : theta ∈ Set.Ioo ell r := by
      have hne := fiveNode_positive_recovery_parameter_ne_nodes
        hpositive hrecovery
      rcases hinterval with hinter | hinter
      · rw [hinter.1, hinter.2] at hthetaIcc ⊢
        exact ⟨lt_of_le_of_ne hthetaIcc.1 (hne 1).symm,
          lt_of_le_of_ne hthetaIcc.2 (hne 2)⟩
      · rw [hinter.1, hinter.2] at hthetaIcc ⊢
        exact ⟨lt_of_le_of_ne hthetaIcc.1 (hne 2).symm,
          lt_of_le_of_ne hthetaIcc.2 (hne 3)⟩
    have hcurvLower := hcurvature theta hthetaIcc
    have hdist : 0 < (theta - ell) * (r - theta) :=
      mul_pos (sub_pos.mpr hthetaOpen.1) (sub_pos.mpr hthetaOpen.2)
    have hcurvaturePos : 0 < fiveNodeMissingRootCurvature
        (threeStepWeightPolynomial mu w)
        (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
        (fiveNodeCompletedNodalPolynomial mu alpha)
        (threeStepWeightEnergy mu w)
        (fiveNodeCurrentRecoveryPivot mu w) alpha := by
      rw [hPcanonical, hQmap, henergy, hcurrentPivot]
      exact lt_of_lt_of_le (mul_pos hc0 hdist) hcurvLower
    have hnonselfdual :
        threeStepWeightPolynomial mu w ≠
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) := by
      rw [hPcanonical, hQmap]
      exact hPQ
    have hlocal :=
      eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_probabilityChart_of_cubics_ne_of_curvature_pos
        hmu hpositive hmass hfixed hgapCurrent hnonselfdual hcurvaturePos
    filter_upwards [hlocal] with u hu _
    exact hu
  · push_neg at hpositive
    obtain ⟨j, hjNotPos⟩ := hpositive
    have hwj : w j = 0 := le_antisymm hjNotPos (hw j)
    have hthetaJ : theta = mu j := by
      have hj : (fiveNodeNodalWeight mu j * Q.eval (mu j)) *
          (mu j - theta) = 0 := by
        calc
          _ = fiveNodeNodalWeight mu j * (mu j - theta) *
              Q.eval (mu j) := by ring
          _ = w j := (hrecovery j).symm
          _ = 0 := hwj
      have hcoeff : fiveNodeNodalWeight mu j * Q.eval (mu j) ≠ 0 :=
        mul_ne_zero (fiveNode_nodalWeight_ne_zero hmu j) (hQne j)
      have := (mul_eq_zero.mp hj).resolve_left hcoeff
      linarith
    have hwpos : ∀ i, i ≠ j → 0 < w i := by
      intro i hij
      have hnonneg := hw i
      apply lt_of_le_of_ne hnonneg
      intro hzero
      have hwi : w i = 0 := hzero.symm
      have hi : (fiveNodeNodalWeight mu i * Q.eval (mu i)) *
          (mu i - theta) = 0 := by
        calc
          _ = fiveNodeNodalWeight mu i * (mu i - theta) *
              Q.eval (mu i) := by ring
          _ = w i := (hrecovery i).symm
          _ = 0 := hwi
      have hcoeff : fiveNodeNodalWeight mu i * Q.eval (mu i) ≠ 0 :=
        mul_ne_zero (fiveNode_nodalWeight_ne_zero hmu i) (hQne i)
      have hitheta := (mul_eq_zero.mp hi).resolve_left hcoeff
      have hmueq : mu i = mu j := by linarith
      exact hij (hmu hmueq)
    have hthetaEndpoint : theta = ell ∨ theta = r := by
      rcases hinterval with hinter | hinter
      · rw [hinter.1, hinter.2] at hthetaIcc ⊢
        fin_cases j <;> simp_all
        · linarith [hord.1]
        · linarith [hord.2.2.1]
        · linarith [hord.2.2.1, hord.2.2.2]
      · rw [hinter.1, hinter.2] at hthetaIcc ⊢
        fin_cases j <;> simp_all
        · linarith [hord.1, hord.2.1]
        · linarith [hord.2.1]
        · linarith [hord.2.2.2]
    have heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0 := by
      intro i
      rw [← threeStepWeightPolynomial_eval, hPcanonical]
      exact hPne i
    have hnormalApprox (n : ℕ) :
        fiveNodeCanonicalRegularNormal mu (weights n) = 0 := by
      obtain ⟨hPn, hHn, hQrawn, hprodn, _, _, _⟩ :=
        fiveNode_positive_recoveredFixedPair_data hmu
          (hweightsPos n) hP hQ data.energy_pos hfactorPolynomial
          (hweightsRecovery n)
      have hevaln (i : Fin 5) :
          threeStepWeightEval mu (weights n) (mu i) ≠ 0 := by
        rw [← threeStepWeightPolynomial_eval, hPn]
        exact hPne i
      have hQmapn : threeStepWeightPolynomial mu
          (threeStepWeightMap mu (weights n)) = Q := by
        rw [fiveNode_threeStepWeightPolynomial_map_eq_unnormalized
          hmu (hweightsPos n) (by
            simpa only [threeStepWeightPolynomial_eval] using hevaln)]
        exact hQrawn
      have hfixedn :
          threeStepWeightPolynomial mu (weights n) *
              threeStepWeightPolynomial mu
                (threeStepWeightMap mu (weights n)) =
            fiveNodeCompletedNodalPolynomial mu alpha +
              C (threeStepWeightEnergy mu (weights n)) := by
        rw [hPn, hQmapn, hHn]
        rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
        exact sub_eq_iff_eq_add.mp hfactorPolynomial
      have hcurrentZero : fiveNodeContinuedFactorNormalAtCurrentPivot
          mu alpha (weights n) = 0 := by
        unfold fiveNodeContinuedFactorNormalAtCurrentPivot
          fiveNodeVirtualCubicProductDefect
        rw [hfixedn]
        simp
      rw [fiveNodeCanonicalRegularNormal_eq_momentNormal hmu
        (hweightsPos n) (by
          simpa only [threeStepWeightPolynomial_eval] using hevaln)]
      exact
        (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
          hmu alpha (hweightsPos n) hevaln).1 hcurrentZero
    have hnormalContinuous : ContinuousAt
        (fiveNodeCanonicalRegularNormal mu) w :=
      (contDiffAt_fiveNodeCanonicalRegularNormal hdet
        (by simpa only [threeStepWeightPolynomial_eval] using heval)).continuousAt
    have hnormalZero : fiveNodeCanonicalRegularNormal mu w = 0 := by
      have hlim := hnormalContinuous.tendsto.comp hweights
      have hzeroLim : Tendsto
          (fun n ↦ fiveNodeCanonicalRegularNormal mu (weights n))
          atTop (nhds 0) := by
        apply tendsto_const_nhds.congr'
        exact Filter.Eventually.of_forall fun n ↦ (hnormalApprox n).symm
      exact tendsto_nhds_unique hlim hzeroLim
    obtain ⟨ellC, rC, _hpositionC, _hlerC, havoid, hlaw⟩ :=
      fiveNodeCompletion_exists_endpointBoundaryData_of_positiveOmega
        hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
    obtain ⟨k, hk⟩ := hneutral
    have hconormal :
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            mu lam H) (w, 0))
            (fiveNodeExternalJointDirection k) ≠ 0 := by
      rcases havoid k hk with hkLeft | hkRight
      · exact ne_of_gt ((hlaw hwCluster k hk).1 hkLeft)
      · exact ne_of_lt ((hlaw hwCluster k hk).2 hkRight)
    obtain ⟨vS, vN, hvSj, hvNj, hvSNormal, hvNNormal⟩ :=
      fiveNodeCanonicalRegularNormal_exists_probabilityPair_of_externalConormal
        lam hdet (by simpa only [threeStepWeightPolynomial_eval] using heval)
          hmass hnormalZero hwj data.energy_pos.ne' hproductActual
          htransverse.1 k hconormal
    rcases hthetaEndpoint with hleftEndpoint | hrightEndpoint
    · have hmuJ : mu j = ell := hthetaJ.symm.trans hleftEndpoint
      have hQell : Q.eval ell ≠ 0 := by
        rw [← hmuJ]
        exact hQne j
      have hlocal :=
        eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_boundary_probabilityChart_left
          hmu hler hposition hwj hwpos hmass hdet
            (by rw [henergy]; exact data.energy_pos.ne')
            hdetNext henergyNext heval hnormalZero hgapCurrent
            vS vN hvSj hvNj hvSNormal hvNNormal hP hQ hPQ
            data.energy_pos hfactorPolynomial weights pivot hweights
            (by simpa only [hleftEndpoint] using hpivot)
            hweightsPos hweightsSum hweightsRecovery hmuJ hpivotIoo
            hQell hc0 hcurvature
      filter_upwards [hlocal] with u hu hall
      exact hu (hall j)
    · have hmuJ : mu j = r := hthetaJ.symm.trans hrightEndpoint
      have hQr : Q.eval r ≠ 0 := by
        rw [← hmuJ]
        exact hQne j
      have hlocal :=
        eventually_fiveNodeContinuedTransverseQ_returnIncrement_nonpos_on_boundary_probabilityChart_right
          hmu hler hposition hwj hwpos hmass hdet
            (by rw [henergy]; exact data.energy_pos.ne')
            hdetNext henergyNext heval hnormalZero hgapCurrent
            vS vN hvSj hvNj hvSNormal hvNNormal hP hQ hPQ
            data.energy_pos hfactorPolynomial weights pivot hweights
            (by simpa only [hrightEndpoint] using hpivot)
            hweightsPos hweightsSum hweightsRecovery hmuJ hpivotIoo
            hQr hc0 hcurvature
      filter_upwards [hlocal] with u hu hall
      exact hu (hall j)

/-- Collision-safe half-normal response for an arbitrary affine normal
coordinate tangent. `u` need
not vanish at either recovered root. The scalar `c` is the phase-one
recovered-quadratic shear. -/
theorem sixNode_regularAffineNormal_halfNormalReturnIncrement_eval_of_tangent
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hHpos : 0 < threeStepWeightEnergy lam w)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (hJpos : 0 < threeStepWeightEnergy lam (threeStepWeightMap lam w))
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {alpha theta : ℝ} {D5 u : Polynomial ℝ}
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C alpha) *
        (Polynomial.X - Polynomial.C theta))
    (hDfactor : sixNodeNodalPolynomial lam =
      (Polynomial.X - Polynomial.C alpha) * D5)
    (hgap : alpha ≠ theta)
    (hu : u.natDegree ≤ 1)
    (z : SixNodeProbabilityTangent)
    (hcoord : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z =
      sixNodePureNormalCoordinateDirection u)
    (hzeroTangent : ∀ i, w i = 0 → z.1 i = 0) :
    let W₀ := sixNodeAffineWeightLine w z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    let c := (sixNodeTangentOrbitQuadraticVariation lam w z.1 1).coeff 1
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval alpha =
      c * (2 * u.eval alpha / (alpha - theta) -
        u.eval theta / (alpha - theta) *
          ((sixNodeCanonicalCubic lam w).eval theta /
              (sixNodeCanonicalCubic lam w).eval alpha +
            (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval theta /
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval alpha)) := by
  dsimp only
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let Lr := Polynomial.X - Polynomial.C alpha
  let Mr := Polynomial.X - Polynomial.C theta
  let W₀ := sixNodeAffineWeightLine w z.1
  let W : ℕ → ℝ → Fin 6 → ℝ := fun n s ↦
    sixNodeCanonicalWeightOrbit lam (W₀ s) n
  let A : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeCanonicalCubic lam (W n s)
  let L : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeExplicitRecoveredQuadratic lam (W n s)
  let U : ℕ → ℝ → Polynomial ℝ := fun n s ↦
    sixNodeExplicitFactorNormal lam (W n s)
  let H : ℕ → ℝ → ℝ := fun n s ↦
    threeStepWeightEnergy lam (W n s)
  let p := sixNodeTangentOrbitCubicVariation lam w z.1 0
  let q := sixNodeTangentOrbitCubicVariation lam w z.1 1
  let k₀ := sixNodeTangentOrbitQuadraticVariation lam w z.1 0
  let k₁ := sixNodeTangentOrbitQuadraticVariation lam w z.1 1
  let k₂ := sixNodeTangentOrbitQuadraticVariation lam w z.1 2
  let c := k₁.coeff 1
  let S := p * Q + P * q
  let x₀ := sixNodeCubicHalfSecondJet (A 0)
  let x₁ := sixNodeCubicHalfSecondJet (A 1)
  let x₂ := sixNodeCubicHalfSecondJet (A 2)
  let x₃ := sixNodeCubicHalfSecondJet (A 3)
  let ell₀ := sixNodeQuadraticHalfSecondJet (L 0)
  let ell₁ := sixNodeQuadraticHalfSecondJet (L 1)
  let ell₂ := sixNodeQuadraticHalfSecondJet (L 2)
  let ell₃ := sixNodeQuadraticHalfSecondJet (L 3)
  let a₀ := sixNodeAffineHalfSecondJet (U 0)
  let a₁ := sixNodeAffineHalfSecondJet (U 1)
  let a₂ := sixNodeAffineHalfSecondJet (U 2)
  let eta₁ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 1) 0
  let eta₂ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 2) 0
  let eta₃ := (2 : ℝ)⁻¹ * iteratedDeriv 2 (H 3) 0
  have hCne : C ≠ 0 := by simpa [C] using hHpos.ne'
  have hreturn : threeStepWeightMap lam (threeStepWeightMap lam w) = w := by
    simpa [threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hbaseA₀ : A 0 0 = P := by simp [A, W, W₀, P]
  have hbaseA₁ : A 1 0 = Q := by
    simp [A, W, W₀, Q, sixNodeCanonicalWeightOrbit]
  have hbaseA₂ : A 2 0 = P := by
    simp [A, W, W₀, P, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseA₃ : A 3 0 = Q := by
    simp [A, W, W₀, Q, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseL₀ : L 0 0 = K := by simp [L, W, W₀, K]
  have hbaseL₁ : L 1 0 = K := by
    simp [L, W, W₀, K, sixNodeCanonicalWeightOrbit, hKnext]
  have hbaseL₂ : L 2 0 = K := by
    simp [L, W, W₀, K, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseH₁ : H 1 0 = C := by
    simp [H, W, W₀, C, sixNodeCanonicalWeightOrbit, hHnext]
  have hbaseH₂ : H 2 0 = C := by
    simp [H, W, W₀, C, sixNodeCanonicalWeightOrbit, hreturn]
  have hbaseH₃ : H 3 0 = C := by
    simp [H, W, W₀, C, sixNodeCanonicalWeightOrbit, hreturn, hHnext]
  have hfull : (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 =
      sixNodePureNormalCoordinateDirection u := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using hcoord
  have htuple := sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
    (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne'
  rw [htuple] at hfull
  have hkcoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z.1 = 0 := by
    have hj := congrArg (fun x : SixNodeFactorCoordinateSpace ↦ x.2.1 j) hfull
    simpa [sixNodePureNormalCoordinateDirection] using hj
  have hucoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z.1 =
        u.coeff (j : ℕ) := by
    have hj := congrArg (fun x : SixNodeFactorCoordinateSpace ↦ x.2.2 j) hfull
    simpa [sixNodePureNormalCoordinateDirection] using hj
  have hk₀ : k₀ = 0 := by
    simpa [k₀, sixNodeTangentOrbitQuadraticVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using
        sixNodeMonicQuadraticDirectionalVariation_eq_zero hkcoeff
  have hu₀ : sixNodeTangentOrbitNormalVariation lam w z.1 0 = u := by
    change sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z.1 = u
    have h₀ : (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff 0) w) z.1 =
          u.coeff 0 := by simpa using hucoeff (0 : Fin 2)
    have h₁ : (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff 1) w) z.1 =
          u.coeff 1 := by simpa using hucoeff (1 : Fin 2)
    unfold sixNodeAffinePolynomialDirectionalVariation
    rw [h₀, h₁]
    exact (Polynomial.eq_X_add_C_of_natDegree_le_one hu).symm
  have hp₂ : sixNodeTangentOrbitCubicVariation lam w z.1 2 = p := by
    simpa [p] using
      sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
        (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_regular_fixedSheet
    hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  have hp₃ : sixNodeTangentOrbitCubicVariation lam w z.1 3 = q := by
    have hodd :=
      sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
        (lam := lam) (w := threeStepWeightMap lam w)
        (z := (fderiv ℝ (threeStepWeightMap lam) w) z.1)
        hlam hdetNext hJpos.ne'
        (by simpa [hreturn] using hdet)
        (by simpa [hreturn] using hHpos.ne') hfixed₁
    simpa [q, sixNodeTangentOrbitCubicVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      hreturn] using hodd
  have hshear := sixNode_quadraticVariation_tangentPhase_relations_of_regular
    (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  change sixNodeFactorRemainder K
      (D * sixNodeTangentOrbitNormalVariation lam w z.1 0) =
        Polynomial.C C * (k₀ - k₁) ∧
      k₂ - k₁ = k₁ - k₀ at hshear
  have hk₂rel : k₂ - k₁ = k₁ - k₀ := hshear.2
  have hfirstPhase := sixNode_tangentOrbit_factorPhase_zero_identity_of_regular
    (z := z.1) hlam hdet hHpos.ne' hdetNext hJpos.ne' hfixed
  change Polynomial.C C * k₀ + K * S =
      D * sixNodeTangentOrbitNormalVariation lam w z.1 0 +
        Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z.1 1) * K +
          Polynomial.C C * k₁ at hfirstPhase
  have henergyZero : sixNodeTangentOrbitEnergyVariation lam w z.1 0 = 0 := by
    have hh := congrArg (fun x : SixNodeFactorCoordinateSpace ↦ x.1) hfull
    simpa [sixNodePureNormalCoordinateDirection,
      sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using hh
  have hEphases :=
    sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase_of_regular_nonnegativeFixedSheet
      (lam := lam) (w := w) (z := z.1)
      hlam hw hzeroTangent hsum z.2 hdet hHpos hdetNext hJpos hfixed
  have hE₁ : sixNodeTangentOrbitEnergyVariation lam w z.1 1 = 0 :=
    hEphases.1.trans henergyZero
  rw [hk₀, hu₀, hE₁] at hfirstPhase
  have hKroots' : K = Lr * Mr := by simpa [K, Lr, Mr] using hKroots
  have hDfactor' : D = Lr * D5 := by simpa [D, Lr] using hDfactor
  have hfirstPhase' : K * S = D * u + Polynomial.C C * k₁ := by
    simpa using hfirstPhase
  have hk₁eval : k₁.eval alpha = 0 := by
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval alpha) hfirstPhase'
    rw [hKroots', hDfactor'] at he
    simp [Lr] at he
    exact he.resolve_left hCne
  have hk₁ : k₁ = Polynomial.C c * Lr := by
    have hk₁deg : k₁.natDegree ≤ 1 := by
      exact sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
    rw [affinePolynomial_eq_slope_mul_X_sub_add_eval
      hk₁deg alpha]
    simp [c, Lr, hk₁eval]
  have hk₂ : k₂ = Polynomial.C (2 * c) * Lr := by
    rw [hk₀, hk₁] at hk₂rel
    calc
      k₂ = Polynomial.C c * Lr + Polynomial.C c * Lr := by
        linear_combination hk₂rel
      _ = Polynomial.C (2 * c) * Lr := by
        simp only [map_mul, map_ofNat]
        ring
  have hfirst : Mr * S = D5 * u + Polynomial.C (C * c) := by
    apply mul_left_cancel₀
      (Polynomial.isMonicOfDegree_X_sub_one alpha).monic.ne_zero
    rw [show Lr * (Mr * S) = K * S by rw [hKroots']; ring,
      hfirstPhase', hDfactor', hk₁]
    simp only [map_mul]
    ring
  obtain ⟨hraw₀, hraw₁, hraw₂⟩ :=
    sixNode_regularPureNormalAffine_three_factor_halfSecond_identities_of_tangent
      (lam := lam) (w := w)
      hlam hw hsum hdet hHpos hdetNext hJpos hfixed u z hcoord hzeroTangent
  change ell₀ * A 0 0 * A 1 0 + L 0 0 * x₀ * A 1 0 +
      L 0 0 * A 0 0 * x₁ + k₀ * p * A 1 0 +
      k₀ * A 0 0 * q + L 0 0 * p * q =
    D * (ell₀ + a₀) + Polynomial.C eta₁ * L 0 0 +
      Polynomial.C (H 1 0) * ell₁ at hraw₀
  change ell₁ * A 1 0 * A 2 0 + L 1 0 * x₁ * A 2 0 +
      L 1 0 * A 1 0 * x₂ + k₁ * q * A 2 0 +
      k₁ * A 1 0 * sixNodeTangentOrbitCubicVariation lam w z.1 2 +
      L 1 0 * q * sixNodeTangentOrbitCubicVariation lam w z.1 2 =
    D * (ell₁ + a₁) + Polynomial.C eta₂ * L 1 0 +
      Polynomial.C (H 2 0) * ell₂ at hraw₁
  change ell₂ * A 2 0 * A 3 0 + L 2 0 * x₂ * A 3 0 +
      L 2 0 * A 2 0 * x₃ + k₂ *
        sixNodeTangentOrbitCubicVariation lam w z.1 2 * A 3 0 +
      k₂ * A 2 0 * sixNodeTangentOrbitCubicVariation lam w z.1 3 +
      L 2 0 * sixNodeTangentOrbitCubicVariation lam w z.1 2 *
        sixNodeTangentOrbitCubicVariation lam w z.1 3 =
    D * (ell₂ + a₂) + Polynomial.C eta₃ * L 2 0 +
      Polynomial.C (H 3 0) * ell₃ at hraw₂
  rw [hbaseA₀, hbaseA₁, hbaseL₀, hbaseH₁, hk₀] at hraw₀
  rw [hbaseA₁, hbaseA₂, hbaseL₁, hbaseH₂, hp₂, hk₁] at hraw₁
  rw [hbaseA₂, hbaseA₃, hbaseL₂, hbaseH₃, hp₂, hp₃, hk₂] at hraw₂
  have hcross₁ : (Polynomial.C c * Lr) * q * P +
      (Polynomial.C c * Lr) * Q * p =
        Polynomial.C c * (Lr * S) := by
    dsimp only [S]
    ring
  have hcross₂ : (Polynomial.C (2 * c) * Lr) * p * Q +
      (Polynomial.C (2 * c) * Lr) * P * q =
        Polynomial.C (2 * c) * (Lr * S) := by
    dsimp only [S]
    ring
  have hphase₀ : Polynomial.C C * ell₀ + K * Q * x₀ +
      K * P * x₁ + K * p * q =
        D * a₀ + Polynomial.C eta₁ * K + Polynomial.C C * ell₁ := by
    linear_combination hraw₀ - ell₀ * hfixed
  have hphase₁ : Polynomial.C C * ell₁ + K * P * x₁ +
      K * Q * x₂ + K * p * q + Polynomial.C c * (Lr * S) =
        D * a₁ + Polynomial.C eta₂ * K + Polynomial.C C * ell₂ := by
    rw [← hcross₁]
    linear_combination hraw₁ - ell₁ * hfixed
  have hphase₂ : Polynomial.C C * ell₂ + K * Q * x₂ +
      K * P * x₃ + K * p * q + Polynomial.C (2 * c) * (Lr * S) =
        D * a₂ + Polynomial.C eta₃ * K + Polynomial.C C * ell₃ := by
    rw [← hcross₂]
    linear_combination hraw₂ - ell₂ * hfixed
  have hresponse := fiveNode_affineForcing_threePhase_response_eval
    (P := P) (Q := Q) (D5 := D5) (u := u) (S := S)
    (p := p) (q := q) (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
    (ell₀ := ell₀) (ell₁ := ell₁) (ell₂ := ell₂) (ell₃ := ell₃)
    (C := C) (c := c) (h := 0)
    (eta₁ := eta₁) (eta₂ := eta₂) (eta₃ := eta₃)
    (alpha := alpha) (theta := theta)
    (by simpa [P] using sixNodeCanonicalCubic_isMonicOfDegree lam w)
    (by simpa [Q] using
      sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam w))
    hCne hgap hu
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 0))
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 1))
    (sixNodeAffineHalfSecondJet_natDegree_le_one (U 2))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 0))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 1))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 2))
    (sixNodeQuadraticHalfSecondJet_natDegree_le_one (L 3))
    (by
      calc
        P * Q = D + Polynomial.C C := by
          simpa [P, Q, D, C] using hfixed
        _ = Lr * D5 + Polynomial.C C := by rw [hDfactor'])
    (by simpa [Mr] using hfirst)
    (by simpa [K, D, Lr, Mr, hKroots', hDfactor'] using hphase₀)
    (by simpa [K, D, Lr, Mr, hKroots', hDfactor'] using hphase₁)
    (by simpa [K, D, Lr, Mr, hKroots', hDfactor'] using hphase₂)
  simpa [a₂, a₀, U, W, W₀, P, Q, c, k₁,
    sixNodeCanonicalWeightOrbit, threeStepWeightReturn] using hresponse

/-! ## The concrete virtual-face curvature coefficient -/

/-- Evaluation commutes with the difference of the two affine half-second
normal jets along an ambient weight line and its two-step return.
This is the regularity bridge from the polynomial jet used in the factor
calculation to the scalar normal value used by the transverse quotient. -/
theorem
    sixNodeAffineHalfSecondJet_returnIncrement_eval_eq_half_iteratedDeriv
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (t : ℝ) :
    let W₀ := sixNodeAffineWeightLine w z
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam (W₀ s))
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval t =
      (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun s ↦ (U₂ s).eval t - (U₀ s).eval t) 0 := by
  dsimp only
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let R : (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
    threeStepWeightReturn lam
  let W₀ := sixNodeAffineWeightLine w z
  let U₀ : ℝ → Polynomial ℝ := fun s ↦
    sixNodeExplicitFactorNormal lam (W₀ s)
  let U₂ : ℝ → Polynomial ℝ := fun s ↦
    sixNodeExplicitFactorNormal lam (R (W₀ s))
  have hreturn : R w = w := by
    simpa [R, threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hW₀zero : W₀ 0 = w := by simp [W₀]
  have hW₀smooth : ContDiffAt ℝ ⊤ W₀ 0 := by
    rw [contDiffAt_pi]
    intro i
    dsimp [W₀, sixNodeAffineWeightLine]
    fun_prop
  have hRsmooth : ContDiffAt ℝ ⊤ R w := by
    simpa [R, T] using
      contDiffAt_threeStepWeightReturn lam
        hdet henergy hdetNext henergyNext
  have hRWsmooth : ContDiffAt ℝ ⊤ (R ∘ W₀) 0 := by
    have hout : ContDiffAt ℝ ⊤ R (W₀ 0) := by
      rw [hW₀zero]
      exact hRsmooth
    exact hout.comp 0 hW₀smooth
  have hW₀tendsto : Tendsto W₀ (nhds 0) (nhds w) := by
    simpa [hW₀zero] using hW₀smooth.continuousAt.tendsto
  have hRWtendsto : Tendsto (R ∘ W₀) (nhds 0) (nhds w) := by
    convert hRWsmooth.continuousAt.tendsto using 1
    simp [Function.comp_apply, hW₀zero, hreturn]
  have hT : ContDiffAt ℝ ⊤ T w := by
    simpa [T] using contDiffAt_threeStepWeightMap lam hdet henergy
  have hdetEventually : ∀ᶠ x in nhds w,
      (finiteMomentGram 3 lam x).det ≠ 0 :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt
      |>.eventually_ne hdet
  have henergyEventually : ∀ᶠ x in nhds w,
      threeStepWeightEnergy lam x ≠ 0 :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt
      |>.eventually_ne henergy
  have hdetNextEventually : ∀ᶠ x in nhds w,
      (finiteMomentGram 3 lam (T x)).det ≠ 0 := by
    have hc : ContinuousAt
        (fun x ↦ (finiteMomentGram 3 lam (T x)).det) w :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
        hT.continuousAt
    exact hc.eventually_ne hdetNext
  have henergyNextEventually : ∀ᶠ x in nhds w,
      threeStepWeightEnergy lam (T x) ≠ 0 := by
    have houter : ContDiffAt ℝ ⊤
        (threeStepWeightEnergy lam) (T w) := by
      exact contDiffAt_threeStepWeightEnergy lam hdetNext
    have hc : ContinuousAt
        (fun x ↦ threeStepWeightEnergy lam (T x)) w :=
      houter.comp w hT |>.continuousAt
    exact hc.eventually_ne henergyNext
  have hregular : ∀ᶠ x in nhds w,
      (finiteMomentGram 3 lam x).det ≠ 0 ∧
      threeStepWeightEnergy lam x ≠ 0 ∧
      (finiteMomentGram 3 lam (T x)).det ≠ 0 ∧
      threeStepWeightEnergy lam (T x) ≠ 0 := by
    filter_upwards [hdetEventually, henergyEventually,
      hdetNextEventually, henergyNextEventually] with x hx hH hxT hHT
    exact ⟨hx, hH, hxT, hHT⟩
  have hregular₀ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (W₀ s)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W₀ s) ≠ 0 ∧
      (finiteMomentGram 3 lam (T (W₀ s))).det ≠ 0 ∧
      threeStepWeightEnergy lam (T (W₀ s)) ≠ 0 :=
    hW₀tendsto hregular
  have hregular₂ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (R (W₀ s))).det ≠ 0 ∧
      threeStepWeightEnergy lam (R (W₀ s)) ≠ 0 ∧
      (finiteMomentGram 3 lam (T (R (W₀ s)))).det ≠ 0 ∧
      threeStepWeightEnergy lam (T (R (W₀ s))) ≠ 0 := by
    filter_upwards [hRWtendsto hregular] with s hs
    exact hs
  have hU₀affine : ∀ᶠ s in nhds (0 : ℝ),
      (U₀ s).natDegree ≤ 1 := by
    filter_upwards [hregular₀] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hU₂affine : ∀ᶠ s in nhds (0 : ℝ),
      (U₂ s).natDegree ≤ 1 := by
    filter_upwards [hregular₂] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hU₀coeff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U₀ s).coeff (j : ℕ)) 0 := by
    have houter : ContDiffAt ℝ 2
        (fun x : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam x).coeff (j : ℕ)) w :=
      (contDiffAt_sixNodeExplicitFactorNormal_coeff
        hlam hdet henergy hdetNext j).of_le (by norm_num)
    have houter' : ContDiffAt ℝ 2
        (fun x : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam x).coeff (j : ℕ)) (W₀ 0) := by
      rw [hW₀zero]
      exact houter
    have hcomp := houter'.comp (0 : ℝ) (hW₀smooth.of_le (by norm_num))
    simpa [U₀, hW₀zero, Function.comp_def] using hcomp
  have hU₂coeff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U₂ s).coeff (j : ℕ)) 0 := by
    have houter : ContDiffAt ℝ 2
        (fun x : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam x).coeff (j : ℕ)) w :=
      (contDiffAt_sixNodeExplicitFactorNormal_coeff
        hlam hdet henergy hdetNext j).of_le (by norm_num)
    have houter' : ContDiffAt ℝ 2
        (fun x : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam x).coeff (j : ℕ))
          ((R ∘ W₀) 0) := by
      rw [Function.comp_apply, hW₀zero, hreturn]
      exact houter
    have hcomp := houter'.comp (0 : ℝ) (hRWsmooth.of_le (by norm_num))
    simpa [U₂, Function.comp_def, hW₀zero, hreturn] using hcomp
  have hU₀eval : ContDiffAt ℝ 2 (fun s ↦ (U₀ s).eval t) 0 :=
    contDiffAt_affinePolynomialCurve_eval hU₀affine hU₀coeff t
  have hU₂eval : ContDiffAt ℝ 2 (fun s ↦ (U₂ s).eval t) 0 :=
    contDiffAt_affinePolynomialCurve_eval hU₂affine hU₂coeff t
  have hjet₀ := sixNodeAffineHalfSecondJet_eval
    hU₀affine hU₀coeff t
  have hjet₂ := sixNodeAffineHalfSecondJet_eval
    hU₂affine hU₂coeff t
  rw [Polynomial.eval_sub, hjet₂, hjet₀]
  rw [show (fun s ↦ (U₂ s).eval t - (U₀ s).eval t) =
      (fun s ↦ (U₂ s).eval t) - (fun s ↦ (U₀ s).eval t) by rfl,
    iteratedDeriv_sub hU₂eval hU₀eval]
  ring

/-- A pure affine-normal coordinate tangent `X - rho` has zero first
variation when the normal is evaluated at `rho`. -/
theorem sixNodePureNormalAffine_eval_root_hasDerivAt_zero_of_tangent
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (rho : ℝ) (z : SixNodeProbabilityTangent)
    (hcoord : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z =
      sixNodePureNormalCoordinateDirection
        (Polynomial.X - Polynomial.C rho)) :
    HasDerivAt
      (fun s ↦
        (sixNodeExplicitFactorNormal lam
          (sixNodeAffineWeightLine w z.1 s)).eval rho) 0 0 := by
  let u : Polynomial ℝ := Polynomial.X - Polynomial.C rho
  have hfull :
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 =
        sixNodePureNormalCoordinateDirection u := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv, u] using hcoord
  have htuple :=
    sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
      (z := z.1) hlam hdet henergy hdetNext henergyNext
  rw [htuple] at hfull
  have hucoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z.1 =
          u.coeff (j : ℕ) := by
    have hj := congrArg (fun c : SixNodeFactorCoordinateSpace ↦ c.2.2 j) hfull
    simpa [sixNodePureNormalCoordinateDirection] using hj
  have huvariation :
      sixNodeAffinePolynomialDirectionalVariation
          (sixNodeExplicitFactorNormal lam) w z.1 = u := by
    have h₀ := hucoeff (0 : Fin 2)
    have h₁ := hucoeff (1 : Fin 2)
    simp [sixNodeAffinePolynomialDirectionalVariation, u] at h₀ h₁ ⊢
    rw [h₀, h₁]
    simp [sub_eq_add_neg]
  have hevalFderiv :=
    fderiv_sixNodeExplicitFactorNormal_eval_apply_eq_variation
      (lam := lam) (w := w) (z := z.1) (t := rho)
      hlam hdet henergy hdetNext henergyNext
  have hevalZero :
      (fderiv ℝ (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).eval rho) w) z.1 = 0 := by
    rw [hevalFderiv, huvariation]
    simp [u]
  have hevalDiff : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).eval rho) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_eval
      rho hlam hdet henergy hdetNext).differentiableAt (by simp)
  have hline := hasDerivAt_sixNodeAffineWeightLine w z.1
  have hchain := hevalDiff.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (sixNodeAffineWeightLine_zero w z.1).symm
  rw [hevalZero] at hchain
  exact hchain

/-- The six-node pure-normal curvature identity, specialized to the
virtual five-node face.  The tangent is kept as an explicit hypothesis:
this is exactly the assumption-faithful interface at common cubic roots,
where surjectivity onto the pure missing-root normal can fail.

There is no coprimality hypothesis.  Whenever the displayed tangent exists,
the half-second returned-normal increment at the missing root is the
intrinsic five-node curvature coefficient. -/
theorem
    fiveNodeVirtual_pureMissingRoot_halfNormalReturnIncrement_eq_curvature_of_tangent
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (z : SixNodeProbabilityTangent)
    (hzlast : z.1 (Fin.last 5) = 0)
    (hcoord :
      sixNodeExplicitFactorCoordinateTangentFDeriv
          (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w) z =
        sixNodePureNormalCoordinateDirection
          (Polynomial.X - Polynomial.C alpha)) :
    let lam6 := fiveNodeVirtualSpectrum mu alpha
    let w6 := fiveNodeVirtualWeight w
    let W₀ := sixNodeAffineWeightLine w6 z.1
    let U₀ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam6 (W₀ s)
    let U₂ : ℝ → Polynomial ℝ := fun s ↦
      sixNodeExplicitFactorNormal lam6
        (threeStepWeightReturn lam6 (W₀ s))
    (sixNodeAffineHalfSecondJet U₂ -
        sixNodeAffineHalfSecondJet U₀).eval alpha =
      fiveNodeMissingRootCurvature
        (threeStepWeightPolynomial mu w)
        (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
        (fiveNodeCompletedNodalPolynomial mu alpha)
        (threeStepWeightEnergy mu w)
        (fiveNodeCurrentRecoveryPivot mu w) alpha := by
  dsimp only
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let v := threeStepWeightMap mu w
  have hlam6 : Function.Injective lam6 :=
    fiveNodeVirtualSpectrum_injective hmu halpha
  have hw6 : ∀ i, 0 ≤ w6 i := by
    intro i
    cases i using Fin.lastCases with
    | last =>
        change 0 ≤ fiveNodeVirtualWeight w (Fin.last 5)
        rw [fiveNodeVirtualWeight_last]
    | cast i => simpa [w6] using (hw i).le
  have hzeroTangent : ∀ i, w6 i = 0 → z.1 i = 0 := by
    intro i hi
    cases i using Fin.lastCases with
    | last => exact hzlast
    | cast i =>
        exfalso
        exact (hw i).ne' (by simpa [w6] using hi)
  have hsum6 : ∑ i : Fin 6, w6 i = 1 := by
    rw [Fin.sum_univ_castSucc]
    rw [show w6 (Fin.last 5) = 0 by
      exact fiveNodeVirtualWeight_last w, add_zero]
    simpa [w6] using hsum
  have hHpos : 0 < threeStepWeightEnergy lam6 w6 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hdet : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun P : ℝ[X] ↦ P.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i), hi, zero_mul] at hnode
    exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw).ne'
      hnode.symm
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i)
      (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw)
  have hJpos : 0 < threeStepWeightEnergy lam6
      (threeStepWeightMap lam6 w6) := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdetNext : (finiteMomentGram 3 lam6
      (threeStepWeightMap lam6 w6)).det ≠ 0 := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hfixed6 : sixNodeCanonicalCubic lam6 w6 *
        sixNodeCanonicalCubic lam6 (threeStepWeightMap lam6 w6) =
      sixNodeNodalPolynomial lam6 +
        Polynomial.C (threeStepWeightEnergy lam6 w6) := by
    rw [sixNodeCanonicalCubic_fiveNodeVirtualWeight,
      sixNodeCanonicalCubic_map_fiveNodeVirtualWeight,
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    simpa [fiveNodeCompletedNodalPolynomial_eq_lagrange] using hfixed
  have hKroots : sixNodeExplicitRecoveredQuadratic lam6 w6 =
      (Polynomial.X - Polynomial.C alpha) *
        (Polynomial.X - Polynomial.C theta) := by
    rw [show sixNodeExplicitRecoveredQuadratic lam6 w6 =
        (Polynomial.X - Polynomial.C theta) *
          (Polynomial.X - Polynomial.C alpha) by
      simpa [lam6, w6, theta] using
        sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
          hmu halpha hw]
    ring
  have hDalpha : (sixNodeNodalPolynomial lam6).eval alpha = 0 := by
    rw [show sixNodeNodalPolynomial lam6 =
        fiveNodeCompletedNodalPolynomial mu alpha by
      simpa [lam6, fiveNodeCompletedNodalPolynomial_eq_lagrange] using
        sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
      Polynomial.eval_mul]
    simp
  have hprodAlpha :
      (sixNodeCanonicalCubic lam6 w6).eval alpha *
          (sixNodeCanonicalCubic lam6
            (threeStepWeightMap lam6 w6)).eval alpha =
        threeStepWeightEnergy lam6 w6 := by
    have h := congrArg (fun P : ℝ[X] ↦ P.eval alpha) hfixed6
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at h
    rw [hDalpha, zero_add] at h
    exact h
  have hPrho : (sixNodeCanonicalCubic lam6 w6).eval alpha ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hprodAlpha
    exact hHpos.ne' hprodAlpha.symm
  have hQrho : (sixNodeCanonicalCubic lam6
      (threeStepWeightMap lam6 w6)).eval alpha ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hprodAlpha
    exact hHpos.ne' hprodAlpha.symm
  have hP6 : sixNodeCanonicalCubic lam6 w6 =
      threeStepWeightPolynomial mu w := by
    simpa [lam6, w6] using
      sixNodeCanonicalCubic_fiveNodeVirtualWeight mu w alpha
  have hQ6 : sixNodeCanonicalCubic lam6
      (threeStepWeightMap lam6 w6) =
        threeStepWeightPolynomial mu (threeStepWeightMap mu w) := by
    simpa [lam6, w6] using
      sixNodeCanonicalCubic_map_fiveNodeVirtualWeight mu w alpha
  have hD6 : sixNodeNodalPolynomial lam6 =
      fiveNodeCompletedNodalPolynomial mu alpha := by
    simpa [lam6, fiveNodeCompletedNodalPolynomial_eq_lagrange] using
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha
  have hH6 : threeStepWeightEnergy lam6 w6 =
      threeStepWeightEnergy mu w := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
  have hcurvature :=
    sixNode_regularPureNormalAffine_halfNormalReturnIncrement_eval_first_of_tangent
      hlam6 hw6 hsum6 hdet hHpos hdetNext hJpos hfixed6
      hKroots hPrho hQrho z hcoord hzeroTangent
  simpa only [hP6, hQ6, hD6, hH6,
    fiveNodeMissingRootCurvature_eq_firstRootCurvature_swapped] using
      hcurvature

/-- Scalar form of the preceding virtual-face curvature identity.  The
half-second increment of the collision-safe continued missing-root normal
is exactly the intrinsic curvature.  This is the coefficient immediately
before division by the moving root gap. -/
theorem
    fiveNodeContinuedFactorNormalAtMissingRoot_pureMissingRoot_halfSecond_eq_curvature_of_tangent
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (z : SixNodeProbabilityTangent)
    (hzlast : z.1 (Fin.last 5) = 0)
    (hcoord :
      sixNodeExplicitFactorCoordinateTangentFDeriv
          (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w) z =
        sixNodePureNormalCoordinateDirection
          (Polynomial.X - Polynomial.C alpha)) :
    let z5 : Fin 5 → ℝ := fun i ↦ z.1 i.castSucc
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z5 i
    (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun s ↦
          fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
              (threeStepWeightReturn mu (line s)) -
            fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (line s)) 0 =
      fiveNodeMissingRootCurvature
        (threeStepWeightPolynomial mu w)
        (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
        (fiveNodeCompletedNodalPolynomial mu alpha)
        (threeStepWeightEnergy mu w)
        (fiveNodeCurrentRecoveryPivot mu w) alpha := by
  dsimp only
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  let z5 : Fin 5 → ℝ := fun i ↦ z.1 i.castSucc
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z5 i
  let W₀ := sixNodeAffineWeightLine w6 z.1
  let U₀ : ℝ → Polynomial ℝ := fun s ↦
    sixNodeExplicitFactorNormal lam6 (W₀ s)
  let U₂ : ℝ → Polynomial ℝ := fun s ↦
    sixNodeExplicitFactorNormal lam6
      (threeStepWeightReturn lam6 (W₀ s))
  let R5 : (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
    threeStepWeightReturn mu
  have hlam6 : Function.Injective lam6 :=
    fiveNodeVirtualSpectrum_injective hmu halpha
  have hzembed : fiveNodeVirtualWeight z5 = z.1 := by
    funext i
    cases i using Fin.lastCases with
    | last =>
        rw [fiveNodeVirtualWeight_last]
        exact hzlast.symm
    | cast i => simp [z5, fiveNodeVirtualWeight_castSucc]
  have hlineVirtual (s : ℝ) :
      fiveNodeVirtualWeight (line s) = W₀ s := by
    funext i
    cases i using Fin.lastCases with
    | last =>
        rw [fiveNodeVirtualWeight_last]
        change 0 = w6 (Fin.last 5) + s * z.1 (Fin.last 5)
        rw [show w6 (Fin.last 5) = 0 by
          exact fiveNodeVirtualWeight_last w, hzlast]
        ring
    | cast i =>
        simp [line, z5, W₀, w6, sixNodeAffineWeightLine,
          fiveNodeVirtualWeight_castSucc]
  have hreturnVirtual (x : Fin 5 → ℝ) :
      threeStepWeightReturn lam6 (fiveNodeVirtualWeight x) =
        fiveNodeVirtualWeight (threeStepWeightReturn mu x) := by
    simp only [threeStepWeightReturn]
    rw [threeStepWeightMap_fiveNodeVirtualWeight,
      threeStepWeightMap_fiveNodeVirtualWeight]
  have hreturnLineVirtual (s : ℝ) :
      fiveNodeVirtualWeight (R5 (line s)) =
        threeStepWeightReturn lam6 (W₀ s) := by
    calc
      fiveNodeVirtualWeight (R5 (line s)) =
          threeStepWeightReturn lam6
            (fiveNodeVirtualWeight (line s)) := by
        simpa [R5] using (hreturnVirtual (line s)).symm
      _ = threeStepWeightReturn lam6 (W₀ s) := by
        rw [hlineVirtual]
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun P : ℝ[X] ↦ P.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i), hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  let v := threeStepWeightMap mu w
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hdet6 : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hdet
  have hH6 : threeStepWeightEnergy lam6 w6 ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hH.ne'
  have hdetNext6 : (finiteMomentGram 3 lam6
      (threeStepWeightMap lam6 w6)).det ≠ 0 := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hdetv
  have hJ6 : threeStepWeightEnergy lam6
      (threeStepWeightMap lam6 w6) ≠ 0 := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hJ.ne'
  have hfixed6 : sixNodeCanonicalCubic lam6 w6 *
        sixNodeCanonicalCubic lam6 (threeStepWeightMap lam6 w6) =
      sixNodeNodalPolynomial lam6 +
        Polynomial.C (threeStepWeightEnergy lam6 w6) := by
    rw [sixNodeCanonicalCubic_fiveNodeVirtualWeight,
      sixNodeCanonicalCubic_map_fiveNodeVirtualWeight,
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    simpa [fiveNodeCompletedNodalPolynomial_eq_lagrange] using hfixed
  have hcurvature :=
    fiveNodeVirtual_pureMissingRoot_halfNormalReturnIncrement_eq_curvature_of_tangent
      hmu halpha hw hsum hfixed z hzlast hcoord
  dsimp only at hcurvature
  have hjetScalar :=
    sixNodeAffineHalfSecondJet_returnIncrement_eval_eq_half_iteratedDeriv
      (lam := lam6) (w := w6) (z := z.1)
      hlam6 hdet6 hH6 hdetNext6 hJ6 hfixed6 alpha
  dsimp only at hjetScalar
  have hGammaSix : (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun s ↦ (U₂ s).eval alpha - (U₀ s).eval alpha) 0 =
        fiveNodeMissingRootCurvature
          (threeStepWeightPolynomial mu w)
          (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
          (fiveNodeCompletedNodalPolynomial mu alpha)
          (threeStepWeightEnergy mu w)
          (fiveNodeCurrentRecoveryPivot mu w) alpha := by
    calc
      (2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun s ↦ (U₂ s).eval alpha - (U₀ s).eval alpha) 0 =
          (sixNodeAffineHalfSecondJet U₂ -
            sixNodeAffineHalfSecondJet U₀).eval alpha :=
        hjetScalar.symm
      _ = _ := hcurvature
  have hreturn5 : R5 w = w := by
    simpa [R5, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hlineDeriv : HasDerivAt line z5 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z5 i)) using 1
    simp
  have hlineZero : line 0 = w := by
    funext i
    simp [line]
  have hlineTendsto : Tendsto line (nhds 0) (nhds w) := by
    simpa [hlineZero] using hlineDeriv.continuousAt.tendsto
  have hRsmooth : ContDiffAt ℝ ⊤ R5 w := by
    simpa [R5, v] using
      contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne'
  have hreturnLineTendsto : Tendsto (R5 ∘ line) (nhds 0) (nhds w) := by
    have houter : ContinuousAt R5 (line 0) := by
      rw [hlineZero]
      exact hRsmooth.continuousAt
    have hc : ContinuousAt (R5 ∘ line) 0 :=
      houter.comp hlineDeriv.continuousAt
    convert hc.tendsto using 1
    simp [Function.comp_apply, hlineZero, hreturn5]
  have hpos₀ : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < line s i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ line s i) (nhds 0) (nhds (w i)) := by
      simpa only [Function.comp_def] using
        (continuousAt_apply i w).tendsto.comp hlineTendsto
    exact hi.eventually (eventually_gt_nhds (hw i))
  have hpos₂ : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < R5 (line s) i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ R5 (line s) i)
        (nhds 0) (nhds (w i)) := by
      simpa only [Function.comp_def] using
        (continuousAt_apply i w).tendsto.comp hreturnLineTendsto
    exact hi.eventually (eventually_gt_nhds (hw i))
  have heq₀ : (fun s ↦ (U₀ s).eval alpha) =ᶠ[nhds 0]
      (fun s ↦ fiveNodeContinuedFactorNormalAtMissingRoot
        mu alpha (line s)) := by
    filter_upwards [hpos₀] with s hs
    rw [fiveNodeContinuedFactorNormalAtMissingRoot_eq_virtual
      hmu halpha hs]
    dsimp only [U₀, fiveNodeVirtualFactorNormal]
    rw [hlineVirtual]
  have heq₂ : (fun s ↦ (U₂ s).eval alpha) =ᶠ[nhds 0]
      (fun s ↦ fiveNodeContinuedFactorNormalAtMissingRoot
        mu alpha (R5 (line s))) := by
    filter_upwards [hpos₂] with s hs
    rw [fiveNodeContinuedFactorNormalAtMissingRoot_eq_virtual
      hmu halpha hs]
    dsimp only [U₂, fiveNodeVirtualFactorNormal]
    rw [hreturnLineVirtual]
  have heqdiff :
      (fun s ↦ (U₂ s).eval alpha - (U₀ s).eval alpha) =ᶠ[nhds 0]
        (fun s ↦
          fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
              (R5 (line s)) -
            fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (line s)) :=
    heq₂.sub heq₀
  rw [← heqdiff.iteratedDeriv_eq 2]
  simpa only [R5] using hGammaSix

/-- Exact coefficient on every accessible pure missing-root normal
line. After the moving-gap quotient and canonical orientation, the
half-second transverse increment is the negative intrinsic curvature
divided by the absolute recovered-root gap. -/
theorem
    fiveNodeContinuedTransverseQ_pureMissingRoot_halfSecond_eq_neg_curvature_div_abs_gap_of_tangent
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (z : SixNodeProbabilityTangent)
    (hzlast : z.1 (Fin.last 5) = 0)
    (hcoord :
      sixNodeExplicitFactorCoordinateTangentFDeriv
          (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w) z =
        sixNodePureNormalCoordinateDirection
          (Polynomial.X - Polynomial.C alpha)) :
    let z5 : Fin 5 → ℝ := fun i ↦ z.1 i.castSucc
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z5 i
    let f : ℝ → ℝ := fun s ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (line s)) -
        fiveNodeContinuedTransverseQ mu alpha (line s)
    (2 : ℝ)⁻¹ * iteratedDeriv 2 f 0 =
      -(fiveNodeMissingRootCurvature
          (threeStepWeightPolynomial mu w)
          (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
          (fiveNodeCompletedNodalPolynomial mu alpha)
          (threeStepWeightEnergy mu w)
          (fiveNodeCurrentRecoveryPivot mu w) alpha /
        |alpha - fiveNodeCurrentRecoveryPivot mu w|) := by
  dsimp only
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  let z5 : Fin 5 → ℝ := fun i ↦ z.1 i.castSucc
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z5 i
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
    threeStepWeightReturn mu
  let U : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
  let u₀ : ℝ → ℝ := fun s ↦ U (line s)
  let u₂ : ℝ → ℝ := fun s ↦ U (R (line s))
  let g₀ : ℝ → ℝ := fun s ↦
    alpha - fiveNodeCurrentRecoveryPivot mu (line s)
  let g₂ : ℝ → ℝ := fun s ↦
    alpha - fiveNodeCurrentRecoveryPivot mu (R (line s))
  let g := alpha - fiveNodeCurrentRecoveryPivot mu w
  let Gamma := fiveNodeMissingRootCurvature
    (threeStepWeightPolynomial mu w)
    (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
    (fiveNodeCompletedNodalPolynomial mu alpha)
    (threeStepWeightEnergy mu w)
    (fiveNodeCurrentRecoveryPivot mu w) alpha
  let f : ℝ → ℝ := fun s ↦
    fiveNodeContinuedTransverseQ mu alpha (R (line s)) -
      fiveNodeContinuedTransverseQ mu alpha (line s)
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun P : ℝ[X] ↦ P.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i), hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  let v := threeStepWeightMap mu w
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hlineDeriv : HasDerivAt line z5 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z5 i)) using 1
    simp
  have hlineZero : line 0 = w := by
    funext i
    simp [line]
  have hlineSmooth : ContDiffAt ℝ ⊤ line 0 := by
    rw [contDiffAt_pi]
    intro i
    dsimp [line]
    fun_prop
  have hRsmooth : ContDiffAt ℝ ⊤ R w := by
    simpa [R, v] using
      contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne'
  have hRlineSmooth : ContDiffAt ℝ ⊤ (R ∘ line) 0 := by
    have hout : ContDiffAt ℝ ⊤ R (line 0) := by
      rw [hlineZero]
      exact hRsmooth
    exact hout.comp 0 hlineSmooth
  have hlineTendsto : Tendsto line (nhds 0) (nhds w) := by
    simpa [hlineZero] using hlineDeriv.continuousAt.tendsto
  have hpos₀ : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < line s i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ line s i) (nhds 0) (nhds (w i)) := by
      simpa only [Function.comp_def] using
        (continuousAt_apply i w).tendsto.comp hlineTendsto
    exact hi.eventually (eventually_gt_nhds (hw i))
  have hlam6 : Function.Injective lam6 :=
    fiveNodeVirtualSpectrum_injective hmu halpha
  have hdet6 : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hdet
  have hH6 : threeStepWeightEnergy lam6 w6 ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hH.ne'
  have hdetNext6 : (finiteMomentGram 3 lam6
      (threeStepWeightMap lam6 w6)).det ≠ 0 := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hdetv
  have hJ6 : threeStepWeightEnergy lam6
      (threeStepWeightMap lam6 w6) ≠ 0 := by
    rw [threeStepWeightMap_fiveNodeVirtualWeight]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hJ.ne'
  have hsixFirst :=
    sixNodePureNormalAffine_eval_root_hasDerivAt_zero_of_tangent
      hlam6 hdet6 hH6 hdetNext6 hJ6 alpha z hcoord
  have hlineVirtual (s : ℝ) :
      fiveNodeVirtualWeight (line s) =
        sixNodeAffineWeightLine w6 z.1 s := by
    funext i
    cases i using Fin.lastCases with
    | last =>
        rw [fiveNodeVirtualWeight_last]
        change 0 = w6 (Fin.last 5) + s * z.1 (Fin.last 5)
        rw [show w6 (Fin.last 5) = 0 by
          exact fiveNodeVirtualWeight_last w, hzlast]
        ring
    | cast i =>
        simp [line, z5, w6, sixNodeAffineWeightLine,
          fiveNodeVirtualWeight_castSucc]
  have heqCurrent :
      (fun s ↦
        (sixNodeExplicitFactorNormal lam6
          (sixNodeAffineWeightLine w6 z.1 s)).eval alpha) =ᶠ[nhds 0] u₀ := by
    filter_upwards [hpos₀] with s hs
    rw [show u₀ s =
        fiveNodeContinuedFactorNormalAtMissingRoot mu alpha (line s) by rfl,
      fiveNodeContinuedFactorNormalAtMissingRoot_eq_virtual hmu halpha hs]
    dsimp only [fiveNodeVirtualFactorNormal]
    rw [hlineVirtual]
  have hu₀firstHas : HasDerivAt u₀ 0 0 :=
    hsixFirst.congr_of_eventuallyEq heqCurrent.symm
  have hu₀first : deriv u₀ 0 = 0 := hu₀firstHas.deriv
  have hUsmooth : ContDiffAt ℝ ⊤ U w := by
    simpa [U] using
      contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
        hmu alpha hdet hH.ne' hdetv
  have hu₀smooth : ContDiffAt ℝ 2 u₀ 0 := by
    have hout : ContDiffAt ℝ 2 U (line 0) := by
      rw [hlineZero]
      exact hUsmooth.of_le (by norm_num)
    simpa [u₀, Function.comp_def] using
      hout.comp 0 (hlineSmooth.of_le (by norm_num))
  have hu₂smooth : ContDiffAt ℝ 2 u₂ 0 := by
    have hout : ContDiffAt ℝ 2 U ((R ∘ line) 0) := by
      rw [Function.comp_apply, hlineZero, hreturn]
      exact hUsmooth.of_le (by norm_num)
    simpa [u₂, Function.comp_def] using
      hout.comp 0 (hRlineSmooth.of_le (by norm_num))
  have hFnormalSmooth : DifferentiableAt ℝ
      (fun x ↦ U (R x) - U x) w := by
    have hUR : ContDiffAt ℝ ⊤ (U ∘ R) w := by
      have hout : ContDiffAt ℝ ⊤ U (R w) := by
        rw [hreturn]
        exact hUsmooth
      exact hout.comp w hRsmooth
    exact (hUR.sub hUsmooth).differentiableAt (by simp)
  have hambientNormal :
      (fderiv ℝ (fun x ↦ U (R x) - U x) w) z5 = 0 := by
    simpa only [U, R] using
      fiveNodeContinuedFactorNormalAtMissingRoot_returnIncrement_fderiv_apply_eq_zero
        hmu alpha hw hsum heval hfixed (z := z5)
  have hnormalDiffFirst : HasDerivAt (fun s ↦ u₂ s - u₀ s) 0 0 := by
    have hchain := hFnormalSmooth.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hlineDeriv hlineZero.symm
    rw [hambientNormal] at hchain
    have heq : (fun s ↦ u₂ s - u₀ s) =ᶠ[nhds 0]
        (fun x ↦ U (R x) - U x) ∘ line :=
      Filter.Eventually.of_forall fun s ↦ rfl
    exact hchain.congr_of_eventuallyEq heq
  have hu₂firstHas : HasDerivAt u₂ 0 0 := by
    have hadd := hnormalDiffFirst.add hu₀firstHas
    have heq : u₂ =ᶠ[nhds 0] (fun s ↦ u₂ s - u₀ s) + u₀ :=
      Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply]
      ring
    simpa only [zero_add] using hadd.congr_of_eventuallyEq heq
  have hu₂first : deriv u₂ 0 = 0 := hu₂firstHas.deriv
  have hfixed6 : sixNodeCanonicalCubic lam6 w6 *
        sixNodeCanonicalCubic lam6 (threeStepWeightMap lam6 w6) =
      sixNodeNodalPolynomial lam6 +
        Polynomial.C (threeStepWeightEnergy lam6 w6) := by
    rw [sixNodeCanonicalCubic_fiveNodeVirtualWeight,
      sixNodeCanonicalCubic_map_fiveNodeVirtualWeight,
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum]
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    simpa [fiveNodeCompletedNodalPolynomial_eq_lagrange] using hfixed
  obtain ⟨_henergyNext, _hKnext, hUzero⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam6 hdet6 hH6 hdetNext6 hJ6 hfixed6
  have hu₀zero : u₀ 0 = 0 := by
    change fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
      (line 0) = 0
    rw [hlineZero]
    rw [fiveNodeContinuedFactorNormalAtMissingRoot_eq_virtual
      hmu halpha hw]
    dsimp only [fiveNodeVirtualFactorNormal]
    rw [hUzero]
    simp
  have hu₂zero : u₂ 0 = 0 := by
    simpa [u₂, u₀, line, R, hreturn] using hu₀zero
  have hpivotSmooth : ContDiffAt ℝ ⊤
      (fiveNodeCurrentRecoveryPivot mu) w :=
    contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne'
  have hg₀smooth : ContDiffAt ℝ 2 g₀ 0 := by
    have houter : ContDiffAt ℝ 2
        (fun x ↦ alpha - fiveNodeCurrentRecoveryPivot mu x) (line 0) := by
      rw [hlineZero]
      exact (contDiffAt_const.sub hpivotSmooth).of_le (by norm_num)
    simpa [g₀, Function.comp_def] using
      houter.comp 0 (hlineSmooth.of_le (by norm_num))
  have hg₂smooth : ContDiffAt ℝ 2 g₂ 0 := by
    have houter : ContDiffAt ℝ 2
        (fun x ↦ alpha - fiveNodeCurrentRecoveryPivot mu x)
          ((R ∘ line) 0) := by
      rw [Function.comp_apply, hlineZero, hreturn]
      exact (contDiffAt_const.sub hpivotSmooth).of_le (by norm_num)
    simpa [g₂, Function.comp_def] using
      houter.comp 0 (hRlineSmooth.of_le (by norm_num))
  have hg₀base : g₀ 0 = g := by simp [g₀, g, line]
  have hg₂base : g₂ 0 = g := by simp [g₂, g, line, R, hreturn]
  have hgne : g ≠ 0 := by
    exact sub_ne_zero.mpr hgap
  have hGamma : (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun s ↦ u₂ s - u₀ s) 0 = Gamma := by
    simpa only [u₂, u₀, U, R, line, z5, Gamma] using
      fiveNodeContinuedFactorNormalAtMissingRoot_pureMissingRoot_halfSecond_eq_curvature_of_tangent
        hmu halpha hw hsum hfixed z hzlast hcoord
  have horiented := half_iteratedDeriv_two_orientedTransverseIncrement
    (c := Real.sign g) hu₀smooth hu₂smooth hg₀smooth hg₂smooth
    hg₀base hg₂base hgne hu₀zero hu₂zero hu₀first hu₂first hGamma
  have hsign₀ : ∀ᶠ s in nhds (0 : ℝ),
      Real.sign (g₀ s) = Real.sign g := by
    rcases lt_or_gt_of_ne hgne with hneg | hpos
    · filter_upwards
        [hg₀smooth.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₀base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₀smooth.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₀base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hsign₂ : ∀ᶠ s in nhds (0 : ℝ),
      Real.sign (g₂ s) = Real.sign g := by
    rcases lt_or_gt_of_ne hgne with hneg | hpos
    · filter_upwards
        [hg₂smooth.continuousAt.tendsto.eventually
          (eventually_lt_nhds (by simpa [hg₂base] using hneg))] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards
        [hg₂smooth.continuousAt.tendsto.eventually
          (eventually_gt_nhds (by simpa [hg₂base] using hpos))] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hqeq : f =ᶠ[nhds 0]
      (fun s ↦ Real.sign g * (-u₂ s / g₂ s) -
        Real.sign g * (-u₀ s / g₀ s)) := by
    filter_upwards [hsign₀, hsign₂] with s hs₀ hs₂
    unfold f fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
    dsimp only [u₀, u₂, U, g₀, g₂, R]
    rw [hs₀, hs₂]
  have hfhalf : (2 : ℝ)⁻¹ * iteratedDeriv 2 f 0 =
      -(Real.sign g / g) * Gamma := by
    rw [hqeq.iteratedDeriv_eq 2]
    exact horiented
  rw [hfhalf]
  rcases lt_or_gt_of_ne hgne with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    field_simp [hgne]
    ring
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    field_simp [hgne]
    ring

/-- Hadamard-coefficient form of the exact pure-normal calculation. -/
theorem
    fiveNodeContinuedTransverseQ_pureMissingRoot_hadamardCoefficient_zero_eq_neg_curvature_div_abs_gap_of_tangent
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (z : SixNodeProbabilityTangent)
    (hzlast : z.1 (Fin.last 5) = 0)
    (hcoord :
      sixNodeExplicitFactorCoordinateTangentFDeriv
          (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w) z =
        sixNodePureNormalCoordinateDirection
          (Polynomial.X - Polynomial.C alpha)) :
    let z5 : Fin 5 → ℝ := fun i ↦ z.1 i.castSucc
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z5 i
    let f : ℝ → ℝ := fun s ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (line s)) -
        fiveNodeContinuedTransverseQ mu alpha (line s)
    secondOrderHadamardCoefficient f 0 1 0 =
      -(fiveNodeMissingRootCurvature
          (threeStepWeightPolynomial mu w)
          (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
          (fiveNodeCompletedNodalPolynomial mu alpha)
          (threeStepWeightEnergy mu w)
          (fiveNodeCurrentRecoveryPivot mu w) alpha /
        |alpha - fiveNodeCurrentRecoveryPivot mu w|) := by
  dsimp only
  rw [secondOrderHadamardCoefficient_zero_real_eq_half_iteratedDeriv]
  exact
    fiveNodeContinuedTransverseQ_pureMissingRoot_halfSecond_eq_neg_curvature_div_abs_gap_of_tangent
      hmu halpha hw hsum hfixed hgap z hzlast hcoord

/-- One-dimensional local Hadamard division with the coefficient kept
explicit.  This small wrapper is useful below because the ordinary affine
weight line has no passive chart variables: vanishing of the value and of
its first derivative gives an exact square, not merely an `O(s²)` bound. -/
private theorem
    eventually_eq_sq_mul_secondOrderHadamard_of_contDiffAt_two
    {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0)
    (hzero : f 0 = 0)
    (hlinear : HasDerivAt f 0 0) :
    ContinuousAt (secondOrderHadamardCoefficient f 0 1) 0 ∧
      ∀ᶠ s in nhds 0,
        f s = s ^ 2 * secondOrderHadamardCoefficient f 0 1 s := by
  have hcoefficient :
      ContinuousAt (secondOrderHadamardCoefficient f 0 1) 0 := by
    have hjoint :=
      continuousAt_secondOrderHadamardCoefficient_zero
        (f := f) (x := (0 : ℝ)) (e := (1 : ℝ)) hf
    have hembed : ContinuousAt (fun s : ℝ ↦ ((0 : ℝ), s)) 0 := by
      fun_prop
    change ContinuousAt
      (fun s : ℝ ↦ secondOrderHadamardCoefficient f 0 1 s) 0
    exact ContinuousAt.comp'
      (f := fun s : ℝ ↦ ((0 : ℝ), s))
      (g := fun p : ℝ × ℝ ↦
        secondOrderHadamardCoefficient f p.1 1 p.2)
      hjoint hembed
  refine ⟨hcoefficient, ?_⟩
  have hsmooth : ∀ᶠ x in nhds (0 : ℝ), ContDiffAt ℝ 2 f x :=
    hf.eventually (by simp)
  have hsegments : ∀ᶠ s in nhds (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 f ((0 : ℝ) + t • (s • (1 : ℝ))) := by
    let path : ℝ × ℝ → ℝ := fun p ↦
      (0 : ℝ) + p.2 • (p.1 • (1 : ℝ))
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hpath : ContinuousAt path ((0 : ℝ), t) := by
      dsimp only [path]
      fun_prop
    have hpathZero : path ((0 : ℝ), t) = 0 := by simp [path]
    change Tendsto path (nhds ((0 : ℝ), t))
      (nhds (path ((0 : ℝ), t))) at hpath
    rw [hpathZero] at hpath
    exact hpath hsmooth
  have hderiv : fderiv ℝ f 0 (1 : ℝ) = 0 := by
    rw [hlinear.hasFDerivAt.fderiv]
    simp
  filter_upwards [hsegments] with s hs
  have hTaylor := map_add_smul_eq_sq_smul_secondOrderHadamard
    (f := f) (x := (0 : ℝ)) (e := (1 : ℝ)) (a := s)
    hs hzero hderiv
  simpa [smul_eq_mul] using hTaylor

/-- Along every affine weight line through a positive regular five-node
fixed pair, the continued-q return increment has an exact local
square factor. The factor is the explicit integral Hadamard coefficient,
so its value at zero is the concrete half-second jet to which the curvature calculation applies.

No root resultant is present: common roots of the two canonical cubics and
collisions of `alpha` with a retained node are allowed. The sole exclusion
is `alpha = theta`, where the adapted coordinate itself changes side and is
not smooth. -/
theorem
    fiveNodeContinuedTransverseQ_returnIncrement_eq_sq_mul_hadamard_eventually
    {mu w z : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    let f : ℝ → ℝ := fun s ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (fun i ↦ w i + s * z i)) -
        fiveNodeContinuedTransverseQ mu alpha
          (fun i ↦ w i + s * z i)
    ContinuousAt (secondOrderHadamardCoefficient f 0 1) 0 ∧
      ∀ᶠ s in nhds 0,
        f s = s ^ 2 * secondOrderHadamardCoefficient f 0 1 s := by
  dsimp only
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) := threeStepWeightReturn mu
  let q : (Fin 5 → ℝ) → ℝ := fiveNodeContinuedTransverseQ mu alpha
  let F : (Fin 5 → ℝ) → ℝ := fun x ↦ q (R x) - q x
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let f : ℝ → ℝ := fun s ↦ F (line s)
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  let v := threeStepWeightMap mu w
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hRsmooth : ContDiffAt ℝ ⊤ R w := by
    simpa [R, v] using
      contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne'
  have hqsmooth : ContDiffAt ℝ ⊤ q w := by
    simpa [q] using
      contDiffAt_fiveNodeContinuedTransverseQ
        hmu hdet hH.ne' hdetv hgap
  have hqReturnSmooth : ContDiffAt ℝ ⊤ (q ∘ R) w := by
    have hout : ContDiffAt ℝ ⊤ q (R w) := by
      rw [hreturn]
      exact hqsmooth
    exact hout.comp w hRsmooth
  have hFsmooth : ContDiffAt ℝ ⊤ F w := by
    simpa [F, Function.comp_def] using hqReturnSmooth.sub hqsmooth
  have hlineSmooth : ContDiff ℝ ⊤ line := by
    dsimp only [line]
    fun_prop
  have hlineZero : line 0 = w := by
    funext i
    simp [line]
  have hfsmooth : ContDiffAt ℝ 2 f 0 := by
    have hFatLineZero : ContDiffAt ℝ 2 F (line 0) := by
      rw [hlineZero]
      exact hFsmooth.of_le (by norm_num)
    have hlineAt : ContDiffAt ℝ 2 line 0 :=
      hlineSmooth.contDiffAt.of_le (by norm_num)
    have hcomp := hFatLineZero.comp (0 : ℝ) hlineAt
    simpa only [f, Function.comp_def] using hcomp
  have hfzero : f 0 = 0 := by
    simp [f, F, hlineZero, hreturn]
  have hlineDeriv : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hFderiv : DifferentiableAt ℝ F w :=
    hFsmooth.differentiableAt (by norm_num)
  have hambient : (fderiv ℝ F w) z = 0 := by
    simpa only [F, q, R] using
      fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero
        hmu alpha hw hsum heval hfixed hgap (z := z)
  have hflinear : HasDerivAt f 0 0 := by
    have hcomp := hFderiv.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hlineDeriv hlineZero.symm
    rw [hambient] at hcomp
    have hfeq : f = F ∘ line := by rfl
    rw [hfeq]
    exact hcomp
  simpa only [f, F, q, R, line] using
    eventually_eq_sq_mul_secondOrderHadamard_of_contDiffAt_two
      hfsmooth hfzero hflinear

/-- Strictly positive intrinsic curvature makes the returned
continued transverse coordinate locally no larger than the incoming one
along every accessible pure missing-root normal line. -/
theorem
    eventually_fiveNodeContinuedTransverseQ_return_le_along_pureMissingRoot_of_curvature_pos_and_tangent
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          Polynomial.C (threeStepWeightEnergy mu w))
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w)
    (hcurvature : 0 < fiveNodeMissingRootCurvature
      (threeStepWeightPolynomial mu w)
      (threeStepWeightPolynomial mu (threeStepWeightMap mu w))
      (fiveNodeCompletedNodalPolynomial mu alpha)
      (threeStepWeightEnergy mu w)
      (fiveNodeCurrentRecoveryPivot mu w) alpha)
    (z : SixNodeProbabilityTangent)
    (hzlast : z.1 (Fin.last 5) = 0)
    (hcoord :
      sixNodeExplicitFactorCoordinateTangentFDeriv
          (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w) z =
        sixNodePureNormalCoordinateDirection
          (Polynomial.X - Polynomial.C alpha)) :
    let z5 : Fin 5 → ℝ := fun i ↦ z.1 i.castSucc
    let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z5 i
    ∀ᶠ s in nhds (0 : ℝ),
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (line s)) ≤
        fiveNodeContinuedTransverseQ mu alpha (line s) := by
  dsimp only
  let z5 : Fin 5 → ℝ := fun i ↦ z.1 i.castSucc
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z5 i
  let f : ℝ → ℝ := fun s ↦
    fiveNodeContinuedTransverseQ mu alpha
        (threeStepWeightReturn mu (line s)) -
      fiveNodeContinuedTransverseQ mu alpha (line s)
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun P : ℝ[X] ↦ P.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i), hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  have hsquare :=
    fiveNodeContinuedTransverseQ_returnIncrement_eq_sq_mul_hadamard_eventually
      hmu alpha hw hsum heval hfixed hgap (z := z5)
  dsimp only at hsquare
  have hcoefficient :=
    fiveNodeContinuedTransverseQ_pureMissingRoot_hadamardCoefficient_zero_eq_neg_curvature_div_abs_gap_of_tangent
      hmu halpha hw hsum hfixed hgap z hzlast hcoord
  dsimp only at hcoefficient
  have hgapAbs : 0 < |alpha - fiveNodeCurrentRecoveryPivot mu w| :=
    abs_pos.mpr (sub_ne_zero.mpr hgap)
  have hcoefficientNeg :
      secondOrderHadamardCoefficient f 0 1 0 < 0 := by
    rw [hcoefficient]
    exact neg_lt_zero.mpr (div_pos hcurvature hgapAbs)
  have hcoefficientEventually : ∀ᶠ s in nhds (0 : ℝ),
      secondOrderHadamardCoefficient f 0 1 s < 0 :=
    hsquare.1.tendsto.eventually (eventually_lt_nhds hcoefficientNeg)
  filter_upwards [hsquare.2, hcoefficientEventually] with s hs hcoeff
  apply sub_nonpos.mp
  change f s ≤ 0
  have hs' : f s =
      s ^ 2 * secondOrderHadamardCoefficient f 0 1 s := by
    simpa [f, line] using hs
  rw [hs']
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hcoeff.le

/-! ## Exact endpoint vanishing and the endpoint-normal-form consumer -/

/-- The transverse return increment vanishes identically on every regular
four-node face of the five-node chart. In recovery coordinates the equation
`w j = 0` is exactly the endpoint equation for the moving pivot. Thus this
is the concrete endpoint zero used in the two endpoint divisions of the square division; it does not appeal to coprimality of the two canonical cubics or to
separation of the auxiliary completion root. -/
theorem
    fiveNodeContinuedTransverseQ_return_eq_self_of_regular_zeroWeight
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (j : Fin 5)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzero : w j = 0) :
    fiveNodeContinuedTransverseQ mu alpha
        (threeStepWeightReturn mu w) =
      fiveNodeContinuedTransverseQ mu alpha w := by
  rw [fiveNode_threeStepWeightReturn_eq_self_of_regular_zeroWeight
    hmu j hdet henergy hdetNext henergyNext hsum hzero]

/-- Difference form of the regular four-node-face endpoint identity. -/
theorem
    fiveNodeContinuedTransverseQ_returnIncrement_eq_zero_of_regular_zeroWeight
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (j : Fin 5)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hzero : w j = 0) :
    fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu w) -
        fiveNodeContinuedTransverseQ mu alpha w = 0 := by
  rw [fiveNodeContinuedTransverseQ_return_eq_self_of_regular_zeroWeight
    hmu alpha j hdet henergy hdetNext henergyNext hsum hzero]
  ring

/-- The scalar sign conclusion of the square division, with the endpoint distance kept
explicit. Writing the Taylor expansion with an exact continuous unit
absorbs its `O(dθ |a|³)` remainder into `c`; the theorem records precisely
the inequalities needed afterwards. At either endpoint the distance
factor is zero, so the conclusion remains valid without dividing by it. -/
theorem fiveNodeContinuedTransverseQ_return_le_of_endpointNormalForm
    (mu : Fin 5 → ℝ) (alpha ell r c : ℝ) (w : Fin 5 → ℝ)
    (hpivot : fiveNodeCurrentRecoveryPivot mu w ∈ Set.Icc ell r)
    (hc : 0 ≤ c)
    (hnormalForm :
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu w) -
          fiveNodeContinuedTransverseQ mu alpha w =
        -c *
          ((fiveNodeCurrentRecoveryPivot mu w - ell) *
            (r - fiveNodeCurrentRecoveryPivot mu w)) *
          fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w ^ 2) :
    fiveNodeContinuedTransverseQ mu alpha
        (threeStepWeightReturn mu w) ≤
      fiveNodeContinuedTransverseQ mu alpha w := by
  have hd : 0 ≤
      (fiveNodeCurrentRecoveryPivot mu w - ell) *
        (r - fiveNodeCurrentRecoveryPivot mu w) :=
    mul_nonneg (sub_nonneg.mpr hpivot.1) (sub_nonneg.mpr hpivot.2)
  have hmain : 0 ≤
      c *
        ((fiveNodeCurrentRecoveryPivot mu w - ell) *
          (r - fiveNodeCurrentRecoveryPivot mu w)) *
        fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w ^ 2 :=
    mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
  rw [← sub_nonpos]
  rw [hnormalForm]
  linarith

/-- The inequality form of the square division. A factored cubic Taylor remainder is
absorbed by the strictly positive quadratic coefficient once the current
normal is small. The proof never cancels the endpoint distance, so it also
covers either endpoint, where the Taylor bound itself forces the increment
to vanish. -/
theorem fiveNodeContinuedTransverseQ_return_le_of_endpointTaylorBound
    (mu : Fin 5 → ℝ) (alpha ell r coefficient c0 C : ℝ)
    (w : Fin 5 → ℝ)
    (hpivot : fiveNodeCurrentRecoveryPivot mu w ∈ Set.Icc ell r)
    (hc0 : 0 < c0) (hC : 0 ≤ C) (hcoefficient : c0 ≤ coefficient)
    (hsmall : C *
      |fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w| ≤ c0)
    (hTaylor :
      |(fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu w) -
            fiveNodeContinuedTransverseQ mu alpha w) +
          coefficient *
            ((fiveNodeCurrentRecoveryPivot mu w - ell) *
              (r - fiveNodeCurrentRecoveryPivot mu w)) *
            fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w ^ 2| ≤
        C *
          ((fiveNodeCurrentRecoveryPivot mu w - ell) *
            (r - fiveNodeCurrentRecoveryPivot mu w)) *
          |fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w| ^ 3) :
    fiveNodeContinuedTransverseQ mu alpha
        (threeStepWeightReturn mu w) ≤
      fiveNodeContinuedTransverseQ mu alpha w := by
  let d := (fiveNodeCurrentRecoveryPivot mu w - ell) *
    (r - fiveNodeCurrentRecoveryPivot mu w)
  let a := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w
  let increment := fiveNodeContinuedTransverseQ mu alpha
      (threeStepWeightReturn mu w) -
    fiveNodeContinuedTransverseQ mu alpha w
  have hd : 0 ≤ d := by
    dsimp only [d]
    exact mul_nonneg (sub_nonneg.mpr hpivot.1) (sub_nonneg.mpr hpivot.2)
  have hda : 0 ≤ d * a ^ 2 := mul_nonneg hd (sq_nonneg a)
  have hcubic : C * d * |a| ^ 3 ≤ coefficient * d * a ^ 2 := by
    calc
      C * d * |a| ^ 3 = (C * |a|) * (d * |a| ^ 2) := by ring
      _ = (C * |a|) * (d * a ^ 2) := by rw [sq_abs]
      _ ≤ c0 * (d * a ^ 2) :=
        mul_le_mul_of_nonneg_right (by simpa only [a] using hsmall) hda
      _ ≤ coefficient * (d * a ^ 2) :=
        mul_le_mul_of_nonneg_right hcoefficient hda
      _ = coefficient * d * a ^ 2 := by ring
  have hupper : increment + coefficient * d * a ^ 2 ≤
      C * d * |a| ^ 3 := by
    exact (le_abs_self _).trans (by
      simpa only [increment, d, a] using hTaylor)
  have hincrement : increment ≤ 0 := by linarith
  exact sub_nonpos.mp (by simpa only [increment] using hincrement)

variable { ι : Type* } [Fintype ι] [DecidableEq ι]

/-- The collision-safe current-root normal tends to zero on the actual
completion tail.  Only the already controlled degree-five and degree-four
coefficients of the ordinary-power product defect occur, so neither a
missing-root/node collision nor a common cubic root needs to be excluded. -/
theorem tendsto_fiveNodeCompletion_continuedCurrentNormal_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    Tendsto
      (fun n ↦ fiveNodeContinuedFactorNormalAtCurrentPivot
        (orderedCompletionSpectrum hlam data hcard) alpha
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 0) := by
  let R : ℕ → ℝ[X] := fun n ↦
    fiveNodeCompletionActualProductDefect hlam data hcard alpha n
  let c := -alpha -
    (fiveNodeCompletedNodalPolynomial
      (orderedCompletionSpectrum hlam data hcard) alpha).coeff 5
  have htop := fiveNodeCompletionActualProductDefect_top_tendsto_zero
    hlam hblock data hcard hfactor
  have hsum : Tendsto
      (fun n ↦ (R n).coeff 4 + c * (R n).coeff 5)
      atTop (nhds 0) := by
    simpa using htop.2.add (tendsto_const_nhds.mul htop.1)
  simpa only [R, c, fiveNodeCompletionActualProductDefect,
    fiveNodeContinuedFactorNormalAtCurrentPivot] using hsum

/-- A sequence contained in a compact set eventually belongs to every open
set containing all of its map-cluster points. -/
private theorem eventually_mem_open_of_compact_of_all_mapClusterPt_mem_zeroExternal
    {x : ℕ → Fin 5 → ℝ} {K U : Set (Fin 5 → ℝ)}
    (hK : IsCompact K) (hx : ∀ n, x n ∈ K)
    (hU : IsOpen U)
    (hcluster : ∀ a, MapClusterPt a atTop x → a ∈ U) :
    ∀ᶠ n in atTop, x n ∈ U := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, x n ∉ U := not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiOutside⟩ := extraction_of_frequently_atTop hfreq
  have hxphi (n : ℕ) : x (phi n) ∈ K := hx (phi n)
  obtain ⟨a, haK, psi, hpsi, ha⟩ := hK.tendsto_subseq hxphi
  have hcomp : StrictMono (phi ∘ psi) := hphi.comp hpsi
  have ha' : Tendsto (fun n ↦ x ((phi ∘ psi) n)) atTop (nhds a) := by
    simpa [Function.comp_def] using ha
  have haCluster : MapClusterPt a atTop x :=
    MapClusterPt.of_comp hcomp.tendsto_atTop ha'.mapClusterPt
  have haU : a ∈ U := hcluster a haCluster
  have hevent : ∀ᶠ n in atTop, x ((phi ∘ psi) n) ∈ U :=
    ha'.eventually (hU.mem_nhds haU)
  obtain ⟨n, hn⟩ := hevent.exists
  exact hphiOutside (psi n) (by simpa [Function.comp_def] using hn)

/-- Compactness upgrades the collision-safe local decrement at every
completion cluster point to the actual ordered-retraction tail. -/
theorem
    eventually_fiveNodeCompletion_returnIncrement_nonpos_of_positiveOmega
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard
    ∀ᶠ n in atTop,
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (w n)) ≤
        fiveNodeContinuedTransverseQ mu alpha (w n) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ¬
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (w n)) ≤
        fiveNodeContinuedTransverseQ mu alpha (w n) :=
    not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiBad⟩ := extraction_of_frequently_atTop hfreq
  have hwSimplex (n : ℕ) : w (phi n) ∈ stdSimplex ℝ (Fin 5) := by
    simpa only [w] using
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by omega) (phi n)
  obtain ⟨a, haSimplex, psi, hpsi, ha⟩ :=
    (isCompact_stdSimplex ℝ (Fin 5)).tendsto_subseq hwSimplex
  have hcomp : StrictMono (phi ∘ psi) := hphi.comp hpsi
  have ha' : Tendsto (fun n ↦ w ((phi ∘ psi) n)) atTop (nhds a) := by
    simpa [Function.comp_def] using ha
  have haCluster : MapClusterPt a atTop w :=
    MapClusterPt.of_comp hcomp.tendsto_atTop ha'.mapClusterPt
  have hlocal :=
    eventually_fiveNodeCompletion_cluster_returnIncrement_nonpos_on_probabilityChart_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster hw₀pos
        (by simpa only [w] using haCluster)
  let z : ℕ → FiveNodeProbabilityTangent := fun n ↦
    ⟨w ((phi ∘ psi) n) - a, by
      change ∑ i : Fin 5, (w ((phi ∘ psi) n) i - a i) = 0
      rw [Finset.sum_sub_distrib,
        (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
          hlam hnonzero data hcard (by omega) ((phi ∘ psi) n)).2,
        haSimplex.2]
      ring⟩
  have hchart (n : ℕ) : fiveNodeProbabilityAffineChart a (z n) =
      w ((phi ∘ psi) n) := by
    funext i
    simp [z, fiveNodeProbabilityAffineChart]
  have hz : Tendsto z atTop (nhds 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ w ((phi ∘ psi) n) - a) atTop
      (nhds (0 : Fin 5 → ℝ))
    have hz' : Tendsto (fun n ↦ w ((phi ∘ psi) n) - a) atTop
        (nhds (a - a)) := ha'.sub tendsto_const_nhds
    simpa only [sub_self] using hz'
  have hlocalAlong := hz.eventually hlocal
  obtain ⟨n, hn⟩ := hlocalAlong.exists
  have hnonneg : ∀ i,
      0 ≤ fiveNodeProbabilityAffineChart a (z n) i := by
    rw [hchart n]
    exact (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) ((phi ∘ psi) n)).1
  have hgood := hn hnonneg
  exact hphiBad (psi n) (by
    simpa only [Function.comp_apply, hchart n] using hgood)

/-- Exact zero-external `hunforced` premise obtained from the clusterwise
endpoint-safe decrement, with no supplied normal form. -/
theorem
    eventually_fiveNodeCompletion_zeroExternal_unforced_decrement_of_positiveOmega
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i) :
    ∀ᶠ n in atTop,
      fiveNodeContinuedTransverseQ
          (orderedCompletionSpectrum hlam data hcard) alpha
          (fiveNodeExternalReturnedCoreRescaled
            (orderedCompletionSpectrum hlam data hcard) lam
            (orderedCompletionRetraction hlam data hcard n)
            data.energy 0) ≤
        fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard alpha n := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  have hdecrement :=
    eventually_fiveNodeCompletion_returnIncrement_nonpos_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster hw₀pos
  have hzeroReturn :=
    eventually_fiveNodeCompletion_zeroExternalContinuedTransverseQ_eq_return
      hlam hblock hnonzero data hcard alpha
  filter_upwards [hdecrement, hzeroReturn] with n hn hnZero
  calc
    fiveNodeContinuedTransverseQ mu alpha
          (fiveNodeExternalReturnedCoreRescaled
            mu lam (w n) data.energy 0) =
        fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (w n)) := by
            simpa only [mu, w] using hnZero
    _ ≤ fiveNodeContinuedTransverseQ mu alpha (w n) := by
          simpa only [mu, w] using hn
    _ = fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard alpha n := by rfl

/-- Positive omega and a nonempty one-sided neutral set force the
actual favorable continued transverse coordinate to be eventually
nonnegative. -/
theorem
    eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_positiveOmega
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (hbranchSide :
      (orderedCompletionSpectrum hlam data hcard 2 < alpha ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha) ∨
      (alpha < orderedCompletionSpectrum hlam data hcard 2 ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k)) :
    ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n := by
  have hunforced :=
    eventually_fiveNodeCompletion_zeroExternal_unforced_decrement_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster hw₀pos
  exact
    eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_positiveOmega_and_unforced
      hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster hw₀pos
        hbranchSide hunforced

/-- The exact favorable-sign interface consumed by the checked five-node
canonical cancellation and restart closure. -/
theorem
    fiveNodeCompletionPivotSideTransverseNonnegativeAtPositiveOmega_of_zeroExternalUnforced
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    FiveNodeCompletionPivotSideTransverseNonnegativeAtPositiveOmega
      hlam data hcard alpha := by
  dsimp only [FiveNodeCompletionPivotSideTransverseNonnegativeAtPositiveOmega]
  intro w₀ hw₀Cluster hw₀pos hbranchSide
  exact
    eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster hw₀pos
        hbranchSide

/-- Unconditional five-node factor-and-rigidity package in the exact form
used by restart-three completion closure. -/
theorem
    threeStepCompletion_exists_factor_and_oneSidedRigidity_of_zeroExternalUnforced
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    ∃ alpha : ℝ,
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
          Lagrange.nodal data.completion lam * (X - C alpha) ∧
        FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
          hlam data hcard alpha := by
  exact
    threeStepCompletion_exists_factor_and_oneSidedRigidity_of_actualTransverseQ
      hlam hblock hnonzero data hcard
        (fun alpha hfactor hneutral ↦
          fiveNodeCompletionPivotSideTransverseNonnegativeAtPositiveOmega_of_zeroExternalUnforced
            hlam hblock hnonzero data hcard hfactor hneutral)

/-- Collision- and endpoint-safe bridge from the exact local
normal form to the `hunforced` premise of the finite-coordinate barrier.

`unit` is the exact coefficient obtained after absorbing the cubic
remainder into the leading coefficient. Its positivity is required
only at completion cluster points. Continuity and compactness then
make it positive on the actual tail. The endpoint distance is never
cancelled, so both closed pivot endpoints are included; no condition on
common roots of the limiting cubics or on a missing-root/node collision is
present. -/
theorem
    eventually_fiveNodeCompletion_zeroExternal_unforced_decrement_of_endpointNormalForm
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha ell r : ℝ}
    (unit : (Fin 5 → ℝ) → ℝ)
    (hunitContinuous : Continuous unit)
    (hunitCluster : ∀ u : Fin 5 → ℝ,
      MapClusterPt u atTop
          (orderedCompletionRetraction hlam data hcard) →
        0 < unit u)
    (hpivot : ∀ᶠ n in atTop,
      fiveNodeCurrentRecoveryPivot
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n) ∈ Set.Icc ell r)
    (hnormalForm : ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu (w n)) -
          fiveNodeContinuedTransverseQ mu alpha (w n) =
        -unit (w n) *
          ((fiveNodeCurrentRecoveryPivot mu (w n) - ell) *
            (r - fiveNodeCurrentRecoveryPivot mu (w n))) *
          fiveNodeContinuedFactorNormalAtCurrentPivot
            mu alpha (w n) ^ 2) :
    ∀ᶠ n in atTop,
      fiveNodeContinuedTransverseQ
          (orderedCompletionSpectrum hlam data hcard) alpha
          (fiveNodeExternalReturnedCoreRescaled
            (orderedCompletionSpectrum hlam data hcard) lam
            (orderedCompletionRetraction hlam data hcard n)
            data.energy 0) ≤
        fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard alpha n := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let U : Set (Fin 5 → ℝ) := {u | 0 < unit u}
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 5) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) n
  have hUopen : IsOpen U := by
    dsimp only [U]
    exact isOpen_lt continuous_const hunitContinuous
  have htailUnit : ∀ᶠ n in atTop, 0 < unit (w n) := by
    have hmem := eventually_mem_open_of_compact_of_all_mapClusterPt_mem_zeroExternal
      (x := w) (K := stdSimplex ℝ (Fin 5)) (U := U)
      (isCompact_stdSimplex ℝ (Fin 5)) hwSimplex hUopen
      (fun u hu ↦ hunitCluster u (by simpa only [w] using hu))
    simpa only [U, Set.mem_ofPred_eq] using hmem
  have hzeroReturn :=
    eventually_fiveNodeCompletion_zeroExternalContinuedTransverseQ_eq_return
      hlam hblock hnonzero data hcard alpha
  filter_upwards [htailUnit, hpivot, hnormalForm, hzeroReturn] with
      n hnUnit hnPivot hnForm hnZero
  have hdec := fiveNodeContinuedTransverseQ_return_le_of_endpointNormalForm
    mu alpha ell r (unit (w n)) (w n)
    (by simpa [mu, w] using hnPivot) hnUnit.le
    (by simpa only [mu, w] using hnForm)
  calc
    fiveNodeContinuedTransverseQ mu alpha
          (fiveNodeExternalReturnedCoreRescaled
            mu lam (w n) data.energy 0) =
        fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (w n)) := by
            simpa only [mu, w] using hnZero
    _ ≤ fiveNodeContinuedTransverseQ mu alpha (w n) := hdec
    _ = fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard alpha n := by
            rfl

/-- Direct closure once the collision-safe endpoint normal
form has been supplied. This packages the preceding zero-external decrement
as the exact `hunforced` input of the established positive-omega
finite-coordinate barrier. -/
theorem
    eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_positiveOmega_and_endpointNormalForm
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha ell r : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (hbranchSide :
      (orderedCompletionSpectrum hlam data hcard 2 < alpha ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha) ∨
      (alpha < orderedCompletionSpectrum hlam data hcard 2 ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k))
    (unit : (Fin 5 → ℝ) → ℝ)
    (hunitContinuous : Continuous unit)
    (hunitCluster : ∀ u : Fin 5 → ℝ,
      MapClusterPt u atTop
          (orderedCompletionRetraction hlam data hcard) →
        0 < unit u)
    (hpivot : ∀ᶠ n in atTop,
      fiveNodeCurrentRecoveryPivot
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n) ∈ Set.Icc ell r)
    (hnormalForm : ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu (w n)) -
          fiveNodeContinuedTransverseQ mu alpha (w n) =
        -unit (w n) *
          ((fiveNodeCurrentRecoveryPivot mu (w n) - ell) *
            (r - fiveNodeCurrentRecoveryPivot mu (w n))) *
          fiveNodeContinuedFactorNormalAtCurrentPivot
            mu alpha (w n) ^ 2) :
    ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n := by
  have hunforced :=
    eventually_fiveNodeCompletion_zeroExternal_unforced_decrement_of_endpointNormalForm
      hlam hblock hnonzero data hcard unit hunitContinuous hunitCluster
        hpivot hnormalForm
  exact
    eventually_nonneg_fiveNodeCompletionActualContinuedTransverseQ_of_positiveOmega_and_unforced
      hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster hw₀pos
        hbranchSide hunforced

end

end ProofProject
