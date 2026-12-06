module

public import ProofProject.ThreeStepAnalyticity
public import ProofProject.SixNodeSignedEndpointReconstructedReturn
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section


/-!
# Analytic recovered coordinates for the signed six-node chart

All constructions in the regular six-node chart are rational, apart from the
labelled quadratic-root formula.  The latter is analytic on the positive
discriminant locus because the positive real square root is locally
`exp (log x / 2)`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

set_option maxHeartbeats 2400000

private theorem analyticAt_pi_apply (i : Fin n) (w : Fin n → ℝ) :
    AnalyticAt ℝ (fun v : Fin n → ℝ ↦ v i) w :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

/-- The positive real square root is real analytic at every positive point. -/
theorem analyticAt_real_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ Real.sqrt x := by
  have hmodel : AnalyticAt ℝ
      (fun y : ℝ ↦ Real.exp (Real.log y / 2)) x :=
    ((analyticAt_id.log hx).div_const (c := (2 : ℝ))).rexp'
  apply hmodel.congr
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [← Real.exp_log (Real.sqrt_pos.2 hy), Real.log_sqrt hy.le]

/-- The smaller labelled quadratic root is analytic on the positive
discriminant locus. -/
theorem analyticAt_sixNodeLowerRootOfCoefficients
    {k : Fin 2 → ℝ} (hdisc : 0 < sixNodeQuadraticDiscriminant k) :
    AnalyticAt ℝ sixNodeLowerRootOfCoefficients k := by
  have h0 : AnalyticAt ℝ (fun x : Fin 2 → ℝ ↦ x 0) k :=
    analyticAt_pi_apply 0 k
  have h1 : AnalyticAt ℝ (fun x : Fin 2 → ℝ ↦ x 1) k :=
    analyticAt_pi_apply 1 k
  have hd : AnalyticAt ℝ sixNodeQuadraticDiscriminant k := by
    unfold sixNodeQuadraticDiscriminant
    exact (h1.pow 2).sub (analyticAt_const.mul h0)
  unfold sixNodeLowerRootOfCoefficients
  exact (h1.neg.sub ((analyticAt_real_sqrt_of_pos hdisc).comp hd)).div_const
    (c := (2 : ℝ))

/-- The larger labelled quadratic root is analytic on the same locus. -/
theorem analyticAt_sixNodeUpperRootOfCoefficients
    {k : Fin 2 → ℝ} (hdisc : 0 < sixNodeQuadraticDiscriminant k) :
    AnalyticAt ℝ sixNodeUpperRootOfCoefficients k := by
  have h0 : AnalyticAt ℝ (fun x : Fin 2 → ℝ ↦ x 0) k :=
    analyticAt_pi_apply 0 k
  have h1 : AnalyticAt ℝ (fun x : Fin 2 → ℝ ↦ x 1) k :=
    analyticAt_pi_apply 1 k
  have hd : AnalyticAt ℝ sixNodeQuadraticDiscriminant k := by
    unfold sixNodeQuadraticDiscriminant
    exact (h1.pow 2).sub (analyticAt_const.mul h0)
  unfold sixNodeUpperRootOfCoefficients
  exact (h1.neg.add ((analyticAt_real_sqrt_of_pos hdisc).comp hd)).div_const
    (c := (2 : ℝ))

/-- The recovered nodal value is analytic at every regular weight. -/
theorem analyticAt_sixNodeRecoveredNodalValue
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (i : Fin 6) :
    AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ sixNodeRecoveredNodalValue lam v i) w := by
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  have hnum : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        v i * threeStepWeightEval lam v (lam i)) w :=
    (analyticAt_pi_apply i w).mul
      (analyticAt_threeStepWeightEval lam hdet (lam i))
  have hden : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        threeStepWeightEnergy lam v * sixNodeNodalWeight lam i) w :=
    (analyticAt_threeStepWeightEnergy lam hdet).mul analyticAt_const
  exact hnum.div hden (mul_ne_zero hH hc)

/-- Every coefficient of the explicitly recovered quadratic is analytic at
a regular weight. -/
theorem analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (n : ℕ) :
    AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff n) w := by
  unfold sixNodeExplicitRecoveredQuadratic
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  exact (analyticAt_sixNodeRecoveredNodalValue hlam hdet hH
    (sixNodeRecoveryIndex j)).mul analyticAt_const

/-- The two free recovered-quadratic coefficients are jointly analytic. -/
theorem analyticAt_sixNodeExplicitRecoveredQuadraticCoefficients
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0) :
    AnalyticAt ℝ (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
  apply AnalyticAt.pi
  intro j
  exact analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
    hlam hdet hH (j : ℕ)

/-- The signed-amplitude reconstruction is polynomial, hence analytic. -/
theorem analyticAt_sixNodeSignedEndpointWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointWeight base gamma beta pivot) p := by
  have hp1 : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.1) p :=
    analyticAt_fst
  have hp2 : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.2) p :=
    analyticAt_snd
  have hp21 : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.2.1) p :=
    analyticAt_fst.comp hp2
  have hp22 : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.2.2) p :=
    analyticAt_snd.comp hp2
  have hretained : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (q.1 : Fin 6 → ℝ)) p :=
    by
      have hsub :=
        (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.analyticAt p.1
      simpa only [Function.comp_def, Submodule.subtypeL_apply] using
        hsub.comp hp1
  apply AnalyticAt.pi
  intro i
  have hretained_i : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (q.1 : Fin 6 → ℝ) i) p :=
    (analyticAt_pi_apply i (p.1 : Fin 6 → ℝ)).comp
      (f := fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (q.1 : Fin 6 → ℝ)) hretained
  have hgamma : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (Pi.single gamma (q.2.1 ^ 2) : Fin 6 → ℝ) i) p := by
    by_cases h : gamma = i
    · subst i
      simp only [Pi.single_eq_same]
      change AnalyticAt ℝ ((fun q :
        SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.2.1) ^ 2) p
      exact hp21.pow 2
    · simp only [Pi.single_apply, if_neg (Ne.symm h)]
      exact (analyticAt_const : AnalyticAt ℝ
        (fun _ : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ (0 : ℝ)) p)
  have hbeta : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (Pi.single beta (q.2.2 ^ 2) : Fin 6 → ℝ) i) p := by
    by_cases h : beta = i
    · subst i
      simp only [Pi.single_eq_same]
      change AnalyticAt ℝ ((fun q :
        SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.2.2) ^ 2) p
      exact hp22.pow 2
    · simp only [Pi.single_apply, if_neg (Ne.symm h)]
      exact (analyticAt_const : AnalyticAt ℝ
        (fun _ : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ (0 : ℝ)) p)
  have hpivot : AnalyticAt ℝ
      (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (Pi.single pivot (q.2.1 ^ 2 + q.2.2 ^ 2) : Fin 6 → ℝ) i) p := by
    by_cases h : pivot = i
    · subst i
      simp only [Pi.single_eq_same]
      change AnalyticAt ℝ
        ((fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.2.1) ^ 2 +
          (fun q : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ q.2.2) ^ 2) p
      exact (hp21.pow 2).add (hp22.pow 2)
    · simp only [Pi.single_apply, if_neg (Ne.symm h)]
      exact (analyticAt_const : AnalyticAt ℝ
        (fun _ : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ (0 : ℝ)) p)
  change AnalyticAt ℝ (fun q ↦
    base i + (q.1 : Fin 6 → ℝ) i +
      (Pi.single gamma (q.2.1 ^ 2) : Fin 6 → ℝ) i +
      (Pi.single beta (q.2.2 ^ 2) : Fin 6 → ℝ) i -
        (Pi.single pivot (q.2.1 ^ 2 + q.2.2 ^ 2) : Fin 6 → ℝ) i) p
  exact (((analyticAt_const.add hretained_i).add hgamma).add hbeta).sub hpivot

/-- The two-block return composed with the signed chart is analytic
at the zero section. -/
theorem analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    AnalyticAt ℝ
      (fun p ↦ threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hchart := analyticAt_sixNodeSignedEndpointWeight
    base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  have hreturn := analyticAt_threeStepWeightReturn
    lam hdet henergy hdetNext henergyNext
  have hreturn' : AnalyticAt ℝ (threeStepWeightReturn lam)
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [sixNodeSignedEndpointWeight_origin] using hreturn
  simpa only [Function.comp_def] using hreturn'.comp hchart

/-- Current recovered-quadratic coefficients are analytic in the signed
chart at its zero section. -/
theorem analyticAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have houter := analyticAt_sixNodeExplicitRecoveredQuadraticCoefficients
    hlam hdet henergy
  have hinner := analyticAt_sixNodeSignedEndpointWeight base gamma beta pivot
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  have houterAt : AnalyticAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam)
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [sixNodeSignedEndpointWeight_origin] using houter
  change AnalyticAt ℝ
    (fun p ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)) _
  exact houterAt.comp hinner

/-- Returned recovered-quadratic coefficients are analytic at the fixed
zero-section base. -/
theorem analyticAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hreturn :=
    analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hfixedReturn :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have houter := analyticAt_sixNodeExplicitRecoveredQuadraticCoefficients
    hlam hdet henergy
  have houterAt : AnalyticAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam)
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta))) := by
    simpa [hfixedReturn] using houter
  change AnalyticAt ℝ
    (fun p ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))) _
  exact houterAt.comp
    (f := fun p ↦ threeStepWeightReturn lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)) hreturn

/-! ## Labelled analytic roots in the signed chart -/

theorem analyticAt_sixNodeSignedEndpointCurrentLowerRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := analyticAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet henergy
  have hdiscEq :=
    sixNodeSignedEndpointCurrentQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hdisc : 0 < sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [hdiscEq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change AnalyticAt ℝ
    (fun p ↦ sixNodeLowerRootOfCoefficients
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (analyticAt_sixNodeLowerRootOfCoefficients hdisc).comp hcoeff

theorem analyticAt_sixNodeSignedEndpointCurrentUpperRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := analyticAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet henergy
  have hdiscEq :=
    sixNodeSignedEndpointCurrentQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hdisc : 0 < sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [hdiscEq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change AnalyticAt ℝ
    (fun p ↦ sixNodeUpperRootOfCoefficients
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (analyticAt_sixNodeUpperRootOfCoefficients hdisc).comp hcoeff

theorem analyticAt_sixNodeSignedEndpointReturnedLowerRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedLowerRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := analyticAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hdiscEq :=
    sixNodeSignedEndpointReturnedQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  have hdisc : 0 < sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [hdiscEq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change AnalyticAt ℝ
    (fun p ↦ sixNodeLowerRootOfCoefficients
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (analyticAt_sixNodeLowerRootOfCoefficients hdisc).comp hcoeff

theorem analyticAt_sixNodeSignedEndpointReturnedUpperRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedUpperRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := analyticAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hdiscEq :=
    sixNodeSignedEndpointReturnedQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  have hdisc : 0 < sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [hdiscEq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change AnalyticAt ℝ
    (fun p ↦ sixNodeUpperRootOfCoefficients
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (analyticAt_sixNodeUpperRootOfCoefficients hdisc).comp hcoeff

theorem analyticAt_sixNodeSignedEndpointLowerRootIncrement
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  exact (analyticAt_sixNodeSignedEndpointReturnedLowerRoot
    (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta).sub
    (analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot)
      hlam hdet henergy hgb hbaseGamma hbaseBeta)

theorem analyticAt_sixNodeSignedEndpointUpperRootIncrement
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  exact (analyticAt_sixNodeSignedEndpointReturnedUpperRoot
    (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta).sub
    (analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot)
      hlam hdet henergy hgb hbaseGamma hbaseBeta)

end

end ProofProject
