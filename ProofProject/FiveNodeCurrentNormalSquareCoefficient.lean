module

public import ProofProject.FiveNodeCompletionZeroExternalUnforced

@[expose] public section


/-!
# The exact square coefficient in the moving current normal

This is the coefficient in the normal used by the six-node face
restriction. It uses a normalized current-normal direction at a positive
five-node fixed pair, so no division by an endpoint weight is made.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

theorem fiveNodeContinuedTransverseQ_currentSquareCoefficient_eq_neg_curvature
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (u : FiveNodeProbabilityTangent)
    (hpositive : ∀ i, 0 < fiveNodeProbabilityAffineChart w u i)
    (hsum : ∑ i : Fin 5, fiveNodeProbabilityAffineChart w u i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hPQ : P ≠ Q) (hH : 0 < H)
    (hfactorPolynomial : P * Q - C H =
      Lagrange.nodal Finset.univ mu * (X - C alpha))
    (hrecovery : ∀ i, fiveNodeProbabilityAffineChart w u i =
      fiveNodeNodalWeight mu i * (mu i - theta) * Q.eval (mu i))
    (hgap : alpha ≠ theta)
    (coefficient : FiveNodeProbabilityTangent → ℝ)
    (hcoefficient : ContinuousAt coefficient u)
    (hfactor : ∀ᶠ y in nhds u,
      fiveNodeContinuedTransverseQ mu alpha
            (threeStepWeightReturn mu (fiveNodeProbabilityAffineChart w y)) -
          fiveNodeContinuedTransverseQ mu alpha
            (fiveNodeProbabilityAffineChart w y) =
        fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
            (fiveNodeProbabilityAffineChart w y) ^ 2 * coefficient y) :
    coefficient u =
      -(fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H theta alpha /
        |alpha - theta| ^ 3) := by
  let x := fiveNodeProbabilityAffineChart w u
  obtain ⟨hPcanonical, henergy, hQraw, hproduct, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hmu hpositive hP hQ hH
      hfactorPolynomial hrecovery
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hH.ne' hi.symm
  have heval (i : Fin 5) : threeStepWeightEval mu x (mu i) ≠ 0 := by
    rw [← threeStepWeightPolynomial_eval, hPcanonical]
    exact hPne i
  have hQcanonical : threeStepWeightPolynomial mu
      (threeStepWeightMap mu x) = Q := by
    rw [fiveNode_threeStepWeightPolynomial_map_eq_unnormalized hmu
      hpositive (by simpa only [threeStepWeightPolynomial_eval] using heval)]
    exact hQraw
  have hfixed : threeStepWeightPolynomial mu x *
        threeStepWeightPolynomial mu (threeStepWeightMap mu x) =
      fiveNodeCompletedNodalPolynomial mu alpha +
        C (threeStepWeightEnergy mu x) := by
    rw [hPcanonical, hQcanonical, henergy,
      fiveNodeCompletedNodalPolynomial_eq_lagrange]
    exact sub_eq_iff_eq_add.mp hfactorPolynomial
  have htheta : fiveNodeCurrentRecoveryPivot mu x = theta :=
    fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
      hmu hpositive hP hQ hH hfactorPolynomial hrecovery
  have hgapCurrent : alpha ≠ fiveNodeCurrentRecoveryPivot mu x := by
    rw [htheta]
    exact hgap
  obtain ⟨v0, hvsum, hvCurrent⟩ :=
    fiveNodeContinuedCurrentNormal_exists_probabilityDirection_of_cubics_ne
      hmu alpha hpositive hsum hfixed (by
        rw [hPcanonical, hQcanonical]
        exact hPQ)
  let v : FiveNodeProbabilityTangent := ⟨v0, hvsum⟩
  let chart := fiveNodeProbabilityAffineChart x
  let normal := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let R := threeStepWeightReturn mu
  let q := fiveNodeContinuedTransverseQ mu alpha
  let F : (Fin 5 → ℝ) → ℝ := fun z ↦ q (R z) - q z
  let f : FiveNodeProbabilityTangent → ℝ := F ∘ chart
  let normalChart : FiveNodeProbabilityTangent → ℝ := normal ∘ chart
  let quotient : FiveNodeProbabilityTangent → ℝ := fun z ↦ coefficient (u + z)
  have hchartZero : chart 0 = x := by simp [chart]
  have htranslate (z : FiveNodeProbabilityTangent) :
      fiveNodeProbabilityAffineChart w (u + z) = chart z := by
    ext i
    simp [chart, x, fiveNodeProbabilityAffineChart, add_assoc]
  have hdet : (finiteMomentGram 3 mu x).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hpositive
  have henergyPos : 0 < threeStepWeightEnergy mu x := by
    rw [henergy]
    exact hH
  have hnextPositive : ∀ i, 0 < threeStepWeightMap mu x i := fun i ↦
    threeStepWeightMap_pos (hpositive i) (heval i) henergyPos
  have hdetNext : (finiteMomentGram 3 mu (threeStepWeightMap mu x)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hnextPositive
  have henergyNext : threeStepWeightEnergy mu (threeStepWeightMap mu x) ≠ 0 :=
    (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hnextPositive).ne'
  have hreturn : R x = x :=
    fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
      henergyPos.ne' henergyNext hsum hfixed
  have hnormal0 : normal x = 0 := by
    unfold normal fiveNodeContinuedFactorNormalAtCurrentPivot
      fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hnormalSmooth : ContDiffAt ℝ 2 normal x :=
    (contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot alpha
      hdet henergyPos.ne' hdetNext).of_le (by norm_num)
  have hchartSmooth : ContDiffAt ℝ 2 chart 0 := by
    have hconst : ContDiff ℝ ⊤
        (fun _ : FiveNodeProbabilityTangent ↦ x) := contDiff_const
    change ContDiffAt ℝ 2 (fun z : FiveNodeProbabilityTangent ↦ x + z.1) 0
    exact (hconst.add
      (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.contDiff).contDiffAt
        |>.of_le (by norm_num)
  have hnormalChart : ContDiffAt ℝ 2 normalChart 0 := by
    have hout : ContDiffAt ℝ 2 normal (chart 0) := by
      rw [hchartZero]
      exact hnormalSmooth
    exact hout.comp 0 hchartSmooth
  have hnormalChart0 : normalChart 0 = 0 := by
    simpa only [normalChart, Function.comp_apply, hchartZero] using hnormal0
  have hv : fderiv ℝ normalChart 0 v = 1 := by
    have hout : HasFDerivAt normal (fderiv ℝ normal x) (chart 0) := by
      rw [hchartZero]
      exact hnormalSmooth.differentiableAt (by norm_num) |>.hasFDerivAt
    rw [(hout.comp 0 (hasFDerivAt_fiveNodeProbabilityAffineChart x 0)).fderiv]
    exact hvCurrent
  have hRsmooth : ContDiffAt ℝ 2 R x :=
    (contDiffAt_threeStepWeightReturn mu hdet henergyPos.ne'
      hdetNext henergyNext).of_le (by norm_num)
  have hqsmooth : ContDiffAt ℝ 2 q x :=
    (contDiffAt_fiveNodeContinuedTransverseQ hmu hdet henergyPos.ne'
      hdetNext hgapCurrent).of_le (by norm_num)
  have hqRsmooth : ContDiffAt ℝ 2 (q ∘ R) x := by
    have hout : ContDiffAt ℝ 2 q (R x) := by
      rw [hreturn]
      exact hqsmooth
    exact hout.comp x hRsmooth
  have hFsmooth : ContDiffAt ℝ 2 F x := hqRsmooth.sub hqsmooth
  have hfSmooth : ContDiffAt ℝ 2 f 0 := by
    have hout : ContDiffAt ℝ 2 F (chart 0) := by
      rw [hchartZero]
      exact hFsmooth
    exact hout.comp 0 hchartSmooth
  have hf0 : f 0 = 0 := by simp [f, F, hchartZero, hreturn]
  have hFderivZero : fderiv ℝ F x = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    exact fiveNodeContinuedTransverseQ_returnIncrement_fderiv_apply_eq_zero_of_currentNormal_eq_zero
      hmu alpha hpositive hsum heval hnormal0 hgapCurrent
  have hfv : fderiv ℝ f 0 v = 0 := by
    have hout : HasFDerivAt F (fderiv ℝ F x) (chart 0) := by
      rw [hchartZero]
      exact hFsmooth.differentiableAt (by norm_num) |>.hasFDerivAt
    have hcomp := hout.comp 0 (hasFDerivAt_fiveNodeProbabilityAffineChart x 0)
    rw [hFderivZero] at hcomp
    rw [hcomp.fderiv]
    simp
  have hadd : Tendsto (fun z : FiveNodeProbabilityTangent ↦ u + z)
      (nhds 0) (nhds u) := by
    have hc : ContinuousAt (fun z : FiveNodeProbabilityTangent ↦ u + z) 0 := by
      fun_prop
    simpa only [add_zero] using hc.tendsto
  have hquotient : ContinuousAt quotient 0 := by
    change Tendsto quotient (nhds 0) (nhds (quotient 0))
    simpa only [quotient, add_zero, Function.comp_def] using
      hcoefficient.tendsto.comp hadd
  have hfactorTranslated : ∀ᶠ z in nhds 0,
      f z = normalChart z ^ 2 * quotient z := by
    filter_upwards [hadd.eventually hfactor] with z hz
    simpa only [f, F, q, R, normalChart, normal, chart, quotient,
      Function.comp_apply, htranslate z] using hz
  have hvalue := sq_factor_coefficient_at_base hnormalChart hnormalChart0
    hv hfSmooth hf0 hfv hquotient hfactorTranslated
  have hcurvature :=
    fiveNodeContinuedTransverseQ_probabilityChart_hadamardCoefficient_eq_neg_curvature_mul_currentNormalFDeriv_sq_div_absGapCubed
      hmu hpositive hsum hfixed hgapCurrent v
  have hfEq : f = fun z : FiveNodeProbabilityTangent ↦
      fiveNodeContinuedTransverseQ mu alpha
          (threeStepWeightReturn mu (fiveNodeProbabilityAffineChart x z)) -
        fiveNodeContinuedTransverseQ mu alpha (fiveNodeProbabilityAffineChart x z) := rfl
  rw [hfEq, hcurvature] at hvalue
  simp only [quotient, add_zero] at hvalue
  change coefficient u =
    -(fiveNodeMissingRootCurvature (threeStepWeightPolynomial mu x)
        (threeStepWeightPolynomial mu (threeStepWeightMap mu x))
        (fiveNodeCompletedNodalPolynomial mu alpha)
        (threeStepWeightEnergy mu x) (fiveNodeCurrentRecoveryPivot mu x) alpha *
      ((fderiv ℝ normal x) v.1) ^ 2 /
      |alpha - fiveNodeCurrentRecoveryPivot mu x| ^ 3) at hvalue
  rw [hQcanonical, htheta,
    show (fderiv ℝ normal x) v.1 = 1 from hvCurrent] at hvalue
  simpa only [x, hPcanonical, henergy, one_pow, mul_one] using hvalue

end

end ProofProject
