module

public import ProofProject.RestartFourIntrinsicExactReturn
public import ProofProject.RestartFourAffineJointAnalyticity

@[expose] public section


/-!
# Joint parameter/coefficient analyticity of affine nodal identity

This is the parameter-dependent forward core chart. The only denominators
are the incoming quartic evaluation, the nodal derivative, and the single
normalizing sum; each is checked at the certified fixed-sheet point.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "RestartFourParameterCoefficient" =>
  (ℝ × RestartFourPhaseCoefficientState)

/-- The coefficient-to-core-weight formula varies jointly
analytically with the spectral parameter and coefficient state. -/
theorem restartFourPhaseCoefficientChartToWeight_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)
      (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  let p : RestartFourParameterCoefficient := (q₀, c₀)
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  rcases (hd.2.2.2.2.2.1 q₀ hq₀) with
    ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hminus.1.comp hcoreIndex).injective
  have hq : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ qc.1) p := analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ qc.2.1) p := by
    change AnalyticAt ℝ (Prod.fst ∘ Prod.snd) p
    exact analyticAt_fst.comp analyticAt_snd
  have hc (j : Fin 4) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ qc.2.2 j) p := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ Prod.snd) p
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourCoreRoot d qc.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCoreRoot d q i) ∘
        fun qc : RestartFourParameterCoefficient ↦ qc.1) p
    exact (restartFourCoreRoot_analyticAt_of_certificate hd i).comp
      (f := fun qc : RestartFourParameterCoefficient ↦ qc.1) hq
  have hpolyEval (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (generalMonicPolynomial 4 qc.2.2).eval
          (restartFourCoreRoot d qc.1 i)) p := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply ((hroot i).pow 4).add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hc j).mul ((hroot i).pow (j : ℕ))
  have hdelta (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (restartFourDelta d qc.1).derivative.eval
          (restartFourCoreRoot d qc.1 i)) p := by
    rw [show (fun qc : RestartFourParameterCoefficient ↦
        (restartFourDelta d qc.1).derivative.eval
          (restartFourCoreRoot d qc.1 i)) =
      fun qc ↦ ∏ j ∈ (Finset.univ.erase i),
        (restartFourCoreRoot d qc.1 i -
          restartFourCoreRoot d qc.1 j) by
      funext qc
      simpa only [restartFourDelta, Lagrange.nodal,
        eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
          (v := restartFourCoreRoot d qc.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _hj
    exact (hroot i).sub (hroot j)
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hdeltaNe (i : Fin 6) :
      (restartFourDelta d q₀).derivative.eval
          (restartFourCoreRoot d q₀ i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hdenNe (i : Fin 6) :
      (generalMonicPolynomial 4 p.2.2).eval
          (restartFourCoreRoot d p.1 i) *
        (restartFourDelta d p.1).derivative.eval
          (restartFourCoreRoot d p.1 i) ≠ 0 := by
    dsimp only [p, c₀, q₀]
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact mul_ne_zero (hPeval i) (hdeltaNe i)
  have hraw (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2) i) p := by
    unfold restartFourPhaseCoefficientRawWeight
    exact ((hroot i).sub ha).div
      ((hpolyEval i).mul (hdelta i)) (hdenNe i)
  have hnormalizerEq :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor hcore).1
  have hrawSumNeP :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ a₀ restartFourP i) ≠ 0 := by
    intro hz
    rw [restartFourPhaseCoefficientNormalizer, hz, inv_zero] at hnormalizerEq
    exact hC hnormalizerEq.symm
  have hrawSumNe :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d p.1 p.2.1
          (generalMonicPolynomial 4 p.2.2) i) ≠ 0 := by
    dsimp only [p, c₀]
    rw [restartFourPhaseCoefficientBase_polynomial]
    change (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q₀ a₀ restartFourP i) ≠ 0
    exact hrawSumNeP
  have hsum : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        ∑ i : Fin 6,
          restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
            (generalMonicPolynomial 4 qc.2.2) i) p :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hraw i
  have hnormalizer : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseCoefficientNormalizer d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2)) p := by
    unfold restartFourPhaseCoefficientNormalizer
    exact hsum.inv hrawSumNe
  have hmul {f g : RestartFourParameterCoefficient → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun qc ↦ f qc * g qc) p := by
    apply (hf.mul hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℝ
    (fun qc : RestartFourParameterCoefficient ↦
      restartFourPhaseCoefficientNormalizer d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2) *
        restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2) i) p
  exact hmul hnormalizer (hraw i)

end

end ProofProject
