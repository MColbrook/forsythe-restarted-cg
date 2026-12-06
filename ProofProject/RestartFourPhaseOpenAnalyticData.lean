module

public import ProofProject.RestartFourCurrentIntrinsicJointReturn

@[expose] public section


/-!
# Open analytic data for the restart-four phase blocks

The exact fixed-sheet algebra is stated on a regular locus.  This file
collects the finitely many scalar functions whose nonvanishing defines that
locus and proves their joint analyticity at any regular phase point near the
certified root branches.  An explicit successor is used so that no
continuity of polynomial remainder is placed in the trust boundary.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

def restartFourPhaseIncomingEval
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) (i : Fin 6) : ℝ :=
  (generalMonicPolynomial 4 qc.2.2).eval
    (restartFourCoreRoot d qc.1 i)

def restartFourPhaseIncomingRawSum
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : ℝ :=
  ∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
    (generalMonicPolynomial 4 qc.2.2) i

def restartFourPhaseIncomingWeightDet
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : ℝ :=
  (finiteMomentGram 4 (restartFourCoreRoot d qc.1)
    (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)).det

def restartFourPhaseIncomingRawDet
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : ℝ :=
  (finiteMomentGram 4 (restartFourCoreRoot d qc.1)
    (restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2))).det

def restartFourPhasePartnerRawDet
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : ℝ :=
  (finiteMomentGram 4 (restartFourCoreRoot d qc.1)
    (restartFourPhasePartnerRawWeight d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2))).det

def restartFourPhasePartnerEval
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) (i : Fin 6) : ℝ :=
  (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
    (generalMonicPolynomial 4 qc.2.2)).eval
      (restartFourCoreRoot d qc.1 i)

/-- The explicit linear remainder coefficient.  On the phase moment locus
it is the intrinsic factor coordinate `C`. -/
def restartFourPhaseExplicitFactorC
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : ℝ :=
  restartFourPhaseExplicitC d qc.1 qc.2.1
    (generalMonicPolynomial 4 qc.2.2)
    (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2))

/-- Algebraic successor obtained from the explicit linear remainder. -/
def restartFourPhaseExplicitSuccessorState
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) :
    RestartFourPhaseCoefficientState :=
  let A := generalMonicPolynomial 4 qc.2.2
  let B := restartFourPhasePartnerPolynomial d qc.1 qc.2.1 A
  let R := restartFourPhaseExplicitRemainder d qc.1 qc.2.1 A B
  (-R.coeff 0 / restartFourPhaseExplicitFactorC d qc,
    fun j : Fin 4 ↦ B.coeff (j : ℕ))

def restartFourPhaseExplicitSuccessorJoint
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) :
    RestartFourParameterCoefficientState :=
  (qc.1, restartFourPhaseExplicitSuccessorState d qc)

def restartFourPhaseIncomingEnergy
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : ℝ :=
  canonicalMonicEnergy 4 (restartFourCoreRoot d qc.1)
    (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)

def restartFourPhaseIncomingZeroEval
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : ℝ :=
  (canonicalMonicPolynomial 4 (restartFourCoreRoot d qc.1)
    (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)).eval 0

/-- Analytic functions controlling one open regular phase block. -/
structure RestartFourPhaseOpenAnalyticData
    (d : RestartFourAlgebraicData)
    (p : RestartFourParameterCoefficientState) : Prop where
  incomingEval : ∀ i : Fin 6,
    AnalyticAt ℝ (fun qc ↦ restartFourPhaseIncomingEval d qc i) p
  incomingRawSum :
    AnalyticAt ℝ (restartFourPhaseIncomingRawSum d) p
  incomingWeightDet :
    AnalyticAt ℝ (restartFourPhaseIncomingWeightDet d) p
  incomingRawDet :
    AnalyticAt ℝ (restartFourPhaseIncomingRawDet d) p
  partnerRawDet :
    AnalyticAt ℝ (restartFourPhasePartnerRawDet d) p
  partnerEval : ∀ i : Fin 6,
    AnalyticAt ℝ (fun qc ↦ restartFourPhasePartnerEval d qc i) p
  explicitFactorC :
    AnalyticAt ℝ (restartFourPhaseExplicitFactorC d) p
  explicitSuccessorJoint :
    AnalyticAt ℝ (restartFourPhaseExplicitSuccessorJoint d) p
  incomingEnergy :
    AnalyticAt ℝ (restartFourPhaseIncomingEnergy d) p
  incomingZeroEval :
    AnalyticAt ℝ (restartFourPhaseIncomingZeroEval d) p

/-- Analytic data through normalization of the incoming coefficient
weight. -/
structure RestartFourPhaseRawCoordinateAnalyticData
    (d : RestartFourAlgebraicData)
    (p : RestartFourParameterCoefficientState) : Prop where
  incomingEval : ∀ i : Fin 6,
    AnalyticAt ℝ (fun qc ↦ restartFourPhaseIncomingEval d qc i) p
  raw : ∀ i : Fin 6, AnalyticAt ℝ
    (fun qc ↦ restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2) i) p
  rawSum : AnalyticAt ℝ (restartFourPhaseIncomingRawSum d) p
  weight : ∀ i : Fin 6, AnalyticAt ℝ
    (fun qc ↦ restartFourPhaseCoefficientChartToWeight d qc.1 qc.2 i) p

set_option maxHeartbeats 5000000 in
theorem restartFourPhaseRawCoordinateAnalyticData_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2) :
    RestartFourPhaseRawCoordinateAnalyticData d p := by
  let A : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ generalMonicPolynomial 4 qc.2.2
  let raw : RestartFourParameterCoefficientState → Fin 6 → ℝ :=
    fun qc ↦ restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1 (A qc)
  let weight : RestartFourParameterCoefficientState → Fin 6 → ℝ :=
    fun qc ↦ restartFourPhaseCoefficientChartToWeight d qc.1 qc.2
  have ha : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦ qc.2.1) p := by
    change AnalyticAt ℝ (Prod.fst ∘ Prod.snd) p
    exact analyticAt_fst.comp analyticAt_snd
  have hc (j : Fin 4) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦ qc.2.2 j) p := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ Prod.snd) p
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hAeval (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ (A qc).eval (restartFourCoreRoot d qc.1 i)) p := by
    simp only [A, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply ((hroot i).pow 4).add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hc j).mul ((hroot i).pow (j : ℕ))
  have hdeltaEval (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ (restartFourDelta d qc.1).derivative.eval
        (restartFourCoreRoot d qc.1 i)) p := by
    rw [show (fun qc : RestartFourParameterCoefficientState ↦
        (restartFourDelta d qc.1).derivative.eval
          (restartFourCoreRoot d qc.1 i)) =
      fun qc ↦ ∏ j ∈ (Finset.univ.erase i),
        (restartFourCoreRoot d qc.1 i -
          restartFourCoreRoot d qc.1 j) by
      funext qc
      simpa only [restartFourDelta, Lagrange.nodal, eval_prod,
        eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
          (v := restartFourCoreRoot d qc.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _hj
    exact (hroot i).sub (hroot j)
  have hraw (i : Fin 6) : AnalyticAt ℝ (fun qc ↦ raw qc i) p := by
    have hden :
        (A p).eval (restartFourCoreRoot d p.1 i) *
          (restartFourDelta d p.1).derivative.eval
            (restartFourCoreRoot d p.1 i) ≠ 0 :=
      mul_ne_zero (hstep.incoming_eval_ne i)
        (restartFourDelta_derivative_coreRoot_ne_zero
          hstep.core_injective i)
    change AnalyticAt ℝ
      (fun qc ↦ (restartFourCoreRoot d qc.1 i - qc.2.1) /
        ((A qc).eval (restartFourCoreRoot d qc.1 i) *
          (restartFourDelta d qc.1).derivative.eval
            (restartFourCoreRoot d qc.1 i))) p
    exact ((hroot i).sub ha).div
      ((hAeval i).mul (hdeltaEval i)) hden
  have hrawSum : AnalyticAt ℝ
      (fun qc ↦ ∑ i : Fin 6, raw qc i) p :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hraw i
  have hnormalizer : AnalyticAt ℝ
      (fun qc ↦ (∑ i : Fin 6, raw qc i)⁻¹) p :=
    hrawSum.inv hstep.incoming_raw_sum_ne
  have hmul {f g : RestartFourParameterCoefficientState → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x * g x) p := by
    apply (hf.mul hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hweight (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ weight qc i) p := by
    change AnalyticAt ℝ
      (fun qc ↦ (∑ j : Fin 6, raw qc j)⁻¹ * raw qc i) p
    exact hmul hnormalizer (hraw i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simpa [restartFourPhaseIncomingEval, A] using hAeval i
  · intro i
    simpa [raw, A] using hraw i
  · change AnalyticAt ℝ
      (fun qc ↦ ∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2) i) p
    simpa [raw, A] using hrawSum
  · intro i
    simpa [weight] using hweight i

end

end ProofProject
