module

public import ProofProject.TwoRestartPhaseWeightStep
public import ProofProject.TwoRestartGeneralPhaseAnalyticity
public import ProofProject.TwoRestartFactorCoordinateJacobian

@[expose] public section


/-!
# Pure-normal factor jet at a fixed sheet

This is the differential form of linearized factor identity at the moving `P,Q` fixed sheet.
It is stated at arbitrary regular `q,a`, so it can later be restricted
uniformly to the displaced parameter collar selected by the periodic orbit.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- The factor-coordinate tangent with only intrinsic normal coordinate
`U` nonzero. -/
def twoRestartPureNormalFactorDirection {r : ℕ} (u : ℝ) :
    TwoRestartPhaseFactorState r :=
  (0, fun j ↦ if j.1 = 0 then u else 0)

@[simp] theorem twoRestartPureNormalFactorDirection_fst
    {r : ℕ} (u : ℝ) :
    (twoRestartPureNormalFactorDirection (r := r) u).1 = 0 := rfl

set_option maxHeartbeats 6000000 in
/-- At an arbitrary regular phase, a coefficient tangent which maps to pure
intrinsic normal direction satisfies the differentiated factor identity. -/
theorem twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (c₀ : TwoRestartPhaseCoefficientState r)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0)
    (u : ℝ)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      c₀) v =
        twoRestartPureNormalFactorDirection u) :
    v.1 = 0 ∧ ∀ t : ℝ,
      (t - c₀.1) *
          ((twoRestartLowerVariationPolynomial v.2).eval t *
              (twoRestartPhasePartnerPolynomial source q c₀.1
                (generalMonicPolynomial r c₀.2)).eval t +
            (generalMonicPolynomial r c₀.2).eval t *
              (twoRestartLowerVariationPolynomial
                ((fderiv ℝ
                  (twoRestartPhasePartnerLowerCoefficients source q)
                    c₀) v)
                ).eval t) =
        (scalarHopfDelta source.germ.coreRoot q).eval t * u -
          (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u := by
  let phi := twoRestartPhaseCoordinateMap source q
  let target := twoRestartPureNormalFactorDirection (r := r) u
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let bcoeff := twoRestartPhasePartnerLowerCoefficients source q
  let db : Fin r → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := twoRestartLowerVariationPolynomial v.2
  let qJet := twoRestartLowerVariationPolynomial db
  have hline0 : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphi : AnalyticAt ℝ phi c₀ := by
    simpa only [phi] using
      twoRestartPhaseCoordinateMap_analyticAt_of_regular
        source hq c₀ hAeval hdet
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c₀) v) 0 :=
    hphi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) target 0 := by
    simpa only [phi, target] using hv ▸ hphiLineRaw
  have houtputRoot :=
    (hasFDerivAt_fst (p := phi (line 0))).comp_hasDerivAt 0 hphiLine
  have hrootFun :
      (Prod.fst ∘ fun s ↦ phi (line s)) = Prod.fst ∘ line := by
    funext s
    rfl
  rw [hrootFun] at houtputRoot
  have hinputRoot :=
    (hasFDerivAt_fst (p := line 0)).comp_hasDerivAt 0 hline
  have hva : v.1 = 0 := by
    have ht := hinputRoot.unique houtputRoot
    simpa [target, twoRestartPureNormalFactorDirection] using ht
  refine ⟨hva, ?_⟩
  intro t
  have hrootLine (s : ℝ) : (line s).1 = c₀.1 := by
    simp [line, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa only [bcoeff] using
      twoRestartPhasePartnerLowerCoefficients_analyticAt_of_regular
        source hq c₀ hAeval hdet
  have hbLineRaw :=
    hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s)) db 0 := by
    change HasDerivAt (bcoeff ∘ line) db 0
    simpa only [db] using hbLineRaw
  have hA0 : generalMonicPolynomial r (line 0).2 =
      generalMonicPolynomial r c₀.2 := by rw [hline0]
  have hB0 : generalMonicPolynomial r (bcoeff (line 0)) =
      twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2) := by
    rw [hline0]
    rw [← twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]
  have hlocal :=
    eventually_twoRestartPhaseFactorCoordinateReconstruction_coordinateMap_of_regular
      source hq c₀ hAeval hdet
  have hlocalLine : ∀ᶠ s in nhds (0 : ℝ),
      twoRestartPhaseFactorCoordinateReconstruction
          source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q)
          (phi (line s)) =
        twoRestartPhaseFactorProduct (line s).1
          (generalMonicPolynomial r (line s).2)
          (generalMonicPolynomial r (bcoeff (line s))) := by
    have ht : Tendsto line (nhds 0) (nhds c₀) := by
      simpa only [hline0] using hline.continuousAt.tendsto
    have hevent := ht.eventually hlocal
    filter_upwards [hevent] with s hs
    simpa [phi, twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial,
      bcoeff] using hs
  let recEval : TwoRestartPhaseFactorState r → ℝ := fun y ↦
    (twoRestartPhaseFactorCoordinateReconstruction
      source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q) y).eval t
  have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
    (twoRestartPhaseFactorCoordinateReconstruction_eval_analyticAt
      source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q) t
        (phi c₀)).differentiableAt
  have hrecActualRaw : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s))
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hphiLine (by rw [hline0])
  let targetLine : ℝ → TwoRestartPhaseFactorState r :=
    fun s ↦ phi c₀ + s • target
  have htargetLine : HasDerivAt targetLine target 0 := by
    simpa [targetLine] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const target).const_add (phi c₀)
  have htargetZero : targetLine 0 = phi c₀ := by simp [targetLine]
  have hrecTargetRaw : HasDerivAt (recEval ∘ targetLine)
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 htargetLine htargetZero.symm
  let slope := (scalarHopfDelta source.germ.coreRoot q).eval t * u -
    (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u
  have hphiFst : (phi c₀).1 = c₀.1 := rfl
  have htargetH (s : ℝ) :
      twoRestartPhaseFactorStateH source.restart_ge_two
          (phi c₀ + s • target) =
        twoRestartPhaseFactorStateH source.restart_ge_two (phi c₀) := by
    unfold twoRestartPhaseFactorStateH
    apply congrArg (generalMonicPolynomial (r - 2))
    funext j
    simp [target, twoRestartPureNormalFactorDirection]
  have htargetFun : (recEval ∘ targetLine) =
      fun s ↦ recEval (phi c₀) + s * slope := by
    funext s
    simp only [Function.comp_apply, targetLine, recEval]
    unfold twoRestartPhaseFactorCoordinateReconstruction
    dsimp only
    rw [show twoRestartPhaseFactorStateH source.restart_ge_two
        (phi c₀ + s • target) =
          twoRestartPhaseFactorStateH source.restart_ge_two (phi c₀) by
      exact htargetH s]
    simp [slope, target, twoRestartPureNormalFactorDirection]
    rw [hphiFst]
    ring
  have hrecTargetExplicit : HasDerivAt (recEval ∘ targetLine) slope 0 := by
    rw [htargetFun]
    simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const slope
      |>.const_add (recEval (phi c₀))
  have hrecActual : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s)) slope 0 :=
    hrecActualRaw.congr_deriv (hrecTargetRaw.unique hrecTargetExplicit)
  have hfactorActual : HasDerivAt
      (fun s ↦
        (twoRestartPhaseFactorProduct (line s).1
          (generalMonicPolynomial r (line s).2)
          (generalMonicPolynomial r (bcoeff (line s)))).eval t)
      slope 0 := by
    apply hrecActual.congr_of_eventuallyEq
    filter_upwards [hlocalLine] with s hs
    exact (congrArg (fun P : ℝ[X] ↦ P.eval t) hs).symm
  have hAi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
    hcoeffLine (t := t)
  have hBi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
    hbLine (t := t)
  have hAB := hAi.mul hBi
  rw [hA0, hB0] at hAB
  have hroot : HasDerivAt (fun _ : ℝ ↦ t - c₀.1) 0 0 :=
    hasDerivAt_const 0 _
  have hdirect := hroot.mul hAB
  have hdirect' : HasDerivAt
      (fun s ↦
        (twoRestartPhaseFactorProduct (line s).1
          (generalMonicPolynomial r (line s).2)
          (generalMonicPolynomial r (bcoeff (line s)))).eval t)
      ((t - c₀.1) *
        (pJet.eval t *
            (twoRestartPhasePartnerPolynomial source q c₀.1
              (generalMonicPolynomial r c₀.2)).eval t +
          (generalMonicPolynomial r c₀.2).eval t * qJet.eval t)) 0 := by
    rw [show (fun s ↦
        (twoRestartPhaseFactorProduct (line s).1
          (generalMonicPolynomial r (line s).2)
          (generalMonicPolynomial r (bcoeff (line s)))).eval t) =
      (fun _ : ℝ ↦ t - c₀.1) *
        ((fun s ↦ (generalMonicPolynomial r (line s).2).eval t) *
          fun s ↦ (generalMonicPolynomial r (bcoeff (line s))).eval t) by
      funext s
      simp only [twoRestartPhaseFactorProduct, eval_mul, eval_sub,
        eval_X, eval_C, hrootLine]
      simp only [Pi.mul_apply]
      ring]
    simpa only [zero_mul, zero_add, pJet, qJet, db] using hdirect
  have hu := hdirect'.unique hfactorActual
  simpa only [pJet, qJet, db, slope] using hu

/-- The arbitrary regular-phase factor identity is equivalently the exact
coprime split of the pure-normal quotient. -/
theorem twoRestartPhaseCoordinateMap_fderiv_pureNormal_split_general
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (c₀ : TwoRestartPhaseCoefficientState r)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0)
    (u : ℝ)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q) c₀) v =
      twoRestartPureNormalFactorDirection u) :
    v.1 = 0 ∧
      twoRestartPhasePartnerPolynomial source q c₀.1
            (generalMonicPolynomial r c₀.2) *
          twoRestartLowerVariationPolynomial v.2 +
        generalMonicPolynomial r c₀.2 *
          twoRestartLowerVariationPolynomial
            ((fderiv ℝ
              (twoRestartPhasePartnerLowerCoefficients source q) c₀) v) =
        twoRestartPureNormalQuotient
          (scalarHopfDelta source.germ.coreRoot q) c₀.1 u := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let A := generalMonicPolynomial r c₀.2
  let B := twoRestartPhasePartnerPolynomial source q c₀.1 A
  let pJet := twoRestartLowerVariationPolynomial v.2
  let qJet := twoRestartLowerVariationPolynomial
    ((fderiv ℝ
      (twoRestartPhasePartnerLowerCoefficients source q) c₀) v)
  have hfactor :=
    twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      source hq c₀ hAeval hdet u hv
  have hproductJet :
      (X - C c₀.1) * (pJet * B + A * qJet) =
        C u * Delta -
          C (twoRestartPureNormalRemainder Delta c₀.1 u) := by
    apply Polynomial.funext
    intro t
    calc
      ((X - C c₀.1) * (pJet * B + A * qJet)).eval t =
          (t - c₀.1) *
            (pJet.eval t * B.eval t + A.eval t * qJet.eval t) := by
        simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C]
      _ = Delta.eval t * u - Delta.eval c₀.1 * u := by
        simpa only [pJet, qJet, Delta, A, B] using hfactor.2 t
      _ = (C u * Delta -
          C (twoRestartPureNormalRemainder Delta c₀.1 u)).eval t := by
        simp only [eval_sub, eval_mul, eval_C,
          twoRestartPureNormalRemainder]
        ring
  have hmul :
      (X - C c₀.1) * (pJet * B + A * qJet) =
        (X - C c₀.1) *
          twoRestartPureNormalQuotient Delta c₀.1 u := by
    rw [hproductJet,
      twoRestartPureNormal_division_identity Delta c₀.1 u]
    ring
  have hcancel := mul_left_cancel₀ (monic_X_sub_C c₀.1).ne_zero hmul
  refine ⟨hfactor.1, ?_⟩
  simpa only [pJet, qJet, Delta, A, B, mul_comm] using hcancel

/-- The incoming and canonical-partner polynomial tangents of a pure
intrinsic normal direction are the exact coprime split. -/
theorem twoRestartPhaseCoordinateMap_fderiv_pureNormal_split_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a u : ℝ)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a)) v =
        twoRestartPureNormalFactorDirection u) :
    v.1 = 0 ∧
      source.Q q * twoRestartLowerVariationPolynomial v.2 +
          source.P q * twoRestartLowerVariationPolynomial
            ((fderiv ℝ
              (twoRestartPhasePartnerLowerCoefficients source q)
                (twoRestartPhaseCoefficientBase source q a)) v) =
        twoRestartPureNormalQuotient
          (scalarHopfDelta source.germ.coreRoot q) a u := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let pJet := twoRestartLowerVariationPolynomial v.2
  let qJet := twoRestartLowerVariationPolynomial
    ((fderiv ℝ
      (twoRestartPhasePartnerLowerCoefficients source q)
        (twoRestartPhaseCoefficientBase source q a)) v)
  let c₀ := twoRestartPhaseCoefficientBase source q a
  have hc₀fst : c₀.1 = a := rfl
  have hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval
        (source.germ.coreRoot q i) ≠ 0 := by
    intro i
    rw [show generalMonicPolynomial r c₀.2 = source.P q by
      exact twoRestartPhaseCoefficientBase_incoming source hq a]
    exact source.core_P_eval_ne_zero hq i
  have hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0 := by
    rw [hc₀fst, show generalMonicPolynomial r c₀.2 = source.P q by
      exact twoRestartPhaseCoefficientBase_incoming source hq a]
    rw [twoRestartPhasePartnerRawWeight_P_eq_phaseQ source hq a]
    exact hdetQ
  have hfactorGeneral :=
    twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      source hq c₀ hAeval hdet u hv
  have hfactor : v.1 = 0 ∧ ∀ t : ℝ,
      (t - a) *
          ((twoRestartLowerVariationPolynomial v.2).eval t *
              (source.Q q).eval t +
            (source.P q).eval t *
              (twoRestartLowerVariationPolynomial
                ((fderiv ℝ
                  (twoRestartPhasePartnerLowerCoefficients source q)
                    c₀) v)).eval t) =
        (scalarHopfDelta source.germ.coreRoot q).eval t * u -
          (scalarHopfDelta source.germ.coreRoot q).eval a * u := by
    have hA : generalMonicPolynomial r c₀.2 = source.P q :=
      twoRestartPhaseCoefficientBase_incoming source hq a
    rw [hc₀fst, hA] at hfactorGeneral
    rw [twoRestartPhasePartnerPolynomial_P_eq_Q
      source hq a hdetQ] at hfactorGeneral
    exact hfactorGeneral
  have hproductJet :
      (X - C a) * (pJet * source.Q q + source.P q * qJet) =
        C u * Delta -
          C (twoRestartPureNormalRemainder Delta a u) := by
    apply Polynomial.funext
    intro t
    calc
      ((X - C a) * (pJet * source.Q q + source.P q * qJet)).eval t =
          (t - a) *
            (pJet.eval t * (source.Q q).eval t +
              (source.P q).eval t * qJet.eval t) := by
        simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C]
      _ = Delta.eval t * u - Delta.eval a * u := by
        simpa only [pJet, qJet, Delta] using hfactor.2 t
      _ = (C u * Delta -
          C (twoRestartPureNormalRemainder Delta a u)).eval t := by
        simp only [eval_sub, eval_mul, eval_C,
          twoRestartPureNormalRemainder]
        ring
  have hmul :
      (X - C a) * (pJet * source.Q q + source.P q * qJet) =
        (X - C a) * twoRestartPureNormalQuotient Delta a u := by
    rw [hproductJet,
      twoRestartPureNormal_division_identity Delta a u]
    ring
  have hcancel := mul_left_cancel₀ (monic_X_sub_C a).ne_zero hmul
  refine ⟨hfactor.1, ?_⟩
  simpa only [pJet, qJet, Delta, mul_comm] using hcancel

end

end ProofProject
