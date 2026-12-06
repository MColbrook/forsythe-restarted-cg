module

public import ProofProject.RestartFourCurrentParametricJointRemainders
public import ProofProject.AnalyticHadamardJetDivisionExtensions

@[expose] public section


/-!
# Analytic weighted division for the physical defects

The scale `t` assigns weight one to the four core displacements and weight
two to the two physical external masses. The recovery defect is divided by
`t²`, while each normal/tangent defect is divided by `t³`. The quotients are
jointly analytic in the parameter offset and the unscaled state variables.
This is the derivative-strengthening of the pointwise weighted-order
statements.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Set

local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)
local notation "RestartFourScaleParameter" =>
  ((ℝ × ℝ) × RestartFourWeightedDisplacement)

set_option maxHeartbeats 5000000

/-- Translate a parameter offset back to the moving `(q,a)` coordinates. -/
def restartFourCurrentQAFromOffset (d : RestartFourAlgebraicData)
    (p : RestartFourScaleParameter) : ℝ × ℝ :=
  (d.qStar, d.alpha d.qStar) + p.1

/-- The physical weighted substitution `(x,e) ↦ (t x,t² e)`, with the
moving parameter translated from the certified base. -/
def restartFourCurrentPhysicalWeightedScaleInput
    (d : RestartFourAlgebraicData)
    (pt : RestartFourScaleParameter × ℝ) :
    (ℝ × ℝ) × RestartFourWeightedDisplacement :=
  (restartFourCurrentQAFromOffset d pt.1,
    (pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2))

/-- Recovery defect after the joint weighted substitution. -/
def restartFourCurrentPhysicalScaledRemainderA
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (pt : RestartFourScaleParameter × ℝ) : ℝ :=
  restartFourCurrentPhysicalRemainderA d hd
    (restartFourCurrentPhysicalWeightedScaleInput d pt).1
    (restartFourCurrentPhysicalWeightedScaleInput d pt).2

/-- Four-vector normal/tangent defect after the joint weighted
substitution. -/
def restartFourCurrentPhysicalScaledRemainderCore
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (pt : RestartFourScaleParameter × ℝ) : Fin 4 → ℝ :=
  restartFourCurrentPhysicalRemainderCore d hd
    (restartFourCurrentPhysicalWeightedScaleInput d pt).1
    (restartFourCurrentPhysicalWeightedScaleInput d pt).2

private theorem restartFourCurrentQAFromOffset_tendsto
    (d : RestartFourAlgebraicData) :
    Tendsto (restartFourCurrentQAFromOffset d)
      (nhds (0 : RestartFourScaleParameter))
      (nhds (d.qStar, d.alpha d.qStar)) := by
  have h : ContinuousAt (restartFourCurrentQAFromOffset d) 0 := by
    unfold restartFourCurrentQAFromOffset
    fun_prop
  simpa [restartFourCurrentQAFromOffset] using h.tendsto

private theorem restartFourCurrentPhysicalWeightedScaleInput_analyticAt
    (d : RestartFourAlgebraicData) :
    AnalyticAt ℝ (restartFourCurrentPhysicalWeightedScaleInput d)
      (0 : RestartFourScaleParameter × ℝ) := by
  let p : RestartFourScaleParameter × ℝ := 0
  have hqa : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        (d.qStar, d.alpha d.qStar) + pt.1.1) p := by
    exact analyticAt_const.add (analyticAt_fst.comp analyticAt_fst)
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦ pt.2 * pt.1.2.1 j) p := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact analyticAt_snd.mul
      ((proj.analyticAt _).comp (analyticAt_fst.comp
        (analyticAt_snd.comp analyticAt_fst)))
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        pt.2 ^ 2 * pt.1.2.2 g) p := by
    let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (analyticAt_snd.pow 2).mul
      ((proj.analyticAt _).comp (analyticAt_snd.comp
        (analyticAt_snd.comp analyticAt_fst)))
  have hweighted : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        ((pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2) :
          RestartFourWeightedDisplacement)) p := by
    apply AnalyticAt.prod
    · apply AnalyticAt.pi
      intro j
      simpa [Pi.smul_apply, smul_eq_mul] using hx j
    · apply AnalyticAt.pi
      intro g
      simpa [Pi.smul_apply, smul_eq_mul] using he g
  change AnalyticAt ℝ
    (fun pt : RestartFourScaleParameter × ℝ ↦
      ((d.qStar, d.alpha d.qStar) + pt.1.1,
        (pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2))) p
  simpa [p, restartFourCurrentPhysicalWeightedScaleInput,
    restartFourCurrentQAFromOffset] using hqa.prod hweighted

@[simp] theorem restartFourCurrentPhysicalWeightedScaleInput_zero
    (d : RestartFourAlgebraicData) :
    restartFourCurrentPhysicalWeightedScaleInput d 0 =
      ((d.qStar, d.alpha d.qStar), 0) := by
  simp [restartFourCurrentPhysicalWeightedScaleInput,
    restartFourCurrentQAFromOffset]

theorem restartFourCurrentPhysicalScaledRemainders_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentPhysicalScaledRemainderA d hd) 0 ∧
      AnalyticAt ℝ (restartFourCurrentPhysicalScaledRemainderCore d hd) 0 := by
  obtain ⟨hA, hcore⟩ :=
    restartFourCurrentPhysicalRemainders_joint_analyticAt hd
  have hscale := restartFourCurrentPhysicalWeightedScaleInput_analyticAt d
  constructor
  · exact hA.comp_of_eq hscale
      (restartFourCurrentPhysicalWeightedScaleInput_zero d)
  · exact hcore.comp_of_eq hscale
      (restartFourCurrentPhysicalWeightedScaleInput_zero d)

private theorem weightedPhysicalCurve_hasDerivAt
    (x : RestartFourCoreDisplacement)
    (e : RestartFourExternalDisplacement) :
    HasDerivAt
      (fun t : ℝ ↦ ((t • x, t ^ 2 • e) :
        RestartFourWeightedDisplacement))
      (x, 0) 0 := by
  have hx : HasDerivAt (fun t : ℝ ↦ t • x) x 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (0 : ℝ) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have he : HasDerivAt (fun t : ℝ ↦ t ^ 2 • e)
      (0 : RestartFourExternalDisplacement) 0 := by
    simpa using ht2.smul_const e
  exact hx.prodMk he

private theorem restartFourCurrentPhysicalScaledRemainderA_face
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ p in nhds (0 : RestartFourScaleParameter),
      restartFourCurrentPhysicalScaledRemainderA d hd (p, 0) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto d
  have hzero :=
    restartFourCurrentPhysicalRemainderA_eventually_zero_coreFderiv
      hd halphaInterior
  filter_upwards [hqa.eventually hzero] with p hp
  change restartFourCurrentPhysicalRemainderA d hd
      (restartFourCurrentQAFromOffset d p)
      ((0 : ℝ) • p.2.1, (0 : ℝ) ^ 2 • p.2.2) = 0
  have hz : (((0 : RestartFourCoreDisplacement),
      (0 : RestartFourExternalDisplacement)) :
        RestartFourWeightedDisplacement) = 0 := by
    ext <;> simp
  rw [zero_smul, zero_pow (by decide), zero_smul, hz]
  exact hp.1

private theorem restartFourCurrentPhysicalScaledRemainderCore_face
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ p in nhds (0 : RestartFourScaleParameter),
      restartFourCurrentPhysicalScaledRemainderCore d hd (p, 0) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto d
  have horder := restartFourCurrentPhysicalRemainders_weightedOrders_eventually
    hd halphaInterior
  filter_upwards [hqa.eventually horder] with p hp
  have hO := (hp (0 : RestartFourCoreDisplacement)
    (0 : RestartFourExternalDisplacement)).2
  have hz : restartFourCurrentPhysicalRemainderCore d hd
      (restartFourCurrentQAFromOffset d p)
        ((0 : RestartFourCoreDisplacement),
          (0 : RestartFourExternalDisplacement)) = 0 := by
    have := hO.eq_zero_imp.self_of_nhds
    simpa using this (by norm_num)
  convert hz using 1 <;>
    simp [restartFourCurrentPhysicalScaledRemainderCore,
      restartFourCurrentPhysicalWeightedScaleInput]

private theorem restartFourCurrentPhysicalScaledRemainderA_fderiv_last
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ p in nhds (0 : RestartFourScaleParameter),
      fderiv ℝ (restartFourCurrentPhysicalScaledRemainderA d hd)
        (p, 0) (0, 1) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto d
  have hA := restartFourCurrentPhysicalRemainderA_eventually_zero_coreFderiv
    hd halphaInterior
  have hsmooth := restartFourCurrentPhysicalRemainders_eventually_analyticAt hd
  have hscaledAnalytic :=
    (restartFourCurrentPhysicalScaledRemainders_analyticAt hd).1
  let insert : RestartFourScaleParameter → RestartFourScaleParameter × ℝ :=
    fun p ↦ (p, 0)
  have hinsert : Tendsto insert (nhds 0) (nhds 0) := by
    change ContinuousAt insert 0
    dsimp only [insert]
    fun_prop
  filter_upwards [hqa.eventually hA, hqa.eventually hsmooth,
      hinsert.eventually hscaledAnalytic.eventually_analyticAt]
      with p hp hs hg
  let qa := restartFourCurrentQAFromOffset d p
  let x := p.2.1
  let e := p.2.2
  let curve : ℝ → RestartFourWeightedDisplacement :=
    fun t ↦ (t • x, t ^ 2 • e)
  have hcurve : HasDerivAt curve (x, 0) 0 := by
    simpa only [curve] using weightedPhysicalCurve_hasDerivAt x e
  have hcurveZero : curve 0 =
      (0 : RestartFourWeightedDisplacement) := by
    ext <;> simp [curve]
  have hcomp : HasDerivAt
      (fun t ↦ restartFourCurrentPhysicalRemainderA d hd qa (curve t)) 0 0 := by
    have h := hs.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurveZero.symm
    rw [hp.2 x] at h
    exact h
  have hslice :
      deriv (fun t ↦ restartFourCurrentPhysicalScaledRemainderA d hd (p, t)) 0 =
        0 := by
    exact hcomp.deriv
  calc
    fderiv ℝ (restartFourCurrentPhysicalScaledRemainderA d hd)
        (p, 0) (0, 1) =
        deriv (fun t ↦
          restartFourCurrentPhysicalScaledRemainderA d hd (p, t)) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hg
    _ = 0 := hslice

private theorem restartFourCurrentPhysicalScaledRemainderCore_fderiv_last
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ p in nhds (0 : RestartFourScaleParameter),
      ∀ i : Fin 4,
        fderiv ℝ (fun pt ↦
          restartFourCurrentPhysicalScaledRemainderCore d hd pt i)
          (p, 0) (0, 1) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto d
  have hfirst := restartFourCurrentPhysicalRemainderCore_eventually_fderiv_zero
    hd halphaInterior
  have hsmooth := restartFourCurrentPhysicalRemainders_eventually_analyticAt hd
  have hscaledAnalytic :=
    (restartFourCurrentPhysicalScaledRemainders_analyticAt hd).2
  let insert : RestartFourScaleParameter → RestartFourScaleParameter × ℝ :=
    fun p ↦ (p, 0)
  have hinsert : Tendsto insert (nhds 0) (nhds 0) := by
    change ContinuousAt insert 0
    dsimp only [insert]
    fun_prop
  filter_upwards [hqa.eventually hfirst, hqa.eventually hsmooth,
      hinsert.eventually hscaledAnalytic.eventually_analyticAt]
      with p hp hs hg
  intro i
  let qa := restartFourCurrentQAFromOffset d p
  let x := p.2.1
  let e := p.2.2
  let curve : ℝ → RestartFourWeightedDisplacement :=
    fun t ↦ (t • x, t ^ 2 • e)
  have hcurve : HasDerivAt curve (x, 0) 0 := by
    simpa only [curve] using weightedPhysicalCurve_hasDerivAt x e
  have hcurveZero : curve 0 =
      (0 : RestartFourWeightedDisplacement) := by
    ext <;> simp [curve]
  have hcomp : HasDerivAt
      (fun t ↦ restartFourCurrentPhysicalRemainderCore d hd qa (curve t)) 0 0 := by
    have h := hs.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurveZero.symm
    have hz : (fderiv ℝ
        (restartFourCurrentPhysicalRemainderCore d hd qa) 0) (x, 0) = 0 :=
      hp (x, 0)
    rw [hz] at h
    exact h
  have hcoord : HasDerivAt
      (fun t ↦ restartFourCurrentPhysicalRemainderCore d hd qa (curve t) i)
      0 0 := hasDerivAt_pi.1 hcomp i
  have hgcoord : AnalyticAt ℝ (fun pt ↦
      restartFourCurrentPhysicalScaledRemainderCore d hd pt i) (p, 0) := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hg
  calc
    fderiv ℝ (fun pt ↦
        restartFourCurrentPhysicalScaledRemainderCore d hd pt i)
        (p, 0) (0, 1) =
        deriv (fun t ↦
          restartFourCurrentPhysicalScaledRemainderCore d hd (p, t) i) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hgcoord
    _ = 0 := hcoord.deriv

private theorem restartFourCurrentPhysicalScaledRemainderCore_cubic
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ p in nhds (0 : RestartFourScaleParameter), ∀ i : Fin 4,
      (fun t : ℝ ↦
        restartFourCurrentPhysicalScaledRemainderCore d hd (p, t) i)
          =O[nhds 0] (fun t : ℝ ↦ t ^ 3) := by
  have hqa := restartFourCurrentQAFromOffset_tendsto d
  have horder := restartFourCurrentPhysicalRemainders_weightedOrders_eventually
    hd halphaInterior
  filter_upwards [hqa.eventually horder] with p hp
  intro i
  have h := (hp p.2.1 p.2.2).2
  let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) i
  have hproj := (proj.isBigO_comp _ (nhds 0)).trans h
  simpa [restartFourCurrentPhysicalScaledRemainderCore,
    restartFourCurrentPhysicalWeightedScaleInput, proj] using hproj

/-- The physical recovery defect has a jointly analytic weighted quadratic
coefficient. -/
theorem exists_restartFourCurrentPhysicalRemainderA_weightedCoefficient
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∃ coefficient : RestartFourScaleParameter × ℝ → ℝ,
      AnalyticAt ℝ coefficient 0 ∧
      ∀ᶠ pt in nhds (0 : RestartFourScaleParameter × ℝ),
        restartFourCurrentPhysicalScaledRemainderA d hd pt =
          pt.2 ^ 2 * coefficient pt := by
  exact exists_analyticAt_sq_factor_last
    (restartFourCurrentPhysicalScaledRemainders_analyticAt hd).1
    (restartFourCurrentPhysicalScaledRemainderA_face hd halphaInterior)
    (restartFourCurrentPhysicalScaledRemainderA_fderiv_last hd halphaInterior)

/-- The four physical normal/tangent defects have one jointly analytic
weighted cubic coefficient vector. -/
theorem exists_restartFourCurrentPhysicalRemainderCore_weightedCoefficient
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∃ coefficient : RestartFourScaleParameter × ℝ → Fin 4 → ℝ,
      AnalyticAt ℝ coefficient 0 ∧
      ∀ᶠ pt in nhds (0 : RestartFourScaleParameter × ℝ),
        restartFourCurrentPhysicalScaledRemainderCore d hd pt =
          pt.2 ^ 3 • coefficient pt := by
  have hanalytic :=
    (restartFourCurrentPhysicalScaledRemainders_analyticAt hd).2
  have hface := restartFourCurrentPhysicalScaledRemainderCore_face
    hd halphaInterior
  have hlinear := restartFourCurrentPhysicalScaledRemainderCore_fderiv_last
    hd halphaInterior
  have hcubic := restartFourCurrentPhysicalScaledRemainderCore_cubic
    hd halphaInterior
  have hcoord (i : Fin 4) : AnalyticAt ℝ (fun pt ↦
      restartFourCurrentPhysicalScaledRemainderCore d hd pt i) 0 := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hanalytic
  choose coefficient hcoefficientAnalytic hcoefficient using fun i : Fin 4 ↦
    exists_analyticAt_cube_factor_last (hcoord i)
      (hface.mono fun p hp ↦ congrFun hp i)
      (hlinear.mono fun p hp ↦ hp i)
      (hcubic.mono fun p hp ↦ hp i)
  refine ⟨fun pt i ↦ coefficient i pt, ?_, ?_⟩
  · apply AnalyticAt.pi
    exact hcoefficientAnalytic
  · have hall : ∀ᶠ pt in nhds (0 : RestartFourScaleParameter × ℝ),
        ∀ i : Fin 4,
          restartFourCurrentPhysicalScaledRemainderCore d hd pt i =
            pt.2 ^ 3 * coefficient i pt := by
      rw [Filter.eventually_all]
      exact hcoefficient
    filter_upwards [hall] with pt hpt
    funext i
    simpa [Pi.smul_apply, smul_eq_mul] using hpt i

end

end ProofProject
