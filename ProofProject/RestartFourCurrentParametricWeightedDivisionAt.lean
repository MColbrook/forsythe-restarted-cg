module

public import ProofProject.RestartFourCurrentParametricWeightedDivision

@[expose] public section


/-!
# Weighted analytic division around a nonzero direction

At scale zero the physical displacement is zero, independently of the
unscaled direction. The periodic tube is therefore centred at a
generally nonzero direction `(x₀,e₀)`. This file repeats the local
Hadamard division at that centre, while retaining the moving `(q,a)`
parameter offset.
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

/-- Passive-variable centre with zero `(q,a)` offset and a prescribed
unscaled weighted direction. -/
def restartFourCurrentWeightedDirectionCenter
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) : RestartFourScaleParameter :=
  (0, (x₀, e₀))

private theorem restartFourCurrentQAFromOffset_tendsto_at_direction
    (d : RestartFourAlgebraicData)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    Tendsto (restartFourCurrentQAFromOffset d)
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀))
      (nhds (d.qStar, d.alpha d.qStar)) := by
  have h : ContinuousAt (restartFourCurrentQAFromOffset d)
      (restartFourCurrentWeightedDirectionCenter x₀ e₀) := by
    unfold restartFourCurrentQAFromOffset
    fun_prop
  have hvalue : restartFourCurrentQAFromOffset d
      (restartFourCurrentWeightedDirectionCenter x₀ e₀) =
        (d.qStar, d.alpha d.qStar) := by
    simp [restartFourCurrentQAFromOffset,
      restartFourCurrentWeightedDirectionCenter]
  rw [← hvalue]
  exact h.tendsto

/-- The weighted physical substitution is analytic at every passive
direction and scale. -/
theorem restartFourCurrentPhysicalWeightedScaleInput_analyticAt_point
    (d : RestartFourAlgebraicData)
    (pt₀ : RestartFourScaleParameter × ℝ) :
    AnalyticAt ℝ (restartFourCurrentPhysicalWeightedScaleInput d) pt₀ := by
  have hqa : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        (d.qStar, d.alpha d.qStar) + pt.1.1) pt₀ :=
    analyticAt_const.add (analyticAt_fst.comp analyticAt_fst)
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        pt.2 * pt.1.2.1 j) pt₀ := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact analyticAt_snd.mul
      ((proj.analyticAt _).comp (analyticAt_fst.comp
        (analyticAt_snd.comp analyticAt_fst)))
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        pt.2 ^ 2 * pt.1.2.2 g) pt₀ := by
    let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (analyticAt_snd.pow 2).mul
      ((proj.analyticAt _).comp (analyticAt_snd.comp
        (analyticAt_snd.comp analyticAt_fst)))
  have hweighted : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        ((pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2) :
          RestartFourWeightedDisplacement)) pt₀ := by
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
        (pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2))) pt₀
  simpa [restartFourCurrentPhysicalWeightedScaleInput,
    restartFourCurrentQAFromOffset] using hqa.prod hweighted

private theorem restartFourCurrentPhysicalWeightedScaleInput_direction_zero
    (d : RestartFourAlgebraicData)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    restartFourCurrentPhysicalWeightedScaleInput d
        (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) =
      ((d.qStar, d.alpha d.qStar), 0) := by
  simp [restartFourCurrentPhysicalWeightedScaleInput,
    restartFourCurrentQAFromOffset,
    restartFourCurrentWeightedDirectionCenter]

theorem restartFourCurrentPhysicalScaledRemainders_analyticAt_direction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    AnalyticAt ℝ (restartFourCurrentPhysicalScaledRemainderA d hd)
        (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) ∧
      AnalyticAt ℝ (restartFourCurrentPhysicalScaledRemainderCore d hd)
        (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) := by
  obtain ⟨hA, hcore⟩ :=
    restartFourCurrentPhysicalRemainders_joint_analyticAt hd
  have hscale := restartFourCurrentPhysicalWeightedScaleInput_analyticAt_point
    d (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0)
  constructor
  · exact hA.comp_of_eq hscale
      (restartFourCurrentPhysicalWeightedScaleInput_direction_zero d x₀ e₀)
  · exact hcore.comp_of_eq hscale
      (restartFourCurrentPhysicalWeightedScaleInput_direction_zero d x₀ e₀)

private theorem weightedPhysicalCurve_hasDerivAt_at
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

private theorem restartFourCurrentPhysicalScaledRemainderA_face_direction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∀ᶠ p in nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀),
      restartFourCurrentPhysicalScaledRemainderA d hd (p, 0) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto_at_direction d x₀ e₀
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

private theorem restartFourCurrentPhysicalScaledRemainderCore_face_direction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∀ᶠ p in nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀),
      restartFourCurrentPhysicalScaledRemainderCore d hd (p, 0) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto_at_direction d x₀ e₀
  have hzero := restartFourCurrentParametricCoreIncrement_eventually_zero hd
  filter_upwards [hqa.eventually hzero] with p hp
  have hz : restartFourCurrentPhysicalRemainderCore d hd
      (restartFourCurrentQAFromOffset d p) 0 = 0 := by
    change restartFourCurrentPhysicalRemainderCore d hd
      (restartFourCurrentQAFromOffset d p)
        ((0 : RestartFourCoreDisplacement),
          (0 : RestartFourExternalDisplacement)) = 0
    rw [restartFourCurrentPhysicalRemainderCore_zeroExternal, hp]
    simp
  change restartFourCurrentPhysicalRemainderCore d hd
      (restartFourCurrentQAFromOffset d p)
      ((0 : ℝ) • p.2.1, (0 : ℝ) ^ 2 • p.2.2) = 0
  have hzprod : (((0 : RestartFourCoreDisplacement),
      (0 : RestartFourExternalDisplacement)) :
        RestartFourWeightedDisplacement) = 0 := by
    ext <;> simp
  rw [zero_smul, zero_pow (by decide), zero_smul, hzprod]
  exact hz

private theorem restartFourCurrentPhysicalScaledRemainderA_fderiv_direction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∀ᶠ p in nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀),
      fderiv ℝ (restartFourCurrentPhysicalScaledRemainderA d hd)
        (p, 0) (0, 1) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto_at_direction d x₀ e₀
  have hA := restartFourCurrentPhysicalRemainderA_eventually_zero_coreFderiv
    hd halphaInterior
  have hsmooth := restartFourCurrentPhysicalRemainders_eventually_analyticAt hd
  have hscaledAnalytic :=
    (restartFourCurrentPhysicalScaledRemainders_analyticAt_direction
      hd x₀ e₀).1
  let insert : RestartFourScaleParameter → RestartFourScaleParameter × ℝ :=
    fun p ↦ (p, 0)
  have hinsert : Tendsto insert
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀))
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0)) := by
    change ContinuousAt insert (restartFourCurrentWeightedDirectionCenter x₀ e₀)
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
    simpa only [curve] using weightedPhysicalCurve_hasDerivAt_at x e
  have hcurveZero : curve 0 = 0 := by
    ext <;> simp [curve]
  have hcomp : HasDerivAt
      (fun t ↦ restartFourCurrentPhysicalRemainderA d hd qa (curve t)) 0 0 := by
    have h := hs.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurveZero.symm
    rw [hp.2 x] at h
    exact h
  calc
    fderiv ℝ (restartFourCurrentPhysicalScaledRemainderA d hd)
        (p, 0) (0, 1) =
        deriv (fun t ↦
          restartFourCurrentPhysicalScaledRemainderA d hd (p, t)) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hg
    _ = 0 := hcomp.deriv

private theorem restartFourCurrentPhysicalScaledRemainderCore_fderiv_direction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∀ᶠ p in nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀),
      ∀ i : Fin 4,
        fderiv ℝ (fun pt ↦
          restartFourCurrentPhysicalScaledRemainderCore d hd pt i)
          (p, 0) (0, 1) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto_at_direction d x₀ e₀
  have hfirst := restartFourCurrentPhysicalRemainderCore_eventually_fderiv_zero
    hd halphaInterior
  have hsmooth := restartFourCurrentPhysicalRemainders_eventually_analyticAt hd
  have hscaledAnalytic :=
    (restartFourCurrentPhysicalScaledRemainders_analyticAt_direction
      hd x₀ e₀).2
  let insert : RestartFourScaleParameter → RestartFourScaleParameter × ℝ :=
    fun p ↦ (p, 0)
  have hinsert : Tendsto insert
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀))
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0)) := by
    change ContinuousAt insert (restartFourCurrentWeightedDirectionCenter x₀ e₀)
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
    simpa only [curve] using weightedPhysicalCurve_hasDerivAt_at x e
  have hcurveZero : curve 0 = 0 := by
    ext <;> simp [curve]
  have hcomp : HasDerivAt
      (fun t ↦ restartFourCurrentPhysicalRemainderCore d hd qa (curve t)) 0 0 := by
    have h := hs.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurveZero.symm
    rw [hp (x, 0)] at h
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

private theorem restartFourCurrentPhysicalScaledRemainderCore_cubic_direction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∀ᶠ p in nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀),
      ∀ i : Fin 4,
        (fun t : ℝ ↦
          restartFourCurrentPhysicalScaledRemainderCore d hd (p, t) i)
            =O[nhds 0] (fun t : ℝ ↦ t ^ 3) := by
  have hqa := restartFourCurrentQAFromOffset_tendsto_at_direction d x₀ e₀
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

/-- The physical recovery defect has an analytic weighted quadratic
coefficient near any prescribed unscaled direction. -/
theorem exists_restartFourCurrentPhysicalRemainderA_weightedCoefficient_at
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∃ coefficient : RestartFourScaleParameter × ℝ → ℝ,
      AnalyticAt ℝ coefficient
        (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) ∧
      ∀ᶠ pt in nhds
          (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0),
        restartFourCurrentPhysicalScaledRemainderA d hd pt =
          pt.2 ^ 2 * coefficient pt := by
  exact exists_analyticAt_sq_factor_last_at
    (restartFourCurrentPhysicalScaledRemainders_analyticAt_direction hd x₀ e₀).1
    (restartFourCurrentPhysicalScaledRemainderA_face_direction
      hd halphaInterior x₀ e₀)
    (restartFourCurrentPhysicalScaledRemainderA_fderiv_direction
      hd halphaInterior x₀ e₀)

/-- The four physical normal/tangent defects have an analytic weighted
cubic coefficient near any prescribed unscaled direction. -/
theorem exists_restartFourCurrentPhysicalRemainderCore_weightedCoefficient_at
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∃ coefficient : RestartFourScaleParameter × ℝ → Fin 4 → ℝ,
      AnalyticAt ℝ coefficient
          (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) ∧
      ∀ᶠ pt in nhds
          (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0),
        restartFourCurrentPhysicalScaledRemainderCore d hd pt =
          pt.2 ^ 3 • coefficient pt := by
  let p₀ := restartFourCurrentWeightedDirectionCenter x₀ e₀
  have hanalytic :=
    (restartFourCurrentPhysicalScaledRemainders_analyticAt_direction
      hd x₀ e₀).2
  have hface := restartFourCurrentPhysicalScaledRemainderCore_face_direction
    hd halphaInterior x₀ e₀
  have hlinear := restartFourCurrentPhysicalScaledRemainderCore_fderiv_direction
    hd halphaInterior x₀ e₀
  have hcubic := restartFourCurrentPhysicalScaledRemainderCore_cubic_direction
    hd halphaInterior x₀ e₀
  have hcoord (i : Fin 4) : AnalyticAt ℝ (fun pt ↦
      restartFourCurrentPhysicalScaledRemainderCore d hd pt i) (p₀, 0) := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hanalytic
  choose coefficient hcoefficientAnalytic hcoefficient using fun i : Fin 4 ↦
    exists_analyticAt_cube_factor_last_at (hcoord i)
      (hface.mono fun p hp ↦ congrFun hp i)
      (hlinear.mono fun p hp ↦ hp i)
      (hcubic.mono fun p hp ↦ hp i)
  refine ⟨fun pt i ↦ coefficient i pt, ?_, ?_⟩
  · apply AnalyticAt.pi
    exact hcoefficientAnalytic
  · have hall : ∀ᶠ pt in nhds (p₀, 0), ∀ i : Fin 4,
        restartFourCurrentPhysicalScaledRemainderCore d hd pt i =
          pt.2 ^ 3 * coefficient i pt := by
      rw [Filter.eventually_all]
      exact hcoefficient
    filter_upwards [hall] with pt hpt
    funext i
    simpa [Pi.smul_apply, smul_eq_mul] using hpt i

end

end ProofProject
