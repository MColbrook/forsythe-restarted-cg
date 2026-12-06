module

public import ProofProject.RestartFourCurrentParametricWeightedRemainders

@[expose] public section


/-!
# Joint analyticity of the moving physical remainders

The weighted-order lemmas are phrased one parameter slice at a
time. Uniform first-derivative estimates need a little more: the parameter,
the moving recovery coordinate, and the physical displacement must form one
analytic germ. This module gives that joint statement at the certified
base. It introduces no new Taylor coefficients.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)
local notation "RestartFourParameterDisplacement" =>
  ((ℝ × ℝ) × RestartFourWeightedDisplacement)

set_option maxHeartbeats 4000000

/-- The moving physical scalar state is jointly analytic in `(q,a,w)`. -/
theorem restartFourCurrentParametricPhysicalState_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCurrentParametricPhysicalState d qaw.1 qaw.2)
      ((d.qStar, d.alpha d.qStar), 0) := by
  let p : RestartFourParameterDisplacement :=
    ((d.qStar, d.alpha d.qStar), 0)
  have hq : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.1.2) p :=
    analyticAt_snd.comp analyticAt_fst
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.2.1 j) p := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact (proj.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.2.2 g) p := by
    let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hB (j : Fin 3) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCriticalB d qaw.1.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qaw : RestartFourParameterDisplacement ↦ qaw.1.1) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1.1) hq
  change AnalyticAt ℝ
    (fun qaw : RestartFourParameterDisplacement ↦
      restartFourCurrentParametricPhysicalState d qaw.1 qaw.2) p
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourCurrentParametricPhysicalState] using ha
  · simpa [restartFourCurrentParametricPhysicalState] using hx 0
  · change AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCriticalB d qaw.1.1 0 + qaw.2.1 1) p
    exact (hB 0).add (hx 1)
  · change AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCriticalB d qaw.1.1 1 + qaw.2.1 2) p
    exact (hB 1).add (hx 2)
  · change AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCriticalB d qaw.1.1 2 + qaw.2.1 3) p
    exact (hB 2).add (hx 3)
  · simpa [restartFourCurrentParametricPhysicalState] using he 0
  · simpa [restartFourCurrentParametricPhysicalState] using he 1

/-- The current physical return is jointly analytic at the moving
fixed-sheet base. -/
theorem restartFourCurrentParametricPhysicalReturn_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCurrentParametricPhysicalReturn d hd qaw.1 qaw.2)
      ((d.qStar, d.alpha d.qStar), 0) := by
  let p : RestartFourParameterDisplacement :=
    ((d.qStar, d.alpha d.qStar), 0)
  let insert : RestartFourParameterDisplacement → ℝ × RestartFourState :=
    fun qaw ↦
      (qaw.1.1, restartFourCurrentParametricPhysicalState d qaw.1 qaw.2)
  have hinsert : AnalyticAt ℝ insert p :=
    (analyticAt_fst.comp analyticAt_fst).prod
      (restartFourCurrentParametricPhysicalState_joint_analyticAt hd)
  have hinsertBase : insert p =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [insert, p, restartFourCurrentParametricPhysicalState,
          restartFourLeadingEquilibrium, restartFourAffineFixedSheetState]
  change AnalyticAt ℝ
    ((fun qz : ℝ × RestartFourState ↦
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2) ∘
      insert) p
  exact (restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
    ).comp_of_eq hinsert hinsertBase

/-- The recovery and four normal/tangent physical remainders are jointly
analytic in the moving parameter and physical displacement. -/
theorem restartFourCurrentPhysicalRemainders_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
        (fun qaw : RestartFourParameterDisplacement ↦
          restartFourCurrentPhysicalRemainderA d hd qaw.1 qaw.2)
        ((d.qStar, d.alpha d.qStar), 0) ∧
      AnalyticAt ℝ
        (fun qaw : RestartFourParameterDisplacement ↦
          restartFourCurrentPhysicalRemainderCore d hd qaw.1 qaw.2)
        ((d.qStar, d.alpha d.qStar), 0) := by
  let p : RestartFourParameterDisplacement :=
    ((d.qStar, d.alpha d.qStar), 0)
  have hreturn := restartFourCurrentParametricPhysicalReturn_joint_analyticAt hd
  have hout (i : Fin 7) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCurrentParametricPhysicalReturn d hd qaw.1 qaw.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hreturn
  have hq : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.1.2) p :=
    analyticAt_snd.comp analyticAt_fst
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.2.1 j) p := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact (proj.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.2.2 g) p := by
    let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hkappa : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourKappa d qaw.1.1 qaw.1.2) p := by
    simpa only [Function.comp_def] using
      (restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd
        ).kappa.comp_of_eq
          (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
          analyticAt_fst rfl
  have hbeta : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCurrentActualBeta d hd qaw.1) p :=
    by
      simpa only [Function.comp_def] using
        (restartFourCurrentActualBeta_analyticAt hd).comp_of_eq
          (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
          analyticAt_fst rfl
  have hqTwo (j : Fin 3) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCurrentActualQTwo d hd qaw.1 j) p :=
    by
      simpa only [Function.comp_def] using
        (restartFourCurrentActualQTwo_analyticAt hd j).comp_of_eq
          (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
          analyticAt_fst rfl
  have hnormal (g : Fin 2) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourNormalCoeff d qaw.1.1 qaw.1.2 g) p :=
    by
      simpa only [Function.comp_def] using
        (restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd
          ).normal g |>.comp_of_eq
            (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
            analyticAt_fst rfl
  have htangent (g : Fin 2) (j : Fin 3) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        d.tangent qaw.1.1 qaw.1.2 g j) p :=
    by
      simpa only [Function.comp_def] using
        (restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd
          ).tangent g j |>.comp_of_eq
            (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
            analyticAt_fst rfl
  have hB (j : Fin 3) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCriticalB d qaw.1.1 j) p := by
    simpa only [Function.comp_def] using
      (restartFourCriticalB_analyticAt_of_certificate hd j).comp_of_eq
        (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1.1)
        hq rfl
  constructor
  · exact ((hout 0).sub ha).sub (hkappa.mul (hx 0))
  · apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact ((((hout 1).sub (hx 0)).sub
          (hbeta.mul ((hx 0).pow 2))).sub
        (((hnormal 0).mul (he 0)).add ((hnormal 1).mul (he 1))))
    · exact ((((hout 2).sub
          ((hB 0).add (hx 1))).sub
          ((hqTwo 0).mul ((hx 0).pow 2))).sub
        (((htangent 0 0).mul (he 0)).add ((htangent 1 0).mul (he 1))))
    · exact ((((hout 3).sub
          ((hB 1).add (hx 2))).sub
          ((hqTwo 1).mul ((hx 0).pow 2))).sub
        (((htangent 0 1).mul (he 0)).add ((htangent 1 1).mul (he 1))))
    · exact ((((hout 4).sub
          ((hB 2).add (hx 3))).sub
          ((hqTwo 2).mul ((hx 0).pow 2))).sub
        (((htangent 0 2).mul (he 0)).add ((htangent 1 2).mul (he 1))))

end

end ProofProject
