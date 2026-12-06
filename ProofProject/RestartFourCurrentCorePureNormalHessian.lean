module

public import ProofProject.RestartFourCurrentCoreTangentHessian
public import ProofProject.SixNodeRootValueSecondJet

@[expose] public section


/-!
# The pure-normal quadratic coefficient of the current restart-four return

This identifies the diagonal pure-`U²` part of the actual core-increment
Hessian with the defined coefficients `restartFourCurrentActualBeta`
and `restartFourCurrentActualQTwo`. Together with pure-tangent vanishing,
only the mixed `U B` polarization remains in the zero-external Hessian.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourCoreIncrement" => (Fin 4 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

set_option maxHeartbeats 6000000

/-- Select the normal and three tangent coordinates of a seven-state. -/
def restartFourCurrentCoreOutputLinear :
    RestartFourState →ₗ[ℝ] RestartFourCoreIncrement where
  toFun z := ![z 1, z 2, z 3, z 4]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
  map_smul' c x := by
    funext i
    fin_cases i <;> simp

noncomputable def restartFourCurrentCoreOutputCLM :
    RestartFourState →L[ℝ] RestartFourCoreIncrement :=
  restartFourCurrentCoreOutputLinear.toContinuousLinearMap

@[simp]
theorem restartFourCurrentCoreOutputLinear_apply
    (z : RestartFourState) :
    restartFourCurrentCoreOutputLinear z = ![z 1, z 2, z 3, z 4] := rfl

@[simp]
theorem restartFourCurrentCoreOutputCLM_apply
    (z : RestartFourState) :
    restartFourCurrentCoreOutputCLM z = ![z 1, z 2, z 3, z 4] := rfl

private theorem iteratedDeriv_continuousLinearMap_comp_two_general
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun s ↦ L (f s)) x =
      L (iteratedDeriv 2 f x) := by
  change iteratedDeriv 2 (L ∘ f) x = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf (by norm_num),
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

/-- Unit pure-normal vector in `(U,B₀,B₁,B₂)`. -/
def restartFourCurrentCoreNormalBasis : RestartFourCoreDisplacement :=
  ![1, 0, 0, 0]

/-- The core identity part at the certified fixed sheet. -/
def restartFourCurrentCoreIdentityBase
    (d : RestartFourAlgebraicData) : RestartFourCoreIncrement :=
  ![0,
    restartFourCriticalB d d.qStar 0,
    restartFourCriticalB d d.qStar 1,
    restartFourCriticalB d d.qStar 2]

/-- The actual core-increment Hessian on the pure-normal basis is the
normal/tangent projection of the joint-return Hessian in the canonical
normal parameter-state direction. -/
theorem restartFourCurrentCoreIncrement_secondFDeriv_pureNormal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    fderiv ℝ (fderiv ℝ (restartFourCurrentCoreIncrement d hd)) 0
        restartFourCurrentCoreNormalBasis
        restartFourCurrentCoreNormalBasis =
      restartFourCurrentCoreOutputCLM
        ((fderiv ℝ
          (fderiv ℝ (restartFourCurrentIntrinsicJointChartReturn d hd))
          (restartFourCurrentQuadraticCoefficientBase d
            (d.qStar, d.alpha d.qStar)))
          restartFourCurrentIntrinsicNormalDirection
          restartFourCurrentIntrinsicNormalDirection) := by
  let e := restartFourCurrentCoreNormalBasis
  let normal := restartFourCurrentIntrinsicNormalDirection
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  let pActual := restartFourCurrentQuadraticCoefficientBase d
    (d.qStar, d.alpha d.qStar)
  let b := restartFourCurrentCoreIdentityBase d
  let coreLine : ℝ → RestartFourCoreDisplacement :=
    sixNodeCoordinateLine 0 e
  let jointLine : ℝ → RestartFourParameterState :=
    sixNodeCoordinateLine p normal
  let identityLine : ℝ → RestartFourCoreIncrement :=
    sixNodeCoordinateLine b e
  have hp : pActual = p := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [pActual, p, restartFourCurrentQuadraticCoefficientBase,
          restartFourAffineFixedSheetState, restartFourLeadingEquilibrium]
  have hnormal : normal =
      (0, ![0, 1, 0, 0, 0, 0, 0]) := by
    apply Prod.ext
    · rfl
    · funext i
      change (if i = (1 : Fin 7) then 1 else 0) = _
      fin_cases i <;> norm_num
  have hstate (s : ℝ) :
      restartFourCurrentMultiplierCoreState d (coreLine s) =
        (jointLine s).2 := by
    funext i
    fin_cases i <;>
      simp [coreLine, jointLine, p, hnormal, e,
        restartFourCurrentCoreNormalBasis,
        sixNodeCoordinateLine,
        restartFourCurrentMultiplierCoreState,
        restartFourLeadingEquilibrium]
  have hq (s : ℝ) : (jointLine s).1 = d.qStar := by
    simp [jointLine, p, normal, restartFourCurrentIntrinsicNormalDirection,
      sixNodeCoordinateLine]
  have hreturnEq (s : ℝ) :
      restartFourCurrentCoreReturn d hd (coreLine s) =
        restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s) := by
    unfold restartFourCurrentCoreReturn
    unfold restartFourCurrentIntrinsicJointChartReturn
    rw [hstate, hq]
  have hfun :
      (fun s ↦ restartFourCurrentCoreIncrement d hd (coreLine s)) =
        fun s ↦ restartFourCurrentCoreOutputCLM
            (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s)) -
          identityLine s := by
    funext s
    unfold restartFourCurrentCoreIncrement
    rw [hreturnEq]
    funext i
    fin_cases i <;>
      simp [restartFourCurrentCoreOutputCLM_apply,
        identityLine, b, e, restartFourCurrentCoreIdentityBase,
        restartFourCurrentCoreNormalBasis, coreLine,
        sixNodeCoordinateLine]
  have hincSmooth : ContDiffAt ℝ 2
      (restartFourCurrentCoreIncrement d hd) 0 :=
    (restartFourCurrentCoreIncrement_analyticAt hd).contDiffAt
  have hjointSmooth : ContDiffAt ℝ 2
      (restartFourCurrentIntrinsicJointChartReturn d hd) p := by
    change ContDiffAt ℝ 2
      (fun qz : RestartFourParameterState ↦
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2) p
    simpa only [p] using
      (restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
        ).contDiffAt (n := 2)
  have hcoreLineSmooth : ContDiffAt ℝ 2 coreLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two 0 e
  have hjointLineSmooth : ContDiffAt ℝ 2 jointLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two p normal
  have hjointAlongSmooth : ContDiffAt ℝ 2
      (fun s ↦ restartFourCurrentIntrinsicJointChartReturn d hd
        (jointLine s)) 0 := by
    have hout : ContDiffAt ℝ 2
        (restartFourCurrentIntrinsicJointChartReturn d hd) (jointLine 0) := by
      simpa [jointLine, sixNodeCoordinateLine] using hjointSmooth
    change ContDiffAt ℝ 2
      (restartFourCurrentIntrinsicJointChartReturn d hd ∘ jointLine) 0
    exact hout.comp 0 hjointLineSmooth
  have hselectedSmooth : ContDiffAt ℝ 2
      (fun s ↦ restartFourCurrentCoreOutputCLM
        (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s))) 0 := by
    change ContDiffAt ℝ 2
      (restartFourCurrentCoreOutputCLM ∘
        fun s ↦ restartFourCurrentIntrinsicJointChartReturn d hd
          (jointLine s)) 0
    exact restartFourCurrentCoreOutputCLM.contDiff.contDiffAt.comp 0
      hjointAlongSmooth
  have hidentitySmooth : ContDiffAt ℝ 2 identityLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two b e
  have hincHessian :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
      hincSmooth (v := e)
  have hjointHessian :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
      hjointSmooth (v := normal)
  have hiter :
      iteratedDeriv 2
          (fun s ↦ restartFourCurrentCoreIncrement d hd (coreLine s)) 0 =
        restartFourCurrentCoreOutputCLM
          (iteratedDeriv 2
            (fun s ↦ restartFourCurrentIntrinsicJointChartReturn d hd
              (jointLine s)) 0) := by
    rw [hfun]
    rw [show (fun s ↦ restartFourCurrentCoreOutputCLM
          (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s)) -
        identityLine s) =
        (fun s ↦ restartFourCurrentCoreOutputCLM
          (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s))) -
            identityLine by rfl]
    rw [iteratedDeriv_sub hselectedSmooth hidentitySmooth]
    have hselectedIter := iteratedDeriv_continuousLinearMap_comp_two_general
      (f := fun s ↦ restartFourCurrentIntrinsicJointChartReturn d hd
        (jointLine s)) (x := 0)
      restartFourCurrentCoreOutputCLM hjointAlongSmooth
    rw [hselectedIter]
    rw [iteratedDeriv_two_sixNodeCoordinateLine]
    simp
  rw [hincHessian, hiter, ← hjointHessian]
  rw [← hp]

/-- Exact retained pure-`U²` coefficient vector. -/
theorem restartFourCurrentCoreIncrementQuadratic_pureNormal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentCoreIncrementQuadratic d hd
        restartFourCurrentCoreNormalBasis =
      ![restartFourCurrentActualBeta d hd
          (d.qStar, d.alpha d.qStar),
        restartFourCurrentActualQTwo d hd
          (d.qStar, d.alpha d.qStar) 0,
        restartFourCurrentActualQTwo d hd
          (d.qStar, d.alpha d.qStar) 1,
        restartFourCurrentActualQTwo d hd
          (d.qStar, d.alpha d.qStar) 2] := by
  rw [restartFourCurrentCoreIncrementQuadratic,
    restartFourCurrentCoreIncrement_secondFDeriv_pureNormal hd]
  funext i
  fin_cases i <;>
    simp [restartFourCurrentActualBeta, restartFourCurrentActualQTwo,
      restartFourCurrentIntrinsicReturnSecondNormalDerivative,
      restartFourCurrentCoreOutputCLM,
      restartFourCurrentCoreOutputLinear_apply]

/-- Homogeneous pure-normal quadratic response at arbitrary amplitude. -/
theorem restartFourCurrentCoreIncrementQuadratic_smul_pureNormal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (u : ℝ) :
    restartFourCurrentCoreIncrementQuadratic d hd
        (u • restartFourCurrentCoreNormalBasis) =
      u ^ 2 •
        ![restartFourCurrentActualBeta d hd
            (d.qStar, d.alpha d.qStar),
          restartFourCurrentActualQTwo d hd
            (d.qStar, d.alpha d.qStar) 0,
          restartFourCurrentActualQTwo d hd
            (d.qStar, d.alpha d.qStar) 1,
          restartFourCurrentActualQTwo d hd
            (d.qStar, d.alpha d.qStar) 2] := by
  calc
    restartFourCurrentCoreIncrementQuadratic d hd
        (u • restartFourCurrentCoreNormalBasis) =
        u ^ 2 • restartFourCurrentCoreIncrementQuadratic d hd
          restartFourCurrentCoreNormalBasis := by
      unfold restartFourCurrentCoreIncrementQuadratic
      funext i
      rw [map_smul, map_smul]
      simp only [smul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [restartFourCurrentCoreIncrementQuadratic_pureNormal hd]

end

end ProofProject
