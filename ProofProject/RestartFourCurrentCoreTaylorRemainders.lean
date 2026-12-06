module

public import ProofProject.RestartFourCurrentMultiplierCoreRemainder
public import ProofProject.CubicRemainder

@[expose] public section


/-!
# Taylor remainders for the actual current core return

This module restricts the current return to the four weight-one
variables `(U,B₀,B₁,B₂)` at the certified recovery root. It proves the
quadratic recovery-root remainder and a cubic remainder after subtracting
the complete Hessian of the normal/tangent increment. Consequently the
only coefficient-identification step needed for the zero-external
part of two-restart expansion is to show that this Hessian has only its pure-`U²` column,
with coefficients `beta` and `qTwo`.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourCoreIncrement" => (Fin 4 → ℝ)

set_option maxHeartbeats 6000000

/-- The actual return restricted to fixed `q=qStar`, fixed recovery root,
zero external masses, and the four displacements `(U,B)`. -/
def restartFourCurrentCoreReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) : RestartFourState :=
  restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar
    (restartFourCurrentMultiplierCoreState d x)

theorem restartFourCurrentCoreReturn_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentCoreReturn d hd)
      (0 : RestartFourCoreDisplacement) := by
  have ht :=
    (restartFourCurrentCertifiedIntrinsicScalarReturn_analyticAt_fixedParameter
      hd).comp_of_eq
        (restartFourCurrentMultiplierCoreState_analyticAt d)
        (restartFourCurrentMultiplierCoreState_zero d)
  change AnalyticAt ℝ
    (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar ∘
      restartFourCurrentMultiplierCoreState d) 0
  exact ht

@[simp]
theorem restartFourCurrentCoreReturn_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentCoreReturn d hd 0 =
      restartFourLeadingEquilibrium d d.qStar := by
  have hfixed :=
    (restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_fixedSheet hd
      ).self_of_nhds
  have ht := hfixed (by rfl) (by rfl) (by rfl)
  simpa [restartFourCurrentCoreReturn] using ht

/-- The linear insertion of a `(U,B)` displacement into the seven-state
chart. -/
def restartFourCurrentCoreStateDirection
    (x : RestartFourCoreDisplacement) : RestartFourState :=
  ![0, x 0, x 1, x 2, x 3, 0, 0]

theorem restartFourCurrentMultiplierCoreState_eq_base_add_direction
    (d : RestartFourAlgebraicData) (x : RestartFourCoreDisplacement) :
    restartFourCurrentMultiplierCoreState d x =
      restartFourLeadingEquilibrium d d.qStar +
        restartFourCurrentCoreStateDirection x := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentMultiplierCoreState,
      restartFourCurrentCoreStateDirection,
      restartFourLeadingEquilibrium]

/-- Complete first derivative of the four-variable actual core return. -/
theorem fderiv_restartFourCurrentCoreReturn_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) :
    (fderiv ℝ (restartFourCurrentCoreReturn d hd) 0) x =
      ![restartFourKappa d d.qStar (d.alpha d.qStar) * x 0,
        x 0, x 1, x 2, x 3, 0, 0] := by
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • x
  let direction := restartFourCurrentCoreStateDirection x
  let returned : RestartFourState :=
    ![restartFourKappa d d.qStar (d.alpha d.qStar) * x 0,
      x 0, x 1, x 2, x 3, 0, 0]
  have hline : HasDerivAt line x 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have hlineZero : line 0 = 0 := by simp [line]
  have hstate : HasDerivAt
      (fun s ↦ restartFourCurrentMultiplierCoreState d (line s))
      direction 0 := by
    rw [show (fun s ↦ restartFourCurrentMultiplierCoreState d (line s)) =
        fun s ↦ restartFourLeadingEquilibrium d d.qStar + s • direction by
      funext s
      rw [restartFourCurrentMultiplierCoreState_eq_base_add_direction]
      funext i
      fin_cases i <;>
        simp [line, direction, restartFourCurrentCoreStateDirection]]
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const direction).const_add
        (restartFourLeadingEquilibrium d d.qStar)
  have hstateZero : restartFourCurrentMultiplierCoreState d (line 0) =
      restartFourLeadingEquilibrium d d.qStar := by simp [line]
  have hreturned : HasDerivAt
      (fun s ↦ restartFourCurrentCoreReturn d hd (line s)) returned 0 := by
    change HasDerivAt
      (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar ∘
        fun s ↦ restartFourCurrentMultiplierCoreState d (line s)) returned 0
    have ht :=
      (restartFourCurrentCertifiedIntrinsicScalarReturn_analyticAt_fixedParameter
        hd).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
          0 hstate hstateZero.symm
    have hjet :
        (fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar)
          (restartFourLeadingEquilibrium d d.qStar)) direction = returned := by
      simpa [direction, returned, restartFourCurrentCoreStateDirection] using
        fderiv_restartFourCurrentCertifiedIntrinsicScalarReturn_core_apply
          hd 0 (x 0) (x 1) (x 2) (x 3)
    rw [hjet] at ht
    exact ht
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentCoreReturn d hd (line s))
      ((fderiv ℝ (restartFourCurrentCoreReturn d hd) 0) x) 0 :=
    (restartFourCurrentCoreReturn_analyticAt hd).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
  have hu := hchain.unique hreturned
  simpa only [returned] using hu

/-- Recovery-root defect after subtracting the retained shear `kappa U`. -/
def restartFourCurrentCoreRecoveryRemainder
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) : ℝ :=
  restartFourCurrentCoreReturn d hd x 0 - d.alpha d.qStar -
    restartFourKappa d d.qStar (d.alpha d.qStar) * x 0

theorem restartFourCurrentCoreRecoveryRemainder_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentCoreRecoveryRemainder d hd)
      (0 : RestartFourCoreDisplacement) := by
  let proj : RestartFourState →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin 7)
  have hreturn : AnalyticAt ℝ
      (fun x ↦ restartFourCurrentCoreReturn d hd x 0) 0 := by
    change AnalyticAt ℝ (proj ∘ restartFourCurrentCoreReturn d hd) 0
    exact (proj.analyticAt _).comp (restartFourCurrentCoreReturn_analyticAt hd)
  have hcoord : AnalyticAt ℝ
      (fun x : RestartFourCoreDisplacement ↦ x 0) 0 := by
    let coord : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)
    exact coord.analyticAt 0
  exact (hreturn.sub analyticAt_const).sub
    (analyticAt_const.mul hcoord)

@[simp]
theorem restartFourCurrentCoreRecoveryRemainder_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentCoreRecoveryRemainder d hd 0 = 0 := by
  simp [restartFourCurrentCoreRecoveryRemainder,
    restartFourLeadingEquilibrium]

theorem fderiv_restartFourCurrentCoreRecoveryRemainder_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) :
    (fderiv ℝ (restartFourCurrentCoreRecoveryRemainder d hd) 0) x = 0 := by
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • x
  have hline : HasDerivAt line x 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have hlineZero : line 0 = 0 := by simp [line]
  have hreturn : HasDerivAt
      (fun s ↦ restartFourCurrentCoreReturn d hd (line s))
      ![restartFourKappa d d.qStar (d.alpha d.qStar) * x 0,
        x 0, x 1, x 2, x 3, 0, 0] 0 := by
    have ht := (restartFourCurrentCoreReturn_analyticAt hd).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    rw [fderiv_restartFourCurrentCoreReturn_apply hd x] at ht
    exact ht
  have hcoord := ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 7)
    ).hasFDerivAt.comp_hasDerivAt 0 hreturn)
  have hexplicit : HasDerivAt
      (fun s ↦ restartFourCurrentCoreRecoveryRemainder d hd (line s)) 0 0 := by
    have ht := (hcoord.sub_const (d.alpha d.qStar)).sub
      ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourKappa d d.qStar (d.alpha d.qStar))).mul
        (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).hasFDerivAt
          ).comp_hasDerivAt 0 hline))
    have heq :
        ((fun x ↦
            ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 7)) ∘
              fun s ↦ restartFourCurrentCoreReturn d hd (line s)) x -
              d.alpha d.qStar) -
            (fun _ : ℝ ↦
              restartFourKappa d d.qStar (d.alpha d.qStar)) *
              (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) ∘ line) =ᶠ[
          nhds 0]
        (fun s ↦ restartFourCurrentCoreRecoveryRemainder d hd (line s)) :=
      Filter.Eventually.of_forall fun s ↦ by
        rfl
    have ht' := ht.congr_of_eventuallyEq heq
    exact ht'.congr_deriv (by simp)
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentCoreRecoveryRemainder d hd (line s))
      ((fderiv ℝ (restartFourCurrentCoreRecoveryRemainder d hd) 0) x) 0 :=
    (restartFourCurrentCoreRecoveryRemainder_analyticAt hd).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
  exact hchain.unique hexplicit

/-- The recovery-root remainder has the required weighted order two
on the zero-external slice. -/
theorem restartFourCurrentCoreRecoveryRemainder_isBigO
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentCoreRecoveryRemainder d hd =O[nhds 0]
      (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 2) := by
  have hsmooth : ContDiffAt ℝ 2
      (restartFourCurrentCoreRecoveryRemainder d hd) 0 :=
    (restartFourCurrentCoreRecoveryRemainder_analyticAt hd).contDiffAt
  have ht := ContDiffAt.quadratic_remainder_isBigO hsmooth
  have heq :
      (fun x : RestartFourCoreDisplacement ↦
        restartFourCurrentCoreRecoveryRemainder d hd x -
          restartFourCurrentCoreRecoveryRemainder d hd 0 -
          (fderiv ℝ (restartFourCurrentCoreRecoveryRemainder d hd) 0)
            (x - 0)) =
      restartFourCurrentCoreRecoveryRemainder d hd := by
    funext x
    rw [restartFourCurrentCoreRecoveryRemainder_zero hd,
      fderiv_restartFourCurrentCoreRecoveryRemainder_apply hd]
    simp
  rw [heq] at ht
  simpa only [sub_zero] using ht

/-- Normal/tangent increment of the actual core return, with the identity
part removed. -/
def restartFourCurrentCoreIncrement
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) : RestartFourCoreIncrement :=
  let y := restartFourCurrentCoreReturn d hd x
  ![y 1 - x 0,
    y 2 - (restartFourCriticalB d d.qStar 0 + x 1),
    y 3 - (restartFourCriticalB d d.qStar 1 + x 2),
    y 4 - (restartFourCriticalB d d.qStar 2 + x 3)]

theorem restartFourCurrentCoreIncrement_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentCoreIncrement d hd)
      (0 : RestartFourCoreDisplacement) := by
  have hreturn (i : Fin 7) : AnalyticAt ℝ
      (fun x ↦ restartFourCurrentCoreReturn d hd x i) 0 := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ restartFourCurrentCoreReturn d hd) 0
    exact (proj.analyticAt _).comp (restartFourCurrentCoreReturn_analyticAt hd)
  have hx (i : Fin 4) : AnalyticAt ℝ
      (fun x : RestartFourCoreDisplacement ↦ x i) 0 := by
    let coord : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact coord.analyticAt 0
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ
      ((fun x ↦ restartFourCurrentCoreReturn d hd x 1) - fun x ↦ x 0) 0
    exact (hreturn 1).sub (hx 0)
  · change AnalyticAt ℝ
      ((fun x ↦ restartFourCurrentCoreReturn d hd x 2) -
        ((fun _ : RestartFourCoreDisplacement ↦
          restartFourCriticalB d d.qStar 0) + fun x ↦ x 1)) 0
    exact (hreturn 2).sub (analyticAt_const.add (hx 1))
  · change AnalyticAt ℝ
      ((fun x ↦ restartFourCurrentCoreReturn d hd x 3) -
        ((fun _ : RestartFourCoreDisplacement ↦
          restartFourCriticalB d d.qStar 1) + fun x ↦ x 2)) 0
    exact (hreturn 3).sub (analyticAt_const.add (hx 2))
  · change AnalyticAt ℝ
      ((fun x ↦ restartFourCurrentCoreReturn d hd x 4) -
        ((fun _ : RestartFourCoreDisplacement ↦
          restartFourCriticalB d d.qStar 2) + fun x ↦ x 3)) 0
    exact (hreturn 4).sub (analyticAt_const.add (hx 3))

@[simp]
theorem restartFourCurrentCoreIncrement_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentCoreIncrement d hd 0 = 0 := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentCoreIncrement,
      restartFourLeadingEquilibrium]

theorem fderiv_restartFourCurrentCoreIncrement_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) :
    (fderiv ℝ (restartFourCurrentCoreIncrement d hd) 0) x = 0 := by
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • x
  have hline : HasDerivAt line x 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have hlineZero : line 0 = 0 := by simp [line]
  have hreturn : HasDerivAt
      (fun s ↦ restartFourCurrentCoreReturn d hd (line s))
      ![restartFourKappa d d.qStar (d.alpha d.qStar) * x 0,
        x 0, x 1, x 2, x 3, 0, 0] 0 := by
    have ht := (restartFourCurrentCoreReturn_analyticAt hd).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    rw [fderiv_restartFourCurrentCoreReturn_apply hd x] at ht
    exact ht
  have hexplicit : HasDerivAt
      (fun s ↦ restartFourCurrentCoreIncrement d hd (line s)) 0 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hret (j : Fin 7) :=
      (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivAt
        0 hreturn
    have hxi (j : Fin 4) :=
      (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivAt
        0 hline
    fin_cases i
    · have ht := (hret 1).sub (hxi 0)
      have heq :
          ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 7) ∘
              fun s ↦ restartFourCurrentCoreReturn d hd (line s)) -
            (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) ∘ line)) =ᶠ[
              nhds 0]
            (fun s ↦ restartFourCurrentCoreIncrement d hd (line s) 0) :=
        Filter.Eventually.of_forall fun s ↦ rfl
      exact (ht.congr_of_eventuallyEq heq).congr_deriv (by simp)
    · have ht := (hret 2).sub ((hxi 1).const_add
          (restartFourCriticalB d d.qStar 0))
      have heq :
          ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 7) ∘
              fun s ↦ restartFourCurrentCoreReturn d hd (line s)) -
            fun s ↦ restartFourCriticalB d d.qStar 0 +
              (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) ∘ line) s) =ᶠ[
              nhds 0]
            (fun s ↦ restartFourCurrentCoreIncrement d hd (line s) 1) :=
        Filter.Eventually.of_forall fun s ↦ rfl
      exact (ht.congr_of_eventuallyEq heq).congr_deriv (by simp)
    · have ht := (hret 3).sub ((hxi 2).const_add
          (restartFourCriticalB d d.qStar 1))
      have heq :
          ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 7) ∘
              fun s ↦ restartFourCurrentCoreReturn d hd (line s)) -
            fun s ↦ restartFourCriticalB d d.qStar 1 +
              (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) ∘ line) s) =ᶠ[
              nhds 0]
            (fun s ↦ restartFourCurrentCoreIncrement d hd (line s) 2) :=
        Filter.Eventually.of_forall fun s ↦ rfl
      exact (ht.congr_of_eventuallyEq heq).congr_deriv (by simp)
    · have ht := (hret 4).sub ((hxi 3).const_add
          (restartFourCriticalB d d.qStar 2))
      have heq :
          ((ContinuousLinearMap.proj (R := ℝ) (4 : Fin 7) ∘
              fun s ↦ restartFourCurrentCoreReturn d hd (line s)) -
            fun s ↦ restartFourCriticalB d d.qStar 2 +
              (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4) ∘ line) s) =ᶠ[
              nhds 0]
            (fun s ↦ restartFourCurrentCoreIncrement d hd (line s) 3) :=
        Filter.Eventually.of_forall fun s ↦ rfl
      exact (ht.congr_of_eventuallyEq heq).congr_deriv (by simp)
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentCoreIncrement d hd (line s))
      ((fderiv ℝ (restartFourCurrentCoreIncrement d hd) 0) x) 0 :=
    (restartFourCurrentCoreIncrement_analyticAt hd).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
  exact hchain.unique hexplicit

/-- Before identifying the Hessian coefficients, the normal/tangent
increment is at least quadratic. -/
theorem restartFourCurrentCoreIncrement_isBigO_quadratic
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentCoreIncrement d hd =O[nhds 0]
      (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 2) := by
  have hsmooth : ContDiffAt ℝ 2 (restartFourCurrentCoreIncrement d hd) 0 :=
    (restartFourCurrentCoreIncrement_analyticAt hd).contDiffAt
  have ht := ContDiffAt.quadratic_remainder_isBigO hsmooth
  have heq :
      (fun x : RestartFourCoreDisplacement ↦
        restartFourCurrentCoreIncrement d hd x -
          restartFourCurrentCoreIncrement d hd 0 -
          (fderiv ℝ (restartFourCurrentCoreIncrement d hd) 0) (x - 0)) =
      restartFourCurrentCoreIncrement d hd := by
    funext x
    rw [restartFourCurrentCoreIncrement_zero hd,
      fderiv_restartFourCurrentCoreIncrement_apply hd]
    simp
  rw [heq] at ht
  simpa only [sub_zero] using ht

/-- Complete quadratic form of the actual normal/tangent increment. -/
def restartFourCurrentCoreIncrementQuadratic
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) : RestartFourCoreIncrement :=
  (2 : ℝ)⁻¹ •
    fderiv ℝ (fderiv ℝ (restartFourCurrentCoreIncrement d hd)) 0 x x

/-- After subtracting its complete actual Hessian, the core increment has
the required cubic order.  Identifying this Hessian with the retained pure
`U²` coefficients is now the sole remaining zero-external coefficient
lemma. -/
theorem restartFourCurrentCoreIncrement_sub_quadratic_isBigO_cubic
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (fun x : RestartFourCoreDisplacement ↦
      restartFourCurrentCoreIncrement d hd x -
        restartFourCurrentCoreIncrementQuadratic d hd x) =O[nhds 0]
      (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 3) := by
  have hsmooth : ContDiffAt ℝ 3 (restartFourCurrentCoreIncrement d hd) 0 :=
    (restartFourCurrentCoreIncrement_analyticAt hd).contDiffAt
  have ht := ContDiffAt.cubic_remainder_fderiv_isBigO hsmooth
  have heq :
      (fun x : RestartFourCoreDisplacement ↦
        restartFourCurrentCoreIncrement d hd x -
          restartFourCurrentCoreIncrement d hd 0 -
          (fderiv ℝ (restartFourCurrentCoreIncrement d hd) 0) (x - 0) -
          (2 : ℝ)⁻¹ •
            fderiv ℝ (fderiv ℝ (restartFourCurrentCoreIncrement d hd)) 0
              (x - 0) (x - 0)) =
      fun x : RestartFourCoreDisplacement ↦
        restartFourCurrentCoreIncrement d hd x -
          restartFourCurrentCoreIncrementQuadratic d hd x := by
    funext x
    rw [restartFourCurrentCoreIncrement_zero hd,
      fderiv_restartFourCurrentCoreIncrement_apply hd]
    simp [restartFourCurrentCoreIncrementQuadratic]
  rw [heq] at ht
  simpa only [sub_zero] using ht

end

end ProofProject
