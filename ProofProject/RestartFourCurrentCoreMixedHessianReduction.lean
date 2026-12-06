module

public import ProofProject.RestartFourCurrentCorePureNormalHessian

@[expose] public section


/-!
# Reduction of the current restart-four core Hessian to its mixed column

The pure tangent and pure normal parts of the actual half-Hessian have
already been identified. This file makes the remaining boundary literal:
the discrepancy from the retained `U²` term is exactly the mixed
normal--fixed-sheet polarization.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourCoreIncrement" => (Fin 4 → ℝ)

set_option maxHeartbeats 6000000

/-- Remove the normal coordinate from a core displacement. -/
def restartFourCurrentCoreTangentPart
    (x : RestartFourCoreDisplacement) : RestartFourCoreDisplacement :=
  x - x 0 • restartFourCurrentCoreNormalBasis

@[simp]
theorem restartFourCurrentCoreTangentPart_apply_zero
    (x : RestartFourCoreDisplacement) :
    restartFourCurrentCoreTangentPart x 0 = 0 := by
  simp [restartFourCurrentCoreTangentPart,
    restartFourCurrentCoreNormalBasis]

theorem restartFourCurrentCore_normal_add_tangentPart
    (x : RestartFourCoreDisplacement) :
    x 0 • restartFourCurrentCoreNormalBasis +
        restartFourCurrentCoreTangentPart x = x := by
  simp [restartFourCurrentCoreTangentPart]

/-- The second Fréchet derivative of the actual core increment. -/
def restartFourCurrentCoreIncrementHessian
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourCoreDisplacement →L[ℝ]
      RestartFourCoreDisplacement →L[ℝ] RestartFourCoreIncrement :=
  fderiv ℝ (fderiv ℝ (restartFourCurrentCoreIncrement d hd)) 0

theorem restartFourCurrentCoreIncrementHessian_symm
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x y : RestartFourCoreDisplacement) :
    restartFourCurrentCoreIncrementHessian d hd x y =
      restartFourCurrentCoreIncrementHessian d hd y x := by
  have h2 : ContDiffAt ℝ 2 (restartFourCurrentCoreIncrement d hd) 0 :=
    (restartFourCurrentCoreIncrement_analyticAt hd).contDiffAt
  exact (h2.isSymmSndFDerivAt (by norm_num)) x y

/-- The sole not-yet-identified part of the core quadratic form. -/
def restartFourCurrentCoreMixedQuadratic
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) : RestartFourCoreIncrement :=
  x 0 • restartFourCurrentCoreIncrementHessian d hd
    restartFourCurrentCoreNormalBasis
    (restartFourCurrentCoreTangentPart x)

/-- Exact polarization decomposition: pure tangent terms vanish, so the
complete quadratic form is its pure normal value plus one mixed term. -/
theorem restartFourCurrentCoreIncrementQuadratic_eq_pureNormal_add_mixed
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) :
    restartFourCurrentCoreIncrementQuadratic d hd x =
      x 0 ^ 2 • restartFourCurrentCoreIncrementQuadratic d hd
        restartFourCurrentCoreNormalBasis +
      restartFourCurrentCoreMixedQuadratic d hd x := by
  let H := restartFourCurrentCoreIncrementHessian d hd
  let e := restartFourCurrentCoreNormalBasis
  let t := restartFourCurrentCoreTangentPart x
  let u := x 0
  have hx : x = u • e + t := by
    symm
    simpa only [u, e, t] using
      restartFourCurrentCore_normal_add_tangentPart x
  have ht0 : t 0 = 0 := by
    simp [t]
  have htQ : (2 : ℝ)⁻¹ • H t t = 0 := by
    simpa only [restartFourCurrentCoreIncrementQuadratic,
      restartFourCurrentCoreIncrementHessian, H] using
      restartFourCurrentCoreIncrementQuadratic_tangent_eq_zero hd t ht0
  have htH : H t t = 0 := by
    have h := congrArg (fun z : RestartFourCoreIncrement ↦ (2 : ℝ) • z) htQ
    simpa using h
  have hsymm : H t e = H e t := by
    simpa only [H, e] using
      restartFourCurrentCoreIncrementHessian_symm hd t e
  change (2 : ℝ)⁻¹ • H x x =
    u ^ 2 • ((2 : ℝ)⁻¹ • H e e) + u • H e t
  rw [hx]
  simp only [map_add, map_smul, add_apply, smul_apply]
  rw [hsymm, htH]
  module

/-- Coefficient form of the preceding exact decomposition. -/
theorem restartFourCurrentCoreIncrementQuadratic_eq_retained_add_mixed
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) :
    restartFourCurrentCoreIncrementQuadratic d hd x =
      x 0 ^ 2 •
        ![restartFourCurrentActualBeta d hd
            (d.qStar, d.alpha d.qStar),
          restartFourCurrentActualQTwo d hd
            (d.qStar, d.alpha d.qStar) 0,
          restartFourCurrentActualQTwo d hd
            (d.qStar, d.alpha d.qStar) 1,
          restartFourCurrentActualQTwo d hd
            (d.qStar, d.alpha d.qStar) 2] +
      restartFourCurrentCoreMixedQuadratic d hd x := by
  rw [restartFourCurrentCoreIncrementQuadratic_eq_pureNormal_add_mixed hd x,
    restartFourCurrentCoreIncrementQuadratic_pureNormal hd]

/-- Vanishing of the one mixed Hessian column eliminates the complete
mixed quadratic discrepancy. -/
theorem restartFourCurrentCoreMixedQuadratic_eq_zero_of_mixedHessian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hmixed : ∀ t : RestartFourCoreDisplacement, t 0 = 0 →
      restartFourCurrentCoreIncrementHessian d hd
        restartFourCurrentCoreNormalBasis t = 0)
    (x : RestartFourCoreDisplacement) :
    restartFourCurrentCoreMixedQuadratic d hd x = 0 := by
  rw [restartFourCurrentCoreMixedQuadratic,
    hmixed (restartFourCurrentCoreTangentPart x) (by simp)]
  simp

/-- Once the mixed column is zero, the actual core increment has precisely
the retained quadratic term and a cubic remainder. -/
theorem restartFourCurrentCoreIncrement_sub_retained_isBigO_cubic_of_mixedHessian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hmixed : ∀ t : RestartFourCoreDisplacement, t 0 = 0 →
      restartFourCurrentCoreIncrementHessian d hd
        restartFourCurrentCoreNormalBasis t = 0) :
    (fun x : RestartFourCoreDisplacement ↦
      restartFourCurrentCoreIncrement d hd x -
        x 0 ^ 2 •
          ![restartFourCurrentActualBeta d hd
              (d.qStar, d.alpha d.qStar),
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 0,
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 1,
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 2]) =O[nhds 0]
      (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 3) := by
  have hquadratic (x : RestartFourCoreDisplacement) :
      restartFourCurrentCoreIncrementQuadratic d hd x =
        x 0 ^ 2 •
          ![restartFourCurrentActualBeta d hd
              (d.qStar, d.alpha d.qStar),
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 0,
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 1,
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 2] := by
    rw [restartFourCurrentCoreIncrementQuadratic_eq_retained_add_mixed hd x,
      restartFourCurrentCoreMixedQuadratic_eq_zero_of_mixedHessian hd hmixed x,
      add_zero]
  simpa only [hquadratic] using
    restartFourCurrentCoreIncrement_sub_quadratic_isBigO_cubic hd

end

end ProofProject
