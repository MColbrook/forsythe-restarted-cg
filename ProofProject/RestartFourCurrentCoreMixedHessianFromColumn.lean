module

public import ProofProject.RestartFourCurrentCoreMixedHessianReduction

@[expose] public section


/-!
# From fixed-sheet normal-column rigidity to the mixed jet

This is the analytic differentiation step implicit in the Hadamard-division
argument of the two-restart expansion. It isolates the remaining spectral input from the
now-complete Taylor bookkeeping: the core normal column must equal the
identity column at every nearby point of the fixed sheet, not only at the
certified critical point.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourCoreIncrement" => (Fin 4 → ℝ)

set_option maxHeartbeats 6000000

/-- Local form of the first-order normal identity along the full
fixed sheet. Since `restartFourCurrentCoreIncrement` has the identity part
removed, its normal column is zero. -/
def RestartFourCurrentCoreNormalColumnStable
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) : Prop :=
  ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
    x 0 = 0 →
      (fderiv ℝ (restartFourCurrentCoreIncrement d hd) x)
        restartFourCurrentCoreNormalBasis = 0

/-- Differentiating the stable normal column in a fixed-sheet tangent
direction kills the sole mixed Hessian column. -/
theorem restartFourCurrentCoreIncrementHessian_mixed_eq_zero_of_columnStable
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hstable : RestartFourCurrentCoreNormalColumnStable d hd)
    (t : RestartFourCoreDisplacement) (ht : t 0 = 0) :
    restartFourCurrentCoreIncrementHessian d hd
      restartFourCurrentCoreNormalBasis t = 0 := by
  let f := restartFourCurrentCoreIncrement d hd
  let D := fderiv ℝ f
  let H := fderiv ℝ D 0
  let e := restartFourCurrentCoreNormalBasis
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • t
  have hf2 : ContDiffAt ℝ 2 f 0 :=
    (restartFourCurrentCoreIncrement_analyticAt hd).contDiffAt
  have hD1 : ContDiffAt ℝ 1 D 0 := by
    exact hf2.fderiv_right (m := 1) (by norm_num)
  have hline : HasDerivAt line t 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const t
  have hlineZero : line 0 = 0 := by simp [line]
  have hDline : HasDerivAt (fun s ↦ D (line s)) (H t) 0 := by
    exact hD1.differentiableAt (by norm_num)
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
  have he : HasDerivAt (fun _ : ℝ ↦ e)
      (0 : RestartFourCoreDisplacement) 0 := hasDerivAt_const 0 e
  have hcolumn : HasDerivAt (fun s ↦ D (line s) e) (H t e) 0 := by
    simpa using hDline.clm_apply he
  have hlineTendsto : Tendsto line (nhds 0) (nhds 0) := by
    simpa only [hlineZero] using hline.continuousAt.tendsto
  have hevent : (fun s ↦ D (line s) e) =ᶠ[nhds 0]
      fun _ ↦ (0 : RestartFourCoreIncrement) := by
    filter_upwards [hlineTendsto.eventually hstable] with s hs
    exact hs (by simp [line, ht])
  have hzero : HasDerivAt (fun s ↦ D (line s) e) 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ))
      (0 : RestartFourCoreIncrement)).congr_of_eventuallyEq hevent
  have hte : H t e = 0 := hcolumn.unique hzero
  calc
    restartFourCurrentCoreIncrementHessian d hd e t =
        restartFourCurrentCoreIncrementHessian d hd t e :=
      restartFourCurrentCoreIncrementHessian_symm hd e t
    _ = 0 := by
      change H t e = 0
      exact hte

/-- The nearby fixed-sheet normal-column identity closes the complete
zero-external weighted Taylor remainder. -/
theorem restartFourCurrentCoreIncrement_sub_retained_isBigO_cubic_of_columnStable
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hstable : RestartFourCurrentCoreNormalColumnStable d hd) :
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
  apply restartFourCurrentCoreIncrement_sub_retained_isBigO_cubic_of_mixedHessian
    hd
  intro t ht
  exact restartFourCurrentCoreIncrementHessian_mixed_eq_zero_of_columnStable
    hd hstable t ht

end

end ProofProject
