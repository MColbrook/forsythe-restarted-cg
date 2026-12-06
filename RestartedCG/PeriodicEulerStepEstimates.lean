module

public import RestartedCG.PeriodicEulerStepEstimatesStatement

@[expose] public section


namespace ForsytheCG

theorem periodicEulerStepEstimates : PeriodicEulerStepEstimates := by
  intro E _ _ U G γ r M tube F x t h C hx hC hh hh1 hF hDF
  have hp : γ t ∈ Metric.closedBall (γ t) r := Metric.mem_closedBall_self
    (dist_nonneg.trans (Metric.mem_closedBall.1 hx))
  have hState : ‖G x - G (γ t)‖ ≤ M * ‖x - γ t‖ :=
    tube.state_lipschitz t x (γ t) hx hp
  have hJac : ‖fderiv ℝ G x - fderiv ℝ G (γ t)‖ ≤ M * ‖x - γ t‖ :=
    tube.derivative_lipschitz t x (γ t) hx hp
  let dF := fderiv ℝ F x
  let dG := fderiv ℝ G x
  let a := fderiv ℝ G (γ t)
  have hGG : ‖dG‖ ≤ M := tube.derivative_bound t x hx
  let eF := F x - (x + h • G x)
  let eγ := γ (t + h) - (γ t + h • G (γ t))
  have hγ : ‖eγ‖ ≤ M ^ 2 * h ^ 2 := by
    simpa only [eγ, sub_add_eq_sub_sub] using tube.euler_defect t h
  have hn1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨?_, ?_, ?_⟩
  · have hid : F x - γ (t + h) =
        (x - γ t + h • (G x - G (γ t))) + (eF - eγ) := by
      dsimp [eF, eγ]
      rw [smul_sub]
      abel
    calc
      ‖F x - γ (t + h)‖ ≤ ‖x - γ t + h • (G x - G (γ t))‖ + ‖eF - eγ‖ := by
        rw [hid]
        exact norm_add_le _ _
      _ ≤ (‖x - γ t‖ + ‖h • (G x - G (γ t))‖) + (‖eF‖ + ‖eγ‖) :=
        add_le_add (norm_add_le _ _) (norm_sub_le _ _)
      _ ≤ (‖x - γ t‖ + h * (M * ‖x - γ t‖)) + (C * h ^ 2 + M ^ 2 * h ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hState hh)) (add_le_add hF hγ)
      _ = _ := by ring
  · have hid : dF = (1 + h • dG) + (dF - (1 + h • dG)) := by abel
    have hh2 : h ^ 2 ≤ h := by
      have := mul_le_mul_of_nonneg_left hh1 hh
      simpa only [mul_one, pow_two] using this
    change ‖dF‖ ≤ _
    calc
      ‖dF‖ ≤ ‖1 + h • dG‖ + ‖dF - (1 + h • dG)‖ := by
        conv_lhs => rw [hid]
        exact norm_add_le _ _
      _ ≤ (‖(1 : E →L[ℝ] E)‖ + ‖h • dG‖) + C * h ^ 2 :=
        add_le_add (norm_add_le _ _) hDF
      _ ≤ (1 + h * M) + C * h := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add (add_le_add hn1 (mul_le_mul_of_nonneg_left hGG hh))
          (mul_le_mul_of_nonneg_left hh2 hC)
      _ = _ := by ring
  · have hid : dF - (1 + h • a) =
        h • (dG - a) + (dF - (1 + h • dG)) := by rw [smul_sub]; abel
    change ‖dF - (1 + h • a)‖ ≤ _
    rw [hid]
    calc
      ‖h • (dG - a) + (dF - (1 + h • dG))‖ ≤
          ‖h • (dG - a)‖ + ‖dF - (1 + h • dG)‖ := norm_add_le _ _
      _ ≤ h * (M * ‖x - γ t‖) + C * h ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add (mul_le_mul_of_nonneg_left hJac hh) hDF
      _ = _ := by ring

end ForsytheCG
