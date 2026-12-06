module

public import RestartedCG.QuarticExampleDerivativesStatement
public import RestartedCG.QuarticExampleContractions

@[expose] public section


namespace ForsytheCG

theorem prescribedHopfDerivativeContraction : PrescribedHopfDerivativeContraction := by
  intro E F _ _ _ _ _ H D₀ Du Dε Duu Duε
  dsimp only
  intro hD hzero hDu₀ hε hDu huu huε
  let r := prescribedHopfRadius
  let e := prescribedAmplitude
  let S := Metric.closedBall (0 : E) r
  let I := Set.Icc (0 : ℝ) e
  let C := supplementDyadic 70000000
  have he : 0 < e := zpow_pos (by norm_num) _
  have hC : 0 < C := zpow_pos (by norm_num) _
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hC.le) he.le
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, he.le⟩
  have heI : e ∈ I := ⟨he.le, le_rfl⟩
  have h0S : (0 : E) ∈ S := Metric.mem_closedBall_self hr
  have hSc : Convex ℝ S := convex_closedBall _ _
  have hIc : Convex ℝ I := convex_Icc _ _
  have hH0 : ‖H 0 e‖ ≤ C * e := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun a ha ↦ (hε a ha).1) (fun a ha ↦ (hε a ha).2) hIc h0I heI
    simpa [hzero, Real.norm_eq_abs, abs_of_pos he] using h
  have hDamp : ‖Du 0 e - D₀.toContinuousLinearMap‖ ≤ C * e := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun a ha ↦ (huε a ha).1) (fun a ha ↦ (huε a ha).2) hIc h0I heI
    simpa [hDu₀, Real.norm_eq_abs, abs_of_pos he] using h
  have hDef (u : E) (hu : u ∈ S) :
      ‖Du u e - D₀.toContinuousLinearMap‖ ≤ C * (r + e) := by
    have hu' : ‖u‖ ≤ r := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun a ha ↦ (huu a ha).1) (fun a ha ↦ (huu a ha).2) hSc h0S hu
    calc
      _ = ‖(Du u e - Du 0 e) + (Du 0 e - D₀.toContinuousLinearMap)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖Du u e - Du 0 e‖ + ‖Du 0 e - D₀.toContinuousLinearMap‖ := norm_add_le _ _
      _ ≤ C * ‖u‖ + C * e := add_le_add (by simpa using h) hDamp
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hu' hC.le) le_rfl
  apply prescribedHopfNewtonContraction E F H D₀ hD hH0
  intro u v hu hv
  have huS : u ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
  have hvS : v ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hv
  let H' (x : E) := H x e - D₀ x
  have hderiv (x : E) (hx : x ∈ S) :
      HasFDerivWithinAt H' (Du x e - D₀.toContinuousLinearMap) S x :=
    (hDu x hx).sub D₀.toContinuousLinearMap.hasFDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hDef hSc hvS huS
  have heq : H' u - H' v = H u e - H v e - D₀ (u - v) := by
    dsimp only [H']
    rw [map_sub]
    abel
  rw [heq] at h
  exact h

end ForsytheCG