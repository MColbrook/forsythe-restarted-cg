module

public import RestartedCG.LiteralRayFromJointDerivativeStatement

@[expose] public section


namespace ForsytheCG

theorem literalRayFromJointDerivative : LiteralRayFromJointDerivative := by
  intro Z _ _ G z q μ v L hG
  have hConst : HasFDerivAt (fun _ : Z ↦ q+μ) (0 : Z →L[ℝ] ℝ) v := hasFDerivAt_const _ _
  have hShift : HasFDerivAt (fun w : Z ↦ z (q+μ)+w) (ContinuousLinearMap.id ℝ Z) v :=
    (hasFDerivAt_id v).const_add _
  have hProd : HasFDerivAt (fun w : Z ↦ (q+μ,z (q+μ)+w)) (ContinuousLinearMap.inr ℝ ℝ Z) v :=
    hConst.prodMk hShift
  exact (hG.comp v hProd).fderiv

end ForsytheCG
