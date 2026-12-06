module

public import RestartedCG.PrescribedEuclideanJacobianTransferStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1000000 in
theorem prescribedEuclideanJacobianTransfer : PrescribedEuclideanJacobianTransfer := by
  unfold PrescribedEuclideanJacobianTransfer
  intro E Z T
  let C₁ : (E →L[ℝ] E) →L[ℝ] (Z →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ Z E E).flip T.symm.toContinuousLinearMap
  let C₂ : (Z →L[ℝ] E) →L[ℝ] (Z →L[ℝ] Z) :=
    ContinuousLinearMap.compL ℝ Z E Z T.toContinuousLinearMap
  let H := C₂.comp C₁
  refine ⟨H,fun _ _ ↦ rfl,?_⟩
  intro d z q μ p G m J hm
  let f := fun x : Z ↦ z p+T.symm x
  have hF : HasFDerivAt f T.symm.toContinuousLinearMap 0 :=
    (T.symm.toContinuousLinearMap.hasFDerivAt).const_add (z p)
  have h₀ : f 0 = z p := by simp [f]
  have hM : HasFDerivAt m J (f 0) := by rw [h₀]; exact hm.hasFDerivAt
  have hComp := T.toContinuousLinearMap.hasFDerivAt.comp 0 (hM.comp 0 hF)
  have hFunction : (T.toContinuousLinearMap ∘ (m ∘ f)) = prescribedTranslatedField G (T ∘ z) q μ := by
    funext x
    change T (m (z p+T.symm x)) = T (m (T.symm (T (z p)+x)))
    rw [map_add,T.symm_apply_apply]
  have hEq := hComp.fderiv
  rw [hFunction] at hEq
  exact hEq

end ForsytheCG
