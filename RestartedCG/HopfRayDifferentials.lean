module

public import RestartedCG.HopfRayDifferentialsStatement

@[expose] public section


namespace ForsytheCG

set_option synthInstance.maxSize 1024 in
set_option backward.isDefEq.respectTransparency false in
theorem hopfRayDifferentials : HopfRayDifferentials := by
  intro X E Z _ _ _ _ _ _ φ φ₁ φ₂ J J₁ J₂ w₀ W₁ x W hφ hφ₁ hJ hJ₁
  have hW : HasFDerivAt W W₁ x := W₁.hasFDerivAt.const_add w₀
  have hA := (hJ.comp x hφ)
  have hB : HasFDerivAt (J₁ ∘ φ) (J₂.comp (φ₁ x)) x := by
    exact @HasFDerivAt.comp ℝ _ X _ _ E _ _ (E →L[ℝ] Z →L[ℝ] Z) _ _
      φ (φ₁ x) x J₁ J₂ hJ₁ hφ
  constructor
  · refine ⟨_,hA.clm_apply hW,?_⟩
    intro v
    change J (φ x) (W₁ v) + J₁ (φ x) (φ₁ x v) (W x) = _
    exact add_comm _ _
  · intro u
    have hv : HasFDerivAt (fun _ : X ↦ W₁ u) (0 : X →L[ℝ] Z) x := hasFDerivAt_const _ _
    let T : X →L[ℝ] Z →L[ℝ] Z := (J₁ (φ x)).comp (φ₂ u) + (J₂.comp (φ₁ x)).flip (φ₁ x u)
    have hC : HasFDerivAt (fun y ↦ J₁ (φ y) (φ₁ y u)) T x :=
      hB.clm_apply (hφ₁ u)
    have hK := (hC.clm_apply hW).add (hA.clm_apply hv)
    let K : X →L[ℝ] Z := (J₁ (φ x) (φ₁ x u)).comp W₁ + T.flip (W x) +
      ((J (φ x)).comp (0 : X →L[ℝ] Z) + ((J₁ (φ x)).comp (φ₁ x)).flip (W₁ u))
    refine ⟨K,?_,?_⟩
    · change HasFDerivAt ((fun y ↦ J₁ (φ y) (φ₁ y u) (W y)) + (fun y ↦ J (φ y) (W₁ u))) K x
      exact hK
    · intro v
      simp only [K,T,ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, Function.comp_def, map_zero]
      abel

end ForsytheCG
