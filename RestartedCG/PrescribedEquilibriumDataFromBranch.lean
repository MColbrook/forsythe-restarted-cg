module

public import RestartedCG.PrescribedEquilibriumDataFromBranchStatement
public import RestartedCG.EquilibriumBranchDifferentials
public import RestartedCG.QuarticExampleEquilibrium

@[expose] public section


open Set
open scoped ContDiff

namespace ForsytheCG

set_option maxHeartbeats 1300000 in
theorem prescribedEquilibriumDataFromBranch : PrescribedEquilibriumDataFromBranch := by
  intro E _ _ _ G z qstar U B₀ D P₀ r I J hU hI hB hLeft hBranch
  let z₁ := deriv z
  let z₂ := deriv z₁
  let J₁ := fun q ↦ ((fderiv ℝ (fderiv ℝ G) (q,z q)) (1,z₁ q)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hDer (q : ℝ) (hq : q ∈ U) : HasDerivAt z (z₁ q) q :=
    (hBranch q hq).2.2.1.differentiableAt.hasDerivAt
  have hDer₂ (q : ℝ) (hq : q ∈ U) : HasDerivAt z₁ (z₂ q) q :=
    ((hBranch q hq).2.2.1.deriv).differentiableAt.hasDerivAt
  have hB' := equilibriumBranchDifferentials E G z z₁ z₂ U D hU
    ((zpow_pos (by norm_num : (0 : ℝ) < 2) (3000010 : ℤ)).le)
    (fun q hq ↦ ⟨(hBranch q hq).1,(hBranch q hq).2.1,hDer q hq,hDer₂ q hq,(hBranch q hq).2.2.2⟩)
  have hBounds := prescribedEquilibriumContinuation E qstar J J₁ B₀ z₁ z₂ hB hLeft
    (fun q hq ↦ (hB' q (hI hq)).1) (fun q hq ↦ (hB' q (hI hq)).2.1)
    (fun q hq ↦ (hB' q (hI hq)).2.2.1) (fun q hq ↦ (hB' q (hI hq)).2.2.2)
  refine ⟨z₁,z₂,J₁,fun q hq ↦ ⟨hDer q (hI hq),hDer₂ q (hI hq),
    (hB' q (hI hq)).1,(hBounds q hq).2⟩⟩

end ForsytheCG
