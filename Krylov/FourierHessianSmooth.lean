module
public import Krylov.CompactSuperposition
public import Krylov.FourierHessianOperator

@[expose] public section
noncomputable section

namespace KrylovAnalysis.FourierHessian
open ForsytheCG ProofProject Set Filter MeasureTheory
open scoped Topology ContDiff
variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Twice continuous differentiability of the actual periodic residual, as a
map into L². Only the field along the compact ray and the equilibrium curve
at the given parameter are used. -/
theorem hopfOperatorSmooth (G : ℝ → Z → Z) (z : ℝ → Z) (q omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z)
    (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
    (E' : X →L[ℝ] PrescribedStateL2 Z) (ψ' : PrescribedStateL2 Z)
    (hm : Continuous profiles.mode)
    (he : ∀ h θ, E₀ h θ = profiles.perturbation h θ)
    (hmode : (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative)
    (hpert : ∀ h, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h)
    (x : Variables X) (hz : ContDiffAt ℝ 2 z (q+x.1.2.1))
    (hG : ∀ θ : PrescribedPeriodCircle, ∀ s ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ 3 (Function.uncurry G)
        (q+x.1.2.1, z (q+x.1.2.1)+(s*x.2) • (profiles.mode θ+profiles.perturbation x.1.1 θ))) :
    ContDiffAt ℝ 2 (fun y : Variables X ↦ prescribedHopfOperator G z q omega profiles y.1 y.2) x := by
  let v := inputs ⟨profiles.mode,hm⟩ E₀
  let f := pointValue G z q
  have hs := inputsSmooth ⟨profiles.mode,hm⟩ E₀
  have hf (k : K) : ContDiffAt ℝ (2 : ℕ) f (v x k) := by
    apply pointValueSmooth _ _ _ _ hz
    change ContDiffAt ℝ 3 (Function.uncurry G)
      (q+x.1.2.1,z (q+x.1.2.1)+(k.2.1*x.2) • (profiles.mode k.1+E₀ x.1.1 k.1))
    rw [he]
    exact hG k.1 k.2.1 k.2.property
  let g := fun y ↦ CompactSuperposition.post f (v y)
  have hg : ContDiffAt ℝ 2 g x := (CompactSuperposition.contDiffAt_post 2 hf).comp x hs.contDiffAt
  apply hopfOperatorOfProfile G z q omega profiles E₀ E' ψ' hm he hmode hpert x g hg
  let S := {i : Inputs Z | ContDiffAt ℝ (2 : ℕ) f i}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr (fun i hi ↦
    (show ContDiffAt ℝ (2 : ℕ) f i from hi).eventually (by decide))
  have hopen := ContinuousMap.isOpen_setOfPred_range_subset (X := K) hS
  have hr : range ⇑(v x) ⊆ S := by rintro _ ⟨k,rfl⟩; exact hf k
  filter_upwards [hs.continuous.continuousAt.eventually (hopen.mem_nhds hr)] with y hy
  intro k
  exact CompactSuperposition.post_apply (fun j ↦
    (show ContDiffAt ℝ (2 : ℕ) f (v y j) from hy ⟨j,rfl⟩).continuousAt) k

end KrylovAnalysis.FourierHessian

#print axioms KrylovAnalysis.FourierHessian.hopfOperatorSmooth
