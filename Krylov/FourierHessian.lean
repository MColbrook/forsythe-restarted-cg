module
public import Krylov.FourierHessianSelected
public import Krylov.FourierHessianContract
public import Krylov.FourierDerivativeBounds

@[expose] public section
noncomputable section

namespace KrylovAnalysis.FourierHessian
open ForsytheCG ProofProject Set Metric

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-- The strict derivative estimates use the same normalized physical Fourier
profiles as the periodic construction, in the ambient Sobolev and L² norms. -/
theorem prescribedFourierHessian : KrylovTheorems.QuarticFourierHessian := by
  let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
  let X := space
  let normedX : NormedSpace ℝ ↥X := Submodule.normedSpace X
  let completeX : CompleteSpace ↥X := (periodicFirstModeComplete (PeriodicComplexVector 7)
    coordinates.conj gauge).2
  obtain ⟨profiles, hselect, hdata⟩ := selectedRays
  obtain ⟨E₀,E',ψ',z₁,z₂,hE₀,hE',he,hm,hψ,hp,hW,hz,hF,hZero,hInv,hUnique⟩ := hdata
  let H := fun x : Variables X ↦
    prescribedHopfOperator actualField actualCenter d.qStar d.omegaStar profiles x.1 x.2
  let r := supplementDyadic (-350000000)
  have hSmooth (x : Variables X) (hx : x ∈ closedBall 0 r) : ContDiffAt ℝ 2 H x :=
    @hopfOperatorSmooth (↥X) (PeriodicRealVector 7) inferInstance normedX
      inferInstance inferInstance actualField actualCenter d.qStar d.omegaStar profiles E₀ E' ψ' hm
      (fun h θ ↦ he θ h) hψ hp x (centerSmooth (mem_closedBall_zero_iff.mp hx))
      (fun θ s hs ↦ (hF x hx θ s hs).1)
  have hBounds := @FourierDerivativeBounds.forField (↥X) (PeriodicRealVector 7)
    inferInstance normedX completeX inferInstance inferInstance inferInstance
    actualField actualCenter z₁ z₂ d.qStar d.omegaStar profiles E₀ E' ψ'
    hE₀ hE' he hm hψ hp hW hz hF hZero hSmooth
  refine ⟨coordinates,gauge,fun _ ↦ rfl,fun x i ↦ coordinates.conj_apply x i,
    profiles,hselect,fun y hy ↦ hSmooth y (mem_closedBall_zero_iff.mpr hy),
    hBounds.1,hBounds.2,hInv,supplementHopfContractionScalars.1,hUnique⟩

end KrylovAnalysis.FourierHessian

#print axioms KrylovAnalysis.FourierHessian.prescribedFourierHessian
