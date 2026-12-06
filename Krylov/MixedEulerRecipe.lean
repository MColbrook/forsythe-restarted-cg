module

public import Krylov.MixedPhysicalFamily
public import Krylov.SignedEulerControl

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Filter Signed Polynomial
open scoped Topology

/-- The elevated polynomials, core, external nodes with negative multiplier and signed amplitudes
determine the return. The parameter q and displacement −A(e,q) are the same as in the spectral
description. -/
theorem polynomialFamily {m} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (e t : ℝ)
    (near : ∀ᶠ q in 𝓝 t,PhysicalSlice p r B L Z A e q) :
    ForsytheKrylov.SignedEuler.PolynomialFamily (fun q => splitCore B Z (e,q)) (fun q => physicalExternal B (e,q))
      (fun _ => scaleC p r e) (fun q => physicalPhase p e q true) (fun q => physicalPhase r e q false)
      (fun q => nodal (splitRemaining B L (e,q))) t (-A (e,t))
      (fun j => normalized (amplitude j.val) p r B Z ((e,t),A (e,t))) := by
  have now := near.self_of_nhds
  have h := now.physical
  refine ⟨?_,now.P,now.Q,h.coprime,h.cpos,?_,?_,?_,h.centerP,h.centerQ,?_⟩
  · filter_upwards [near] with q hs
    exact ⟨hs.core,hs.external,analyticAt_const,hs.H,hs.physical.monicH,hs.physical.monicP,hs.physical.monicQ,
      hs.physical.factor,hs.physical.negativeLevel⟩
  · intro i j eq
    cases i with
    | inl i => cases j with
      | inl j => exact congrArg Sum.inl (h.inj eq)
      | inr j => exact (h.disjoint i j eq).elim
    | inr i => cases j with
      | inl j => exact (h.disjoint j i eq.symm).elim
      | inr j => exact congrArg Sum.inr (h.externalDistinct eq)
  · intro i; cases i with
    | inl i => exact h.core0 i
    | inr i => exact h.external0 i
  · intro i; cases i with
    | inl i => exact h.coreCenter i
    | inr i => exact h.externalCenter i
  · left; intro i
    cases i with
    | inl i => exact h.phaseRatio false i
    | inr j =>
      rcases mul_pos_iff.mp (h.externalSign j) with pos|neg
      · exact div_pos pos.2 pos.1
      · exact div_pos_of_neg_of_neg neg.2 neg.1

#print axioms polynomialFamily
end KrylovAnalysis.Mixed.Elevation
end
