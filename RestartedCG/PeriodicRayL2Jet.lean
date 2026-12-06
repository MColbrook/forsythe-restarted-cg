module

public import RestartedCG.PeriodicRayL2JetStatement
public import RestartedCG.PeriodicRayRealization
public import RestartedCG.PrescribedPeriodicL2Taylor
public import RestartedCG.PrescribedPeriodicL2Bounds

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

theorem periodicRayL2Jet : PeriodicRayL2Jet := by
  intro X Z _ _ _ _ S f g C F hC hg hTaylor hLip
  classical
  have hRep (x : X) (hx : x ∈ S) :
      ∃ L : X →L[ℝ] PrescribedStateL2 Z,
        ∀ v, (L v : PrescribedPeriodCircle → Z) =ᵐ[volume] fun θ ↦ g x θ v := by
    obtain ⟨M,hM,hn,hc⟩ := hg x hx
    exact prescribedPeriodicL2LinearRealization X Z (g x) M hM hn hc
  let L (x : X) : X →L[ℝ] PrescribedStateL2 Z := if hx : x ∈ S then Classical.choose (hRep x hx) else 0
  have hL (x : X) (hx : x ∈ S) (v : X) :
      (L x v : PrescribedPeriodCircle → Z) =ᵐ[volume] fun θ ↦ g x θ v := by
    simp only [L,dif_pos hx]
    exact Classical.choose_spec (hRep x hx) v
  have hF (x : X) : (F x : PrescribedPeriodCircle → Z) =ᵐ[volume] f x :=
    ContinuousMap.coeFn_toLp volume (f x) (p := 2) (𝕜 := ℝ)
  refine ⟨L,?_,?_⟩
  · exact (prescribedPeriodicL2Taylor X Z S F L
      (fun x θ ↦ f x θ) (fun x θ ↦ g x θ) C hC
      (fun x _ ↦ hF x) hL
      (fun x hx y hy ↦ Filter.Eventually.of_forall (hTaylor x hx y hy))).1
  · intro x hx y hy
    have hN := prescribedPeriodicL2DerivativeDifference X Z (L y) (L x)
      (g y) (g x) (C*‖y-x‖) (mul_nonneg hC (norm_nonneg _)) (hL y hy) (hL x hx)
      (Filter.Eventually.of_forall (hLip x hx y hy))
    exact hN.trans_eq (mul_assoc _ _ _).symm

end ForsytheCG
