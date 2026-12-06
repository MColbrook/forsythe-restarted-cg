module

public import RestartedCG.PeriodicRayProfilesStatement
public import RestartedCG.PeriodicRayRealization

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

theorem periodicRayProfiles : PeriodicRayProfiles := by
  classical
  intro X Z _ _ _ _ _ S f L hF hL hInt hCap
  let F (x : X) : C(PrescribedPeriodCircle,Z) :=
    if hx : x ∈ S then
      ⟨fun θ ↦ ∫ s in (0 : ℝ)..1, f x θ s,continuousUnitIntervalProfile Z (f x) (hF x hx)⟩
    else 0
  let G := fun x θ ↦ ∫ s in (0 : ℝ)..1, L x θ s
  refine ⟨F,G,?_,fun _ _ _ ↦ rfl,?_⟩
  · intro x hx θ
    simp only [F,dif_pos hx,ContinuousMap.coe_mk]
  · intro x hx
    obtain ⟨M,hM,hBound⟩ := hCap x hx
    refine ⟨M,hM,?_,?_⟩
    · intro θ
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := 0) (b := 1)
        (f := L x θ) (fun s hs ↦ hBound θ s (by
          simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs))
      simpa only [G,sub_zero,abs_one,mul_one] using h
    · intro v
      have h := continuousUnitIntervalProfile Z (fun θ s ↦ L x θ s v) (hL x hx v)
      have he : (fun θ ↦ G x θ v) = fun θ ↦ ∫ s in (0 : ℝ)..1, L x θ s v := by
        funext θ
        let A := ContinuousLinearMap.apply ℝ Z v
        exact (A.intervalIntegral_comp_comm (hInt x hx θ)).symm
      rwa [he]

end ForsytheCG
