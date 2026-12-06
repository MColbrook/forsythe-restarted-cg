module

public import RestartedCG.ReturnDerivativeStatement

@[expose] public section


open Asymptotics Filter
open scoped Topology

namespace ForsytheCG

theorem squareZeroReturnDerivative : SquareZeroReturnDerivative.{u,v} := by
  intro E F _ _ _ _ s p G b g' b' D hu hp hG hb hO hFactor
  let f : E → F := fun x ↦ b (G x) - b x
  have hfp : f p = 0 := by simp [f, hp]
  have hbG : HasFDerivAt b b' (G p) := by simpa only [hp] using hb
  have hDerivative : HasFDerivAt f (b'.comp g' - b') p := (hbG.comp p hG).sub hb
  have hSmall : (fun x ↦ f x) =o[𝓝[s] p] (fun x ↦ x - p) :=
    hO.trans_isLittleO
      ((isLittleO_pow_sub_sub p (by decide : 1 < (2 : ℕ))).mono nhdsWithin_le_nhds)
  have hZero : HasFDerivWithinAt f (0 : E →L[ℝ] F) s p := by
    rw [hasFDerivWithinAt_iff_isLittleO]
    simpa only [hfp, sub_zero, ContinuousLinearMap.zero_apply] using hSmall
  have hDiff := hu.eq hDerivative.hasFDerivWithinAt hZero
  let N := g' - ContinuousLinearMap.id ℝ E
  have hCancel (x : E) : b' (N x) = 0 := by
    have h := DFunLike.congr_fun hDiff x
    simpa [N, map_sub] using h
  refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ?_⟩
  · simpa [N] using hCancel x
  change N ^ 2 = 0
  rw [pow_two]
  apply ContinuousLinearMap.ext
  intro x
  change N (N x) = 0
  have h := DFunLike.congr_fun hFactor (N x)
  change N (N x) = D (b' (N x)) at h
  rw [h, hCancel, map_zero]

theorem cubeZeroBlockDerivative : CubeZeroBlockDerivative.{u,v} := by
  intro E F _ _ _ _ A B N hA hN
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
  apply ContinuousLinearMap.ext
  intro x
  change N (N (N x)) = (0, 0)
  simp only [hN, map_zero, add_zero]
  have h := DFunLike.congr_fun hA (A x.1 + B x.2)
  rw [pow_two] at h
  change A (A (A x.1 + B x.2)) = 0 at h
  rw [h]

end ForsytheCG
