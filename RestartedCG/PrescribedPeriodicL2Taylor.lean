module

public import RestartedCG.PrescribedPeriodicL2TaylorStatement
public import RestartedCG.PrescribedPeriodicL2Bounds

@[expose] public section


open MeasureTheory Filter Metric Set
open scoped Topology

namespace ForsytheCG

theorem prescribedPeriodicL2Taylor : PrescribedPeriodicL2Taylor := by
  intro X Z _ _ _ _ S F L f g C hC hF hL hRem
  let K := Real.sqrt (2*Real.pi)*C
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hC
  have hBound (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
      ‖F y-F x-L x (y-x)‖ ≤ K*‖y-x‖^2 := by
    have hAE : ∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle),
        ‖(F y-F x-L x (y-x)) θ‖ ≤ C*‖y-x‖^2 := by
      filter_upwards [Lp.coeFn_sub (F y-F x) (L x (y-x)), Lp.coeFn_sub (F y) (F x),
        hF y hy,hF x hx,hL x hx (y-x),hRem x hx y hy] with θ hOuter hInner hFy hFx hLx h
      have hEq : (F y-F x-L x (y-x)) θ = f y θ-f x θ-g x θ (y-x) := by
        change (F y-F x-L x (y-x)) θ = (F y-F x) θ-(L x (y-x)) θ at hOuter
        change (F y-F x) θ = (F y) θ-(F x) θ at hInner
        rw [hOuter,hInner,hFy,hFx,hLx]
      rwa [hEq]
    exact (prescribedPeriodicL2Bound Z _ _ (mul_nonneg hC (sq_nonneg _)) hAE).trans_eq
      (mul_assoc _ _ _).symm
  refine ⟨?_,hBound⟩
  intro x hx
  rw [hasFDerivWithinAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let δ := ε/(K+1)
  have hK₁ : 0 < K+1 := by linarith only [hK]
  have hδ : 0 < δ := div_pos hε hK₁
  have hBall : ∀ᶠ y in 𝓝 x, y ∈ ball x δ := ball_mem_nhds x hδ
  have hClose : ∀ᶠ y in 𝓝[S] x, y ∈ ball x δ := hBall.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hClose] with y hy hh
  have hyx : ‖y-x‖ ≤ δ := by simpa only [mem_ball,dist_eq_norm] using (mem_ball.mp hh).le
  have hMult : ‖y-x‖*(K+1) ≤ ε := (le_div_iff₀ hK₁).1 hyx
  have hLin : K*‖y-x‖ ≤ ε := by linarith only [hMult,norm_nonneg (y-x)]
  apply (hBound x hx y hy).trans
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hLin (norm_nonneg _)

end ForsytheCG
