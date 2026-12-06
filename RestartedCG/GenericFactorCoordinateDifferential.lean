module

public import RestartedCG.GenericFactorCoordinateDifferentialStatement

@[expose] public section


namespace RestartedCG

open Polynomial Filter
open scoped Topology

theorem genericFactorCoordinateDifferential : GenericFactorCoordinateDifferential := by
  intro D DPlus H J Ccurve Ucurve P Q p q dH Δ a dC dU dd S hD₀ hDPlus₀ hU₀ hJ₀
    hC hU hD hDPlus hH hJ hFactor
  apply Polynomial.funext
  intro x
  have hLeft : HasDerivAt (fun t ↦ (D t).eval x * (DPlus t).eval x) (S.eval x) 0 := by
    refine ((hD x).mul (hDPlus x)).congr_deriv ?_
    simp only [hD₀, hDPlus₀, S, eval_add, eval_mul]
    ring
  have hRight : HasDerivAt (fun t ↦ Ccurve t + Δ.eval x * (H t).eval x + Ucurve t * (J t).eval x)
      ((C dC + Δ * dH + C dU * dd).eval x) 0 := by
    refine ((hC.add ((hH x).const_mul _)).add (hU.mul (hJ x).hasDerivAt)).congr_deriv ?_
    simp only [hU₀, hJ₀, eval_add, eval_mul, eval_C, zero_mul, add_zero]
  have hE : (fun t ↦ Ccurve t + Δ.eval x * (H t).eval x + Ucurve t * (J t).eval x) =ᶠ[𝓝 0]
      (fun t ↦ (D t).eval x * (DPlus t).eval x) := by
    filter_upwards [hFactor] with t ht
    have hh := congrArg (fun F : ℝ[X] ↦ F.eval x) ht
    simpa only [eval_mul, eval_add, eval_C] using hh.symm
  exact hLeft.unique (hRight.congr_of_eventuallyEq hE.symm)

end RestartedCG
