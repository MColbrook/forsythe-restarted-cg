module

public import RestartedCG.QuarticExampleWeightedEigenbranchStatement
public import RestartedCG.QuarticExampleScalarEigenbranch
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

private theorem prescribedLogMassScale_smul (c : Fin 2 → ℝ) (r : ℂ) (v : PrescribedComplexState) :
    prescribedLogMassScale c (r • v) = r • prescribedLogMassScale c v := by
  apply WithLp.ofLp_injective 2
  funext j
  change (if j = 5 then (c 0 : ℂ) * (r * WithLp.ofLp v j)
    else if j = 6 then (c 1 : ℂ) * (r * WithLp.ofLp v j)
    else r * WithLp.ofLp v j) =
      r * (if j = 5 then (c 0 : ℂ) * WithLp.ofLp v j
        else if j = 6 then (c 1 : ℂ) * WithLp.ofLp v j else WithLp.ofLp v j)
  by_cases hj : j = 5
  · simp only [hj, if_true]
    ring
  · by_cases hj' : j = 6
    · simp only [hj', if_neg (by decide : (6 : Fin 7) ≠ 5), if_true]
      ring
    · simp only [if_neg hj, if_neg hj']

theorem prescribedWeightedEigenbranch : PrescribedWeightedEigenbranch := by
  intro d hd L J
  dsimp only
  intro hL hCoord hCL hConj
  obtain ⟨sigma, omega, V, ds, dw, dV, hs0, hw0, hs, hw, hV, hds, hVisible, hEigen⟩ :=
    prescribedScalarEigenbranch d hd
  let c (μ : ℝ) := d.amplitude (d.qStar + μ)
  let Vmass (μ : ℝ) := prescribedLogMassScale (c μ) (V μ)
  have hc : DifferentiableAt ℝ c 0 := by
    obtain ⟨_, _, _, hAmp, _, _, hq, _⟩ := hd
    have hA : DifferentiableAt ℝ d.amplitude (d.qStar + 0) := by
      rw [add_zero]
      exact (hAmp d.qStar hq).differentiableAt
    exact hA.comp 0 (by fun_prop)
  let T := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℂ)
  have hCj (j : Fin 2) : DifferentiableAt ℝ (fun μ ↦ c μ j) 0 := by
    exact differentiableAt_pi.mp hc j
  have hVj (j : Fin 7) : DifferentiableAt ℝ (fun μ ↦ WithLp.ofLp (V μ) j) 0 := by
    exact (ContinuousLinearMap.proj (R := ℝ) j).differentiableAt.comp 0
      (T.differentiableAt.comp 0 hV.differentiableAt)
  have hProduct (g : Fin 2) (j : Fin 7) :
      DifferentiableAt ℝ (fun μ ↦ (c μ g : ℂ) * WithLp.ofLp (V μ) j) 0 := by
    have h := (hCj g).smul (hVj j)
    change DifferentiableAt ℝ (fun μ ↦ c μ g • WithLp.ofLp (V μ) j) 0 at h
    simpa only [Complex.real_smul] using h
  have hMass : DifferentiableAt ℝ Vmass 0 := by
    apply T.symm.differentiableAt.comp 0
    apply differentiableAt_pi.mpr
    intro j
    by_cases hj : j = 5
    · simpa only [hj, if_true] using hProduct 0 5
    · by_cases hj' : j = 6
      · simpa only [hj', if_neg (by decide : (6 : Fin 7) ≠ 5), if_true]
          using hProduct 1 6
      · simpa only [if_neg hj, if_neg hj'] using hVj j
  let W (μ : ℝ) := L μ (Vmass μ)
  have hW := hL.hasDerivAt.clm_apply hMass.hasDerivAt
  refine ⟨sigma, omega, W, ds, dw, _, hs0, hw0, hs, hw, hW, hds, ?_, ?_⟩
  · rw [show WithLp.ofLp (W 0) 0 = WithLp.ofLp (Vmass 0) 0 from hCoord _]
    exact hVisible
  · filter_upwards [hCL, hConj, hEigen] with μ hLμ hJμ hVμ
    change J μ (L μ (prescribedLogMassScale (c μ) (V μ))) =
      ((sigma μ : ℂ) + (omega μ : ℂ) * Complex.I) • L μ (prescribedLogMassScale (c μ) (V μ))
    rw [hJμ, hVμ, prescribedLogMassScale_smul, hLμ]

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightedEigenbranch
