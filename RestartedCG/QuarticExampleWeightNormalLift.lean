module

public import RestartedCG.QuarticExampleWeightNormalLiftStatement
public import RestartedCG.QuarticExampleLiteralFixedSheet
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedWeightNormalLiftDerivative : PrescribedWeightNormalLiftDerivative := by
  intro d q a p c A h w ξ Δ decoder hC hSlope hP hΔ hPQ hA₀ hA hh₀ hh hmodel hrec
  let δ := prescribedCoreWeightVariation d q a p c
  have hw (j : Fin 6) : HasDerivAt (fun t ↦ w t (rawCoreIndex j)) (δ j) 0 := by
    have hd : A 0 j * Δ.eval (ξ j) ≠ 0 := by rw [hA₀]; exact mul_ne_zero (hP j) (hΔ j)
    have hdRaw := ((hh.mul_const (ξ j - a)).div ((hA j).mul_const (Δ.eval (ξ j))) hd)
      |>.congr_of_eventuallyEq (hmodel j)
    apply hdRaw.congr_deriv
    have hW : w 0 (rawCoreIndex j) =
        restartFourC * (ξ j - a) / (restartFourP.eval (ξ j) * Δ.eval (ξ j)) := by
      have h := (hmodel j).eq_of_nhds
      simpa only [hh₀, hA₀] using h
    have hactual : w 0 (rawCoreIndex j) = restartFourWeightP d q a j := by
      apply Eq.trans hW
      have hprod : restartFourP.eval (ξ j) * (restartFourQ q).eval (ξ j) = restartFourC := hPQ j
      change restartFourC * (ξ j - a) / (restartFourP.eval (ξ j) * Δ.eval (ξ j)) =
        (ξ j - a) * (restartFourQ q).eval (ξ j) / Δ.eval (ξ j)
      rw [← hprod]
      field_simp [hP j, hΔ j]
      <;> ring
    change (c * (ξ j - a) * (A 0 j * Δ.eval (ξ j)) -
        h 0 * (ξ j - a) * (p.eval (ξ j) * Δ.eval (ξ j))) /
        (A 0 j * Δ.eval (ξ j)) ^ 2 = _
    rw [hh₀, hA₀]
    change _ = restartFourWeightP d q a j *
      (c / restartFourC - p.eval (ξ j) / restartFourP.eval (ξ j))
    rw [← hactual, hW]
    field_simp [hC, hP j, hΔ j]
    <;> ring
  refine ⟨hw, fun i ↦ ?_⟩
  let r (t : ℝ) := decoder (w t) 0
  have hr : HasDerivAt r (δ 0 / prescribedChartSlopeValue d q) 0 := by
    exact ((hw 0).sub_const (restartFourWeightP d q 0 0)).div_const _
  let j : Fin 6 := i.succ.castAdd 1
  have hBase : HasDerivAt (fun t ↦ restartFourWeightP d q t j) (prescribedCoreWeightSlope d j q) a := by
    let Js := (restartFourQ q).eval (ξ j)
    have hA := (((hasDerivAt_const a (ξ j)).sub (hasDerivAt_id a)).mul_const Js).div_const (Δ.eval (ξ j))
    change HasDerivAt (fun t ↦ (ξ j - t) * Js / Δ.eval (ξ j)) (-Js / Δ.eval (ξ j)) a
    simpa [id] using hA
  have hD := (hw j).sub (hBase.comp_of_eq 0 hr hrec.symm)
  have hfun : (fun t ↦ decoder (w t) (prescribedCoreNormalChartIndex i)) =
      (fun t ↦ w t (rawCoreIndex j) - restartFourWeightP d q (r t) j) := by
    funext t
    fin_cases i <;> rfl
  rw [hfun]
  apply hD.congr_deriv
  change δ j - prescribedCoreWeightSlope d j q * (δ 0 / prescribedChartSlopeValue d q) =
    δ j - (prescribedCoreWeightSlope d j q / prescribedChartSlopeValue d q) * δ 0
  ring

end ForsytheCG
