module

public import RestartedCG.BareNeutralCoreMultiplierJetStatement
public import RestartedCG.BareFullReturnAnalyticAtCore
public import RestartedCG.GenericNegativeNeutralMultiplierJet
public import RestartedCG.CanonicalEnergyChangeFlatness

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareNeutralCoreMultiplierJet : BareNeutralCoreMultiplierJet := by
  intro s ξ η h w a c Ccurve Ucurve H dC dU dH Δ dd w₁ P Q M L
    hc hNeutral hν₀ hC₀ hU₀ hw hC hU hH hlocal
  let ν (t : ℝ) := canonicalMonicEnergy s ξ (w t)
  let B (t : ℝ) := (∑ i, w t i * (dd.eval (ξ i))^2) / Ccurve t
  have hCne : ∀ᶠ t in 𝓝 (0 : ℝ), Ccurve t ≠ 0 :=
    hC.continuousAt.eventually (compl_singleton_mem_nhds_iff.mpr (by rw [hC₀]; exact hc.ne'))
  have hνEq : ν =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ Ccurve t - (Ucurve t)^2 * B t) := by
    filter_upwards [hlocal,hCne] with t ht htC
    obtain ⟨hdet,hν,hMass,hCenergy,hFactor⟩ := ht
    have hVar := canonicalSignedVariance s ξ (w t) hdet hν
    change (∑ i, w t i * ((P t).eval (ξ i) * (Q t).eval (ξ i) -
      canonicalMonicEnergy s ξ (w₁ t))^2) =
        canonicalMonicEnergy s ξ (w₁ t) *
          (canonicalMonicEnergy s ξ (w₁ t) * (∑ i, w t i) - ν t) at hVar
    rw [hMass, hCenergy, mul_one] at hVar
    have hDef (i : Fin (s+2)) : (P t).eval (ξ i) * (Q t).eval (ξ i) - Ccurve t =
        Ucurve t * dd.eval (ξ i) := by
      have hh := congrArg (fun F : ℝ[X] ↦ F.eval (ξ i)) hFactor
      have hz : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
      simp only [eval_mul, eval_add, eval_C, hz, zero_mul, add_zero] at hh
      linarith only [hh]
    simp only [hDef, mul_pow] at hVar
    have hSc :
        (∑ i, w t i * ((Ucurve t)^2 * (dd.eval (ξ i))^2)) =
          (Ucurve t)^2 * ∑ i, w t i * (dd.eval (ξ i))^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hSc] at hVar
    dsimp only [B]
    field_simp [htC]
    linear_combination hVar
  have hSum : AnalyticAt ℝ (fun t ↦ ∑ i, w t i * (dd.eval (ξ i))^2) 0 :=
    Finset.univ.analyticAt_fun_sum (fun i _ ↦ ((analyticAt_pi_iff.mp hw) i).mul analyticAt_const)
  have hB : DifferentiableAt ℝ B 0 :=
    hSum.differentiableAt.div hC.differentiableAt (by rw [hC₀]; exact hc.ne')
  have hSq : HasDerivAt (fun t ↦ (Ucurve t)^2 * B t) 0 0 := by
    have hh := (hU.pow 2).mul hB.hasDerivAt
    change HasDerivAt (fun t ↦ (Ucurve t)^2 * B t) _ 0 at hh
    simpa [hU₀] using hh
  have hνDeriv : HasDerivAt ν dC 0 := by
    have hh := (hC.sub hSq).congr_of_eventuallyEq hνEq
    simpa only [sub_zero] using hh
  let F (t : ℝ) := (P t).eval (η h) * (Q t).eval (η h)
  have hFEq : F =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ Ccurve t + Δ.eval (η h) * (H t).eval (η h) + Ucurve t * dd.eval (η h)) := by
    filter_upwards [hlocal] with t ht
    have hh := congrArg (fun T : ℝ[X] ↦ T.eval (η h)) ht.2.2.2.2
    simpa only [F, eval_add, eval_mul, eval_C] using hh
  have hFDeriv : HasDerivAt F (dC + Δ.eval (η h) * dH + dU * dd.eval (η h)) 0 :=
    ((hC.add (hH.const_mul _)).add (hU.mul_const _)).congr_of_eventuallyEq hFEq
  obtain ⟨_, hM, hLog⟩ := genericNegativeNeutralMultiplierJet F ν Ccurve c dC (Δ.eval (η h)) dH dU
    (dd.eval (η h)) hc hNeutral hν₀ hC₀ hFDeriv hνDeriv hC
  have hMEq : M =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ (F t)^2 / (ν t * Ccurve t)) := by
    filter_upwards [hlocal] with t ht
    dsimp only [M, F, ν, P, Q, w₁]
    rw [bareExternalMassMultiplier_zero, ht.2.2.2.1]
  exact ⟨hM.congr_of_eventuallyEq hMEq,
    hLog.congr_of_eventuallyEq (hMEq.mono fun t ht ↦ congrArg Real.log ht)⟩

end RestartedCG
