module

public import RestartedCG.QuarticExampleLogReturnExtensionStatement

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

theorem prescribedLogReturnExtension : PrescribedLogReturnExtension := by
  intro d hd ha b
  obtain ⟨R,hR,hExact⟩ := exists_restartFourCurrentRescaledRemainder_analyticExtension_eventually_exact hd ha
  let G := prescribedScalarLeadingField hd
  let S (pt : PrescribedScalarTimePoint) := pt.1.2 + pt.2 • G pt.1 + pt.2 ^ 2 • R pt
  have hG : AnalyticAt ℝ G b :=
    restartFourLeadingFamilyWithQuadratic_analyticAt hd
      (restartFourCurrentActualBeta_analyticAt hd) (restartFourCurrentActualQTwo_analyticAt hd)
  have hG' : AnalyticAt ℝ (fun pt : PrescribedScalarTimePoint ↦ G pt.1) (b,0) :=
    AnalyticAt.comp (g := G) (f := Prod.fst) hG analyticAt_fst
  have hS : AnalyticAt ℝ S (b,0) :=
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul hG' )).add
      ((analyticAt_snd.pow 2).smul hR)
  refine ⟨S,hS,?_,?_⟩
  · have hEmb : ContinuousAt (fun x : ℝ × (Fin 7 → ℝ) ↦ (x,(0 : ℝ))) b := by fun_prop
    filter_upwards [hEmb.eventually hR.eventually_analyticAt] with x hx
    refine ⟨by simp [S], ?_⟩
    have hArg : AnalyticAt ℝ (fun t : ℝ ↦ R (x,t)) 0 :=
      hx.comp (analyticAt_const.prod analyticAt_id)
    have h₁ := ((hasDerivAt_id (0 : ℝ)).smul_const (G x)).const_add x.2
    have h₂ := ((hasDerivAt_id (0 : ℝ)).pow 2).smul hArg.differentiableAt.hasDerivAt
    change HasDerivAt
      ((fun t : ℝ ↦ x.2 + t • G x) + fun t ↦ t ^ 2 • R (x,t)) (G x) 0
    have hh : ((id : ℝ → ℝ)^2 • (fun t : ℝ ↦ R (x,t))) =
        (fun t : ℝ ↦ t ^ 2 • R (x,t)) := by funext t; rfl
    rw [← hh]
    simpa [id, Pi.pow_apply] using h₁.add h₂
  · filter_upwards [hExact] with pt hp
    intro n hn ht
    rw [restartFourCurrentExactLogRescaledReturn_decomposition_taylorAt hd pt.1.1 hn pt.1.2,
      hp n hn ht]
    unfold S
    rw [ht, inv_pow]
    rfl

end ForsytheCG
