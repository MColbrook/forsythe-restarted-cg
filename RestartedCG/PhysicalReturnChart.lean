module

public import RestartedCG.PhysicalReturnChartStatement
public import RestartedCG.PhysicalReturnRemainder
public import ProofProject.SpectralCriticalOrientation
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section


namespace RestartedCG

open ProofProject Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem physicalReturnChart : physicalReturnChartStatement := by
  intro s configuration
  dsimp only
  let source := configuration.regular.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let w₀ := twoRestartLogExternalToPhysical source source.parameter z₀
  let State := Fin (s + 3) → ℝ
  let Point := (ℝ × State) × ℝ
  let base : Point := ((source.parameter, w₀), 0)
  let logBase : Point := ((source.parameter, z₀), 0)
  let decode : Point → Point := fun x ↦
    ((x.1.1, twoRestartPhysicalExternalToLog source x.1.1 x.1.2), x.2)
  have hdecode₀ : decode base = logBase := by
    simp only [decode, base, logBase, w₀, twoRestartPhysicalExternalToLog_logExternalToPhysical
      source source.amplitude_pos]
  have hq : AnalyticAt ℝ (fun x : Point ↦ x.1.1) base :=
    analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
  have hw : AnalyticAt ℝ (fun x : Point ↦ x.1.2) base :=
    analyticAt_snd.comp (f := Prod.fst) analyticAt_fst
  have hcoord (i : Fin (s + 3)) : AnalyticAt ℝ (fun x : Point ↦ x.1.2 i) base :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s + 3) ↦ ℝ) i).analyticAt _ |>.comp hw
  have hphysicalMass₀ (g : Fin 2) : scalarHopfStatePhi w₀ g = source.germ.amplitude source.parameter g := by
    simp [w₀, z₀, twoRestartLogExternalToPhysical, ScalarHopfLeadingGerm.equilibrium]
  have hmass (g : Fin 2) : AnalyticAt ℝ (fun x : Point ↦ scalarHopfStatePhi x.1.2 g) base :=
    hcoord ⟨s + 1 + g, by omega⟩
  have hamp (g : Fin 2) : AnalyticAt ℝ (fun x : Point ↦ source.germ.amplitude x.1.1 g) base := by
    have hg : AnalyticAt ℝ (fun q : ℝ ↦ source.germ.amplitude q g) source.parameter := source.amplitude_analyticAt g
    exact hg.comp_of_eq hq rfl
  have hlog (g : Fin 2) : AnalyticAt ℝ (fun x : Point ↦
      Real.log (scalarHopfStatePhi x.1.2 g / source.germ.amplitude x.1.1 g)) base := by
    have hratio := (hmass g).div (hamp g) (source.amplitude_pos g).ne'
    have hpos : 0 < scalarHopfStatePhi base.1.2 g / source.germ.amplitude base.1.1 g := by
      change 0 < scalarHopfStatePhi w₀ g / source.germ.amplitude source.parameter g
      rw [hphysicalMass₀]
      exact div_pos (source.amplitude_pos g) (source.amplitude_pos g)
    exact (analyticAt_log hpos).comp
      (f := fun x : Point ↦ scalarHopfStatePhi x.1.2 g / source.germ.amplitude x.1.1 g) hratio
  have hstate : AnalyticAt ℝ (fun x : Point ↦
      twoRestartPhysicalExternalToLog source x.1.1 x.1.2) base := by
    have hB : AnalyticAt ℝ (fun x : Point ↦ scalarHopfStateB x.1.2) base := by
      apply AnalyticAt.pi
      intro j
      exact hcoord ⟨j + 2, by omega⟩
    have hE : AnalyticAt ℝ (fun x : Point ↦ fun g : Fin 2 ↦
        Real.log (scalarHopfStatePhi x.1.2 g / source.germ.amplitude x.1.1 g)) base :=
      AnalyticAt.pi hlog
    exact (scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _ |>.comp
      (f := fun x : Point ↦ ((scalarHopfStateA x.1.2, scalarHopfStateU x.1.2),
        (scalarHopfStateB x.1.2, fun g : Fin 2 ↦
          Real.log (scalarHopfStatePhi x.1.2 g / source.germ.amplitude x.1.1 g))))
      (((hcoord 0).prod (hcoord 1)).prod (hB.prod hE))
  have hdecode : AnalyticAt ℝ decode base := (hq.prod hstate).prod analyticAt_snd
  have hdecodeT : Tendsto decode (𝓝 base) (𝓝 logBase) := by
    simpa only [hdecode₀] using hdecode.continuousAt.tendsto
  obtain ⟨R, _r, _C, _hr, _hC, hR, _hball, hexact⟩ := physicalReturnRemainder s configuration
  have hRa : AnalyticAt ℝ (R ∘ decode) base := hR.comp_of_eq hdecode hdecode₀
  obtain ⟨r, C, hr, hC, hball, _hLipschitz⟩ := AnalyticAt.exists_uniform_value_fderiv_closedBall hRa
  refine ⟨R ∘ decode, r, C, hr, hC, hRa, hball, ?_⟩
  have hNear : ∀ᶠ x in 𝓝 base, (∀ g, 0 < source.germ.amplitude x.1.1 g) ∧
      (∀ g, 0 < scalarHopfStatePhi x.1.2 g) := by
    refine (eventually_all.mpr fun g ↦ (hamp g).continuousAt.tendsto.eventually
      (Ioi_mem_nhds (source.amplitude_pos g))).and ?_
    apply eventually_all.mpr
    intro g
    have hg : 0 < scalarHopfStatePhi base.1.2 g := by
      change 0 < scalarHopfStatePhi w₀ g
      rw [hphysicalMass₀]
      exact source.amplitude_pos g
    exact (hmass g).continuousAt.tendsto.eventually (Ioi_mem_nhds hg)
  filter_upwards [hdecodeT.eventually hexact, hNear] with x hx hPos
  intro n hn ht
  have hret := hx n hn ht
  change realizedPhysicalReturn configuration x.1.1 n x.1.2 =
    twoRestartLogExternalToPhysical source x.1.1
      (twoRestartPhysicalExternalToLog source x.1.1 x.1.2) +
      x.2 • physicalEulerVelocity source x.1.1 (twoRestartPhysicalExternalToLog source x.1.1 x.1.2) +
      x.2 ^ 2 • (R ∘ decode) x at hret
  rw [twoRestartLogExternalToPhysical_physicalExternalToLog source hPos.1 hPos.2] at hret
  exact hret

end RestartedCG

#print axioms RestartedCG.physicalReturnChart
