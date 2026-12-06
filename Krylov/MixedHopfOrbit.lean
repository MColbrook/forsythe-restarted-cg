module
public import Krylov.MixedHopfSeed
public import ProofProject.PeriodicPicardCurveDynamics

/-! Periodic solutions in physical time of the signed quartic vector
field. The first position has different values half a period apart. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed
open ProofProject Filter Set
open scoped Topology

theorem periodic_of_family {n : ℕ} (s : SignedHopfFamily n) (hs : s.parameter=0)
    (he : s.hopfFamily.equilibrium=0) (U : Set ℝ) (V : Set (Fin (n+3) → ℝ))
    (hu : U∈𝓝 0) (hv : V∈𝓝 0) :
    ∃ μ∈U, ∃ T>0, ∃ y : ℝ → Fin (n+3) → ℝ, Function.Periodic y T ∧
      (∀ t, y t∈V ∧ HasDerivAt y (s.hopfFamily.field (μ,y t)) t) ∧ y 0 0≠y (T/2) 0 := by
  have eqg := globalCenteredAnalyticHopfField_eventuallyEq s.hopfFamily
  obtain ⟨U₁,hU₁,V₁,hV₁,small⟩ := mem_nhds_prod_iff.mp eqg
  obtain ⟨p,hm,hT,orbit⟩ := s.exists_nonconstantCenteredPeriodicProfile_in_tube
    (U:=U∩U₁) (V:=V∩V₁) (by rw [hs]; exact inter_mem hu hU₁)
      (by rw [he]; exact inter_mem hv hV₁)
  let b := p.branch
  let μ := (b.unknown p.amplitude).1.1
  let T := (b.unknown p.amplitude).1.2
  let x := b.picardProfile p.amplitude
  let G := signedCenteredField s
  let par := hopfShootingPicardParameters b.v (b.unknown p.amplitude,p.amplitude)
  let y := periodicUnitCurveExtensionAtPeriod x T
  have hm' : μ∈U∩U₁ := by simpa [hs,μ,b] using hm
  have inV (t : ℝ) : y t∈V∩V₁ := by
    simpa [he,y,periodicUnitCurveExtensionAtPeriod,b,x,T] using orbit (t/T)
  have hg : Continuous G := (signedCenteredField_contDiff_two s).continuous
  have pic := (parameterizedShortStepPicardResidual_eq_zero_iff G hg par.1.1 par.1.2 par.2 x).mp
    p.exact_periodic.1
  have closed : x ⟨0,by constructor <;> norm_num⟩ = x ⟨1,by constructor <;> norm_num⟩ := by
    calc
      _ = par.2 := by simpa only [Subtype.coe_mk,intervalIntegral.integral_same,smul_zero,add_zero] using pic ⟨0,by constructor <;> norm_num⟩
      _ = _ := p.exact_periodic.2.symm
  refine ⟨μ,hm'.1,T,hT,y,periodicUnitCurveExtensionAtPeriod_periodic _ _,fun t => ⟨(inV t).1,?_⟩,?_⟩
  · have der := periodicUnitCurveExtensionAtPeriod_hasDerivAt_of_picard (fun w => G (μ,w))
      (hg.comp (continuous_const.prodMk continuous_id)) T hT.ne' par.2 x pic closed t
    have e : G (μ,y t) = centeredAnalyticHopfField s.hopfFamily (μ,y t) := small ⟨hm'.2,(inV t).2⟩
    have sp : s.hopfFamily.parameter=0 := hs
    change HasDerivAt y (G (μ,y t)) t at der
    rw [e] at der
    simpa [centeredAnalyticHopfField,sp,he] using der
  · have half : T/2/T=1/2 := by rw [div_right_comm,div_self (show T≠0 from hT.ne')]
    simpa only [y,periodicUnitCurveExtensionAtPeriod,zero_div,half,periodicUnitCurveExtension_zero,
      periodicUnitCurveExtension_half,x,b,genericHopfPhaseZero,genericHopfPhaseHalf] using p.recovery_phases_distinct

theorem signed_quartic_periodic :
    ∃ (a q : ℝ) (g : ℝ → ℝ), aOK a ∧ qOK q ∧ g q=a ∧ AnalyticAt ℝ g q ∧
      (∀ᶠ t in 𝓝 q, Quartic.force.eval (coords (g t) t)=0) ∧
      ∀ K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, AnalyticAt ℝ K (0,0) →
        ∀ (U : Set ℝ) (V : Set (Fin 6 → ℝ)), U∈𝓝 0 → V∈𝓝 0 →
        ∃ μ∈U, ∃ T>0, ∃ y : ℝ → Fin 6 → ℝ, Function.Periodic y T ∧
          (∀ t, y t∈V ∧ HasDerivAt y (secondOrder (physicalForce (coords (g (q+μ)) (q+μ)))
            (fun z => K (μ,z)) (y t)) t) ∧ y 0 0≠y (T/2) 0 := by
  obtain ⟨a,q,g,ha,hq,hv,hg,hbal,build⟩ := quartic_family
  refine ⟨a,q,g,ha,hq,hv,hg,hbal,?_⟩
  intro K hk U V hu hv
  obtain ⟨s,hs,he,hf⟩ := build K hk
  simpa only [hf] using periodic_of_family s hs he U V hu hv

#print axioms signed_quartic_periodic
end KrylovAnalysis.Mixed
