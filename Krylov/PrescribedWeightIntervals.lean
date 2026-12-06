module
public import Krylov.PrescribedWeightIntervalsContract
public import Krylov.CoreWeightIntervalRange
public import RestartedCG.CertifiedQuarticExample
public import RestartedCG.QuarticExampleCosineAmplitude
public import RestartedCG.HarmonicPhase
public import RestartedCG.PrescribedSeedReconstruction

@[expose] public section
noncomputable section
open Set Filter ProofProject ForsytheCG
open scoped Topology

namespace KrylovAnalysis.PrescribedWeightIntervals

attribute [local irreducible] prescribedStart prescribedAmplitude

private theorem phaseSubseq {γ : ℝ → Fin 7 → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : Continuous γ) (hp : Function.Periodic γ T) (t : ℝ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun k ↦ γ (prescribedHarmonicTime (j k))) atTop (𝓝 (γ t)) := by
  let p := fun s ↦ dist (γ s) (γ t)
  have hper : Function.Periodic p T := fun s ↦ congrArg (fun x ↦ dist x (γ t)) (hp s)
  obtain ⟨i, hi, hx⟩ := harmonicPhaseAccumulation (prescribedStart-1)
    (fun k ↦ p (prescribedHarmonicTime k)) (fun k ↦ p (prescribedHarmonicTime k)) p T hT
    (hc.dist continuous_const) hper (fun _ ↦ rfl) (by simp) t
  obtain ⟨j, hj, hij⟩ := strictMono_subseq_of_tendsto_atTop hi
  exact ⟨i ∘ j, hij, tendsto_iff_dist_tendsto_zero.mpr
    (by simpa [p, Function.comp_def] using hx.comp hj.tendsto_atTop)⟩

private theorem reconstructCont (d : RestartFourAlgebraicData) (q : ℝ) (i : Fin 8) :
    Continuous (fun y : ℝ × (Fin 7 → ℝ) ↦ prescribedRawChartInv d q
      (prescribedWeightScale y.1 y.2) i) := by
  fin_cases i <;> simp [prescribedRawChartInv, prescribedWeightScale, prescribedRawWeights,
    restartFourWeightP] <;> fun_prop

private theorem atZeroCore (d : RestartFourAlgebraicData) (q : ℝ) (v : Fin 7 → ℝ) (i : Fin 6) :
    prescribedRawChartInv d q (prescribedWeightScale 0 v) (rawCoreIndex i) =
      restartFourWeightP d q (v 0) i := by
  fin_cases i <;> simp [prescribedRawChartInv, prescribedWeightScale, prescribedRawWeights, rawCoreIndex]

private theorem atZeroExt (d : RestartFourAlgebraicData) (q : ℝ) (v : Fin 7 → ℝ) (g : Fin 2) :
    prescribedRawChartInv d q (prescribedWeightScale 0 v) (prescribedWeightExterior g) = 0 := by
  fin_cases g <;> simp [prescribedRawChartInv, prescribedWeightScale, prescribedRawWeights,
    prescribedWeightExterior]

set_option maxHeartbeats 2500000 in
private theorem sampledLimits (d : RestartFourAlgebraicData) (q T : ℝ)
    (γ : ℝ → Fin 7 → ℝ) (z : ℕ → Fin 7 → ℝ) (hT : 0 < T) (hc : Continuous γ)
    (hp : Function.Periodic γ T)
    (hz : Tendsto (fun k ↦ z k-γ (prescribedHarmonicTime k)) atTop (𝓝 0)) :
    (∀ i : Fin 6, limitSet (fun k ↦ prescribedExactEvenWeights d q z k (rawCoreIndex i)) =
      range (fun t ↦ restartFourWeightP d q (γ t 0) i)) ∧
    (∀ g : Fin 2, Tendsto (fun k ↦ prescribedExactEvenWeights d q z k (prescribedWeightExterior g))
      atTop (𝓝 0)) := by
  have hs : Tendsto prescribedSampledStep atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_nat prescribedStart)
    change Tendsto (fun k : ℕ ↦ (((prescribedStart + k : ℕ) : ℝ))⁻¹) atTop (𝓝 0)
    simpa only [Nat.add_comm prescribedStart, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h) :
        Tendsto (fun k : ℕ ↦ (((k + prescribedStart : ℕ) : ℝ))⁻¹) atTop (𝓝 0))
  have transfer (i : Fin 8) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
      (t : ℝ) (hphase : Tendsto (fun k ↦ γ (prescribedHarmonicTime (j k))) atTop (𝓝 (γ t))) :
      Tendsto (fun k ↦ prescribedExactEvenWeights d q z (j k) i) atTop
        (𝓝 (prescribedRawChartInv d q (prescribedWeightScale 0 (γ t)) i)) := by
    have hzi : Tendsto (fun k ↦ z (j k)) atTop (𝓝 (γ t)) := by
      simpa [Function.comp_def] using (hz.comp hj).add hphase
    change Tendsto ((fun y : ℝ × (Fin 7 → ℝ) ↦
      prescribedRawChartInv d q (prescribedWeightScale y.1 y.2) i) ∘
      (fun k ↦ (prescribedSampledStep (j k), z (j k)))) atTop _
    exact ((reconstructCont d q i).continuousAt (x := (0,γ t))).tendsto.comp
      ((hs.comp hj).prodMk_nhds hzi)
  constructor
  · intro i
    ext x
    constructor
    · rintro ⟨j, hj, hlim⟩
      obtain ⟨_, ⟨t, rfl⟩, v, hv, hphase⟩ := (hp.compact_of_continuous hT.ne' hc).tendsto_subseq
        (fun k ↦ mem_range_self (f := γ) (prescribedHarmonicTime (j k)))
      have h := transfer (rawCoreIndex i) (j ∘ v) ((hj.comp hv).tendsto_atTop) t hphase
      rw [atZeroCore] at h
      exact ⟨t, tendsto_nhds_unique h (hlim.comp hv.tendsto_atTop)⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨j, hj, hphase⟩ := phaseSubseq hT hc hp t
      exact ⟨j, hj, by simpa only [atZeroCore, Function.comp_def] using
        (transfer (rawCoreIndex i) j hj.tendsto_atTop t hphase)⟩
  · intro g
    apply tendsto_of_subseq_tendsto
    intro j hj
    obtain ⟨_, ⟨t, rfl⟩, v, hv, hphase⟩ := (hp.compact_of_continuous hT.ne' hc).tendsto_subseq
      (fun k ↦ mem_range_self (f := γ) (prescribedHarmonicTime (j k)))
    refine ⟨v, ?_⟩
    simpa only [atZeroExt, Function.comp_def] using
      (transfer (prescribedWeightExterior g) (j ∘ v) (hj.comp hv.tendsto_atTop) t hphase)

private theorem cosineCoefficient (d : RestartFourAlgebraicData) (q T : ℝ)
    (a : ℝ → ℝ) (ha : Continuous a) (i : Fin 6)
    (hamplitude : (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..(2*Real.pi),
      a (T*θ/(2*Real.pi))*Real.cos θ) = prescribedAmplitude) :
    (1/Real.pi) * (∫ θ in (0:ℝ)..(2*Real.pi),
      restartFourWeightP d q (a (T*θ/(2*Real.pi))) i * Real.cos θ) =
      2*prescribedAmplitude*prescribedCoreWeightSlope d i q := by
  let f := fun θ ↦ a (T*θ/(2*Real.pi))*Real.cos θ
  let c := restartFourWeightP d q 0 i
  let m := prescribedCoreWeightSlope d i q
  have hf : Continuous f := by dsimp [f]; fun_prop
  have expand (θ : ℝ) : restartFourWeightP d q (a (T*θ/(2*Real.pi))) i * Real.cos θ =
      c * Real.cos θ + m * f θ := by
    dsimp [c, m, f, restartFourWeightP, prescribedCoreWeightSlope]
    ring
  simp only [expand]
  have hCi : Continuous (fun x : ℝ ↦ c * Real.cos x) := continuous_const.mul Real.continuous_cos
  have hMi : Continuous (fun x : ℝ ↦ m * f x) := continuous_const.mul hf
  rw [intervalIntegral.integral_add (hCi.intervalIntegrable _ _) (hMi.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcos : (∫ θ in (0:ℝ)..(2*Real.pi), Real.cos θ) = 0 := by simp
  rw [hcos, mul_zero, zero_add, ← hamplitude]
  change (1 / Real.pi) * (m * _) = 2 * ((2 * Real.pi)⁻¹ * (∫ θ in (0:ℝ)..(2*Real.pi), f θ)) * m
  field_simp [Real.pi_pos.ne']

set_option maxHeartbeats 2500000 in
private theorem weightConclusions (d : RestartFourAlgebraicData) (q T : ℝ)
    (γ : ℝ → Fin 7 → ℝ) (z : ℕ → Fin 7 → ℝ) (hT : 0 < T) (hc : Continuous γ)
    (hp : Function.Periodic γ T)
    (hn : ∀ i : Fin 6, prescribedCoreWeightSlope d i q ≠ 0)
    (hfirst : 0 < prescribedCoreWeightSlope d 0 q) (hfifth : prescribedCoreWeightSlope d 4 q < 0)
    (hamp : (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..(2*Real.pi),
      γ (T*θ/(2*Real.pi)) 0 * Real.cos θ) = prescribedAmplitude)
    (hz : Tendsto (fun k ↦ z k-γ (prescribedHarmonicTime k)) atTop (𝓝 0)) :
    WeightLimits d q T γ (prescribedExactEvenWeights d q z) := by
  obtain ⟨core,exts⟩ := sampledLimits d q T γ z hT hc hp hz
  have he : 0 < 2*prescribedAmplitude := mul_pos (by norm_num) prescribedCGScales.1
  refine ⟨fun i ↦ ?_, exts, mul_pos he hfirst, mul_neg_of_pos_of_neg he hfifth⟩
  let f := fun t ↦ restartFourWeightP d q (γ t 0) i
  have hcoef := cosineCoefficient d q T (fun t ↦ γ t 0) ((continuous_apply 0).comp hc) i hamp
  have hmod : ∃ t u, f t ≠ f u := by
    by_contra! h
    have hx (θ : ℝ) : restartFourWeightP d q (γ (T*θ/(2*Real.pi)) 0) i = f 0 := h _ 0
    simp only [hx, intervalIntegral.integral_const_mul] at hcoef
    have hcos : (∫ θ in (0:ℝ)..(2*Real.pi), Real.cos θ) = 0 := by simp
    rw [hcos, mul_zero, mul_zero] at hcoef
    exact (mul_ne_zero (mul_ne_zero (by norm_num) prescribedCGScales.1.ne') (hn i)) hcoef.symm
  have hcont : Continuous f := by
    dsimp [f, restartFourWeightP]
    fun_prop
  have hper : Function.Periodic f T := fun t ↦ congrArg
    (fun x : Fin 7 → ℝ ↦ restartFourWeightP d q (x 0) i) (hp t)
  exact ⟨core i, CoreWeightIntervals.periodicRange hT hcont hper hmod, hcoef⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 64000 in
theorem selectedQuarticWeights : SelectedQuarticWeights := by
  let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
  have h := prescribedConfigurationAtFour
  unfold CertifiedQuarticExample CertifiedCanonicalExactRestartFourConfiguration
    CertifiedCanonicalProfiledRestartFourConfiguration at h
  obtain ⟨C,a,ha,profiles,u,hid,hu,hH,hUnique,hq,hΩ,hTlo,hThi,hper,hder,hFourier,
    X,Y,B,S,z,hX0,hX,hY,hExp,hS,hComm,hWitness,hadm,hUniqueZ,hshadow,hbox,
    hinj,hnodes,x,hpd,hx0,hnorm,hcg,hlive,hres,hnz,hspec,_,_⟩ := h
  refine ⟨C,a,ha,profiles,u,hid,hu,hH,hUnique,hq,hΩ,hTlo,hThi,hper,hder,hFourier,
    X,Y,B,S,z,hX0,hX,hY,hExp,hS,hComm,hWitness,hadm,hUniqueZ,hshadow,hbox,
    hinj,hnodes,x,hpd,hx0,hnorm,hcg,hlive,hres,hnz,hspec,?_⟩
  let q := d.qStar+u.2.1
  let Ω := d.omegaStar+u.2.2
  let T := 2*Real.pi/Ω
  let Γ := fun θ ↦ prescribedStateEquiv (prescribedWeightedCenter d q) +
    prescribedAmplitude • (profiles.mode θ + profiles.perturbation u.1 θ)
  let γ := fun t : ℝ ↦ prescribedStateEquiv.symm (Γ ((Ω*t : ℝ) : PrescribedPeriodCircle))
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr (fun t ↦ (hder t).continuousAt)
  have hT : 0 < T := lt_trans (by norm_num : (0:ℝ)<3/2) hTlo
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hprofiles⟩ := hid
  obtain ⟨Ev, _, _, _, _, _, _, heval, hmode, _⟩ := hprofiles
  have hpert : Continuous (profiles.perturbation u.1) := by
    simpa only [← funext (heval u.1)] using (Ev u.1).continuous
  have hΓ : Continuous Γ := continuous_const.add ((hmode.add hpert).const_smul prescribedAmplitude)
  have hA := prescribedPhysicalCosineAmplitude (fun θ ↦ (Γ θ).ofLp 0) Ω prescribedAmplitude
    ((EuclideanSpace.proj 0).continuous.comp hΓ) hΩ hFourier
  have hmono := (restartFourDataOf_coreRoot_strictMono d.alpha d.amplitude d.tangent d.qStar
    d.omegaStar hq).injective
  have hfac := restartFourDataOf_Fminus_eq_H_mul_Delta d.alpha d.amplitude d.tangent d.qStar d.omegaStar hq
  have hsl (i : Fin 6) : prescribedCoreWeightSlope d i q ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (restartFourQ_eval_coreRoot_ne_zero hfac i))
      (restartFourDelta_derivative_coreRoot_ne_zero hmono i)
  have hfirst : 0 < prescribedCoreWeightSlope d 0 q :=
    lt_trans (by norm_num : (0:ℝ)<1/16)
      (prescribedRawAffineChart d.alpha d.amplitude d.tangent d.qStar d.omegaStar q hq).1
  have hdata := prescribedBranchCertificate.2.2.2.2.2.1 q hq
  have hα : d.alpha q < 1 := by
    have hbound := hdata.2.2.2.1.2
    change d.alpha q ≤ 29521955/100000000 at hbound
    linarith only [hbound]
  have hξ : 1 < restartFourCoreRoot d q 4 := by
    have hl := (restartFourMinusRootBranch_spec hq 6).1.1
    have hlower : (1:ℝ) < restartFourMinusRootLower 6 := by norm_num [restartFourMinusRootLower]
    exact hlower.trans hl
  have hw : 0 < restartFourWeightP d q (d.alpha q) 4 := by
    obtain ⟨_, _, _, _, _, _, _, bounds, _⟩ := hdata
    exact lt_trans (by norm_num : (0:ℝ)<1/2^19) (bounds 4).1
  have hfac4 : (restartFourCoreRoot d q 4 - d.alpha q)*(-prescribedCoreWeightSlope d 4 q) =
      restartFourWeightP d q (d.alpha q) 4 := by
    dsimp [prescribedCoreWeightSlope,restartFourWeightP]
    ring
  rw [← hfac4] at hw
  have hfifth : prescribedCoreWeightSlope d 4 q < 0 :=
    neg_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr (hα.trans hξ))).mp hw)
  have hwt := weightConclusions d q T γ z hT hcont hper hsl hfirst hfifth hA hshadow
  convert hwt using 1
  funext k
  rw [hspec (2*k)]
  exact interleaveSequences_even _ _ _

#print axioms selectedQuarticWeights

end KrylovAnalysis.PrescribedWeightIntervals
