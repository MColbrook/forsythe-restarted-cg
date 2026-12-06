module

public import RestartedCG.QuarticExampleLocalLeadingIdentityStatement
public import RestartedCG.QuarticExampleLogReturnExtension
public import RestartedCG.QuarticExampleExactWeightTimeDerivative
public import RestartedCG.QuarticExampleWeightConjugacyDiscrete
public import RestartedCG.QuarticExampleDiscreteWeightCovariance
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

private theorem nearEveryBase {P : Type} [TopologicalSpace P] {x : P}
    {f : P × ℝ → Prop} (h : ∀ᶠ y in 𝓝 (x,(0 : ℝ)), f y) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 (y,(0 : ℝ)), f p := by
  have he : ∀ᶠ p in 𝓝 (x,(0 : ℝ)), {z | f z} ∈ 𝓝 p := eventually_mem_nhds_iff.2 h
  have hEmb : ContinuousAt (fun z : P ↦ (z,(0 : ℝ))) x := continuousAt_id.prodMk continuousAt_const
  exact hEmb.eventually he

private theorem invNatSuccessor (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) = (↑(n+1) : ℝ)⁻¹ := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h' : (n : ℝ) + 1 ≠ 0 := by positivity
  have h'' : 1 + (n : ℝ)⁻¹ ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  field_simp [h,h',h'']

set_option maxHeartbeats 1500000 in
theorem prescribedLocalLeadingWeightIdentityFromChart
    (hChart : PrescribedActualChartAtZero) : PrescribedLocalLeadingWeightIdentity := by
  intro α c v qStar omega d hd hα hnorm hReg b
  obtain ⟨S,hSA,hS0,hSD⟩ := prescribedLogReturnExtension d hd hα
  obtain ⟨C,hCA,hCD,hC0⟩ := hChart α c v qStar omega hd hα
  have hCov := prescribedDiscreteWeightCovariance α c v qStar omega hd
  let C₀ := fun x : ℝ × (Fin 7 → ℝ) ↦ C (x,0)
  let visible := fun x : ℝ × (Fin 7 → ℝ) ↦ C₀ x 0
  let size := fun x : ℝ × (Fin 7 → ℝ) ↦ ‖C₀ x‖
  have hEmb : ContinuousAt (fun x : ℝ × (Fin 7 → ℝ) ↦ (x,(0 : ℝ))) b :=
    continuousAt_id.prodMk continuousAt_const
  have hCc : ContinuousAt C₀ b := hCA.continuousAt.comp (x := b) hEmb
  have hCc₀ : C₀ b = prescribedWeightedCenter d d.qStar := hC0.self_of_nhds.trans
    (prescribedScalarToWeightChartAtZero_center d d.qStar)
  have hUs : ContinuousAt size b := hCc.norm
  let p₀ : (Fin 7 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hV : ContinuousAt visible b := p₀.continuous.continuousAt.comp (x := b) hCc
  have hV₀ : visible b = d.alpha d.qStar := by
    change C₀ b 0 = _
    rw [hCc₀]
    rfl
  have hq₀ : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hQ : ContinuousAt (fun x : ℝ × (Fin 7 → ℝ) ↦ x.1) b := continuousAt_fst
  have hQe := hQ.eventually (restartFour_eventually_parameter_mem hd)
  have hαc : ContinuousAt d.alpha d.qStar := (hd.2.2.1 d.qStar hq₀).continuousAt
  have hV' : ContinuousAt (fun x : ℝ × (Fin 7 → ℝ) ↦ |visible x-d.alpha x.1|) b :=
    (hV.sub (hαc.comp (x := b) hQ)).abs
  have hv₀ : (fun x : ℝ × (Fin 7 → ℝ) ↦ |visible x-d.alpha x.1|) b <
      supplementDyadic (-24) := by
    change |visible b-d.alpha d.qStar| < _
    rw [hV₀, sub_self,abs_zero]
    exact zpow_pos (by norm_num) _
  have hu₀ : size b < prescribedTimeMagnitude := by
    change ‖C₀ b‖ < _
    rw [hCc₀]
    exact hnorm
  have hC₀near : ∀ᶠ x in 𝓝 b, ∀ᶠ y in 𝓝 x,
      C₀ y = prescribedScalarToWeightChartAtZero d y.1 y.2 := eventually_mem_nhds_iff.2 hC0
  filter_upwards [hEmb.eventually hSA.eventually_analyticAt,hEmb.eventually hCA.eventually_analyticAt,
    hS0, nearEveryBase hSD, nearEveryBase hCD, nearEveryBase hReg, nearEveryBase hCov,
    hQe, hUs.eventually (Iio_mem_nhds hu₀), hV'.eventually (Iio_mem_nhds hv₀),hC₀near] with
      x hsAt hcAt hs hxS hxC hxR hxCov hxQ hxSize hxStrip hxC0
  let q := x.1
  let z := x.2
  let cfun := fun t w ↦ C ((q,w),t)
  let sfun := fun t w ↦ S ((q,w),t)
  let ft := fun t w ↦ prescribedWeightReturnExtended d q (t,w)
  let Gsc := fun w ↦ prescribedScalarLeadingField hd (q,w)
  let Gwt := fun w ↦ prescribedLeadingWeightField d (q,w)
  let j := fun p : ℝ × (Fin 7 → ℝ) ↦ ((q,p.2),p.1)
  have hJ : AnalyticAt ℝ j (0,z) := by
    exact (analyticAt_const.prod analyticAt_snd).prod analyticAt_fst
  let D := fderiv ℝ (C ∘ j) (0,z)
  have hCder : HasFDerivAt (fun p : ℝ × (Fin 7 → ℝ) ↦ cfun p.1 p.2) D (0,z) :=
    (AnalyticAt.comp (g := C) (f := j) hcAt hJ).differentiableAt.hasFDerivAt
  have hFder :=
    prescribedExactWeightTimeDerivative α c v qStar omega hd q hxQ (cfun 0 z) hxStrip hxSize
  let τ := fun n : ℕ ↦ (n : ℝ)⁻¹
  let p := fun n : ℕ ↦ (x,τ n)
  let pNext := fun n : ℕ ↦ ((q,S (p n)),τ (n+1))
  have hτ : Tendsto τ atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_nhds_zero_nat
  have hp : Tendsto p atTop (𝓝 (x,(0 : ℝ))) := by
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk hτ
  have hpS : Tendsto (fun n ↦ S (p n)) atTop (𝓝 z) := by
    have ht := hsAt.continuousAt.tendsto.comp hp
    rw [hs.1] at ht
    exact ht
  have hNext : Tendsto pNext atTop (𝓝 (x,(0 : ℝ))) := by
    change Tendsto pNext atTop (𝓝 ((q,z),(0 : ℝ)))
    simp only [nhds_prod_eq]
    exact (tendsto_const_nhds.prodMk hpS).prodMk (hτ.comp (tendsto_add_atTop_nat 1))
  have hConj : ∀ᶠ n : ℕ in atTop,
      ft (τ n) (cfun (τ n) z) = cfun (τ n / (1 + τ n)) (sfun (τ n) z) := by
    filter_upwards [hp.eventually hxS,hp.eventually hxC,hp.eventually hxR,
      hp.eventually hxCov,hNext.eventually hxC,eventually_ge_atTop (1 : ℕ)] with n hS hC hR hCov hNext hn
    have hC' := hC n hn rfl
    have hS' := hS n hn rfl
    have hNext' := hNext (n+1) (by omega) rfl
    obtain ⟨hq,hm,hP,hQ⟩ := hR n hn rfl
    have hCov' := hCov n hn rfl hq hm hP hQ
    have hn0 : τ n ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
    change prescribedWeightReturnExtended d q (τ n,C (p n)) =
        C ((q,S (p n)),τ n / (1 + τ n))
    rw [show τ n / (1 + τ n) = τ (n+1) from invNatSuccessor n hn]
    change prescribedWeightReturnExtended d q (τ n,C (p n)) = C (pNext n)
    unfold prescribedWeightReturnExtended
    simp only [hn0,if_false]
    rw [hC',hNext']
    change prescribedWeightRescaledReturn d (τ n) q
        (prescribedLogToScaledWeight hd q n z) =
      prescribedLogToScaledWeight hd q (n + 1) (S (p n))
    rw [hS']
    exact hCov'
  have hFirst := prescribedWeightConjugacyDiscreteFirstJet _ _ cfun sfun ft Gsc Gwt z D
    hs.1 (by simp [ft,prescribedWeightReturnExtended]) hs.2 hCder hFder hConj
  have heq : cfun 0 =ᶠ[𝓝 z] prescribedScalarToWeightChartAtZero d q := by
    have hqC : ContinuousAt (fun w : Fin 7 → ℝ ↦ (q,w)) z := by fun_prop
    exact hqC.eventually hxC0
  have hD := (hFirst.2.congr_of_eventuallyEq heq.symm).fderiv
  rw [← heq.self_of_nhds, hD]
  exact hFirst.1

end ForsytheCG
