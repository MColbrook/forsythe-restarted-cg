module

public import RestartedCG.QuarticExampleActualChartAtZeroStatement
public import RestartedCG.QuarticExampleScalarToWeightChartExtension
public import RestartedCG.QuarticExampleNormalLiftDerivative
public import RestartedCG.QuarticExampleScalarToWeightChartFace
public import RestartedCG.QuarticExampleSecondPhase
public import ProofProject.RestartFourCurrentParametricLogMultiplierRemainder

@[expose] public section


open Filter Polynomial Set
open scoped Topology

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1300000 in
theorem prescribedActualChartAtZero : PrescribedActualChartAtZero := by
  intro α c v qStar omega d hd halpha b
  obtain ⟨C,hCA,hDisc,hExtend⟩ := prescribedScalarToWeightChartExtension α c v qStar omega hd
  refine ⟨C,hCA,hDisc,?_⟩
  let Q := fun x : ℝ × (Fin 7 → ℝ) ↦ x.1
  let A := fun x : ℝ × (Fin 7 → ℝ) ↦ x.2 0
  let qA := fun x : ℝ × (Fin 7 → ℝ) ↦ (Q x,A x)
  have hQ : ContinuousAt Q b := continuousAt_fst
  have hA : ContinuousAt A b := by unfold A; fun_prop
  have hqa : ContinuousAt qA b := hQ.prodMk hA
  have hQA : qA b = (d.qStar,d.alpha d.qStar) := rfl
  have hq₀ : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hNearQ : ∀ᶠ x in 𝓝 b, Q x ∈ restartFourQInterval := hQ.eventually (restartFour_eventually_parameter_mem hd)
  have hNearA : ∀ᶠ x in 𝓝 b, A x ∈ restartFourAlphaInterval := by
    apply hA.eventually
    exact (mem_of_superset (Ioo_mem_nhds halpha.1 halpha.2) Ioo_subset_Icc_self)
  have hα : ContinuousAt d.alpha d.qStar := (hd.2.2.1 d.qStar hq₀).continuousAt
  have hStrip : ∀ᶠ x in 𝓝 b, |A x - d.alpha (Q x)| ≤ supplementDyadic (-24) := by
    have h := (hA.sub (hα.comp (x := b) hQ)).abs
    have hz : (fun x ↦ |(A - d.alpha ∘ Q) x|) b < supplementDyadic (-24) := by
      change |d.alpha d.qStar-d.alpha d.qStar| < _
      rw [sub_self,abs_zero]
      exact zpow_pos (by norm_num) _
    filter_upwards [h.eventually (Iio_mem_nhds hz)] with x hx
    exact hx.le
  let cp := fun x : ℝ × (Fin 7 → ℝ) ↦ (Q x,restartFourPhaseCoefficientBase (A x))
  have hc : ContinuousAt cp b := by unfold cp restartFourPhaseCoefficientBase; fun_prop
  have hNearS : ∀ᶠ x in 𝓝 b, cp x ∈ (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    apply hc.eventually
    exact (restartFourPhaseCoordinateJointHomeomorph hd).open_source.mem_nhds
      (restartFourPhaseCoordinateJointBase_mem_source hd)
  have hNearI := hqa.eventually (by
    rw [hQA]
    exact restartFourCurrentPhaseCoordinateInverse_fixedSheet_eventually_analyticAt hd)
  have hFace := prescribedScalarToWeightChartFace α c v qStar omega hd
  filter_upwards [hExtend,hNearQ,hNearA,hStrip,hNearS,hNearI,hFace] with x hx hq ha hstrip hs hi hf
  let q := Q x
  let a := A x
  let z := x.2
  let y₀ := restartFourPhaseCoordinateMap d q (restartFourPhaseCoefficientBase a)
  let n := prescribedScalarNormalDirection z
  have hI : DifferentiableAt ℝ (restartFourCurrentPhaseCoordinateInverse hd q) y₀ := by
    have hLine : AnalyticAt ℝ (fun y : RestartFourPhaseCoefficientState ↦ (q,y)) y₀ :=
      analyticAt_const.prod analyticAt_id
    have hi' : AnalyticAt ℝ (fun qc : ℝ × RestartFourPhaseCoefficientState ↦
          restartFourCurrentPhaseCoordinateInverse hd qc.1 qc.2) (q,y₀) := hi
    exact (hi'.comp hLine).differentiableAt
  have hξ := (restartFourDataOf_coreRoot_strictMono α c v qStar omega hq).injective
  have hFactor := restartFourDataOf_Fminus_eq_H_mul_Delta α c v qStar omega hq
  have hPQ (i : Fin 6) := restartFour_coreRoot_product_eq_C hFactor i
  have hΔ (i : Fin 6) :
      (restartFourDelta d q).eval (restartFourCoreRoot d q i) = 0 ∧
      (restartFourDelta d q).derivative.eval (restartFourCoreRoot d q i) ≠ 0 := by
    refine ⟨?_, restartFourDelta_derivative_coreRoot_ne_zero hξ i⟩
    rw [restartFourDelta, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hMargin := prescribedSecondCoreWeightMargin d hd q hq a hstrip
  have hPos i := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-20 : ℤ)).trans (hMargin i)
  have hDet : (finiteMomentGram 4 (restartFourCoreRoot d q) (restartFourWeightQ d q a)).det ≠ 0 := by
    let e : Fin 4 → Fin 6 := Fin.castAdd 2
    exact finiteMomentGram_det_ne_zero_of_positive_subsystem _ _ e
      (hξ.comp (Fin.castAdd_injective 4 2)) (fun i ↦ (hPos i).le) (fun i ↦ hPos (e i))
  have hSlope : prescribedChartSlopeValue d q ≠ 0 := by
    have hh := (prescribedRawAffineChart α c v qStar omega q hq).1
    linarith
  have hz : prescribedUnscaledAffineWeightChart hd ((q,z),0) 0 = a := congrFun hf 0
  have hK := prescribedNormalLiftDerivative d hd q z hq ha hFactor hξ hΔ hPQ hDet hs hI hSlope hz
  have hN (i : Fin 4) : C (x,0) (prescribedCoreNormalChartIndex i) = prescribedKwt d q a n i :=
    (hx.2.1 i).trans (hK i).deriv
  funext j
  fin_cases j
  · exact hx.1
  · exact hN 0
  · exact hN 1
  · exact hN 2
  · exact hN 3
  · exact hx.2.2 0
  · exact hx.2.2 1

end ForsytheCG
