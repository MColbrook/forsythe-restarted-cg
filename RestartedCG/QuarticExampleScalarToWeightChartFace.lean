module

public import RestartedCG.QuarticExampleScalarToWeightChartFaceStatement
public import RestartedCG.QuarticExampleRawAffineChart
public import RestartedCG.QuarticExampleSecondPhase
public import ProofProject.RestartFourCurrentParametricLogMultiplierRemainder

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

private theorem physicalPointZero (d : RestartFourAlgebraicData) (q : ℝ) (z : Fin 7 → ℝ) :
    restartFourCurrentRescaledPhysicalPoint d ((q,z),0) =
      (q, restartFourAffineFixedSheetState (restartFourCriticalB d q) (z 0)) := by
  apply Prod.ext
  · simp
  · funext i
    fin_cases i <;>
      simp [restartFourCurrentRescaledPhysicalPoint,
        restartFourCurrentPhysicalWeightedScaleInput,
        restartFourCurrentQAFromOffset,
        restartFourCurrentRescaledWeightedInput,
        restartFourCurrentRescaledPassive,
        restartFourCurrentRescaledCoreDirection,
        restartFourCurrentRescaledExternalDirection,
        restartFourCurrentParametricPhysicalState, restartFourAffineFixedSheetState]

theorem prescribedScalarToWeightChartFace : PrescribedScalarToWeightChartFace := by
  intro α c v qStar omega d hd
  let b := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
  let Q := fun x : ℝ × (Fin 7 → ℝ) ↦ x.1
  let A := fun x : ℝ × (Fin 7 → ℝ) ↦ x.2 0
  have hQ : ContinuousAt Q b := continuousAt_fst
  have hA : ContinuousAt A b := by unfold A; fun_prop
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hNearQ : ∀ᶠ x in 𝓝 b, Q x ∈ restartFourQInterval :=
    hQ.eventually (restartFour_eventually_parameter_mem hd)
  have hα : ContinuousAt d.alpha d.qStar := (hd.2.2.1 _ hq).continuousAt
  have hα0 : A b = d.alpha d.qStar := rfl
  have hNearA : ∀ᶠ x in 𝓝 b, |A x - d.alpha (Q x)| ≤ supplementDyadic (-24) := by
    have h := (hA.sub (hα.comp (x := b) hQ)).abs
    have hz : |A b - d.alpha (Q b)| = 0 := by simp [hα0, Q, b]
    have hpos : 0 < supplementDyadic (-24) := zpow_pos (by norm_num) _
    have h0 : (fun x ↦ |(A - d.alpha ∘ Q) x|) b < supplementDyadic (-24) := by
      change |A b - d.alpha (Q b)| < _
      rw [hz]
      exact hpos
    filter_upwards [h.eventually (Iio_mem_nhds h0)] with x hx
    exact hx.le
  let C := fun x : ℝ × (Fin 7 → ℝ) ↦ (Q x, restartFourPhaseCoefficientBase (A x))
  have hC : ContinuousAt C b := by
    unfold C restartFourPhaseCoefficientBase
    fun_prop
  have hC₀ : C b = (d.qStar,restartFourPhaseCoefficientBase (d.alpha d.qStar)) := Prod.ext rfl (congrArg restartFourPhaseCoefficientBase hα0)
  have hNearC : ∀ᶠ x in 𝓝 b, C x ∈ (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    apply hC.eventually
    rw [hC₀]
    exact (restartFourPhaseCoordinateJointHomeomorph hd).open_source.mem_nhds
      (restartFourPhaseCoordinateJointBase_mem_source hd)
  filter_upwards [hNearQ,hNearA,hNearC] with x hqx hax hcx
  let q := Q x
  let a := A x
  have hc := (restartFourDataOf_coreRoot_strictMono α c v qStar omega hqx).injective
  have hfactor := restartFourDataOf_Fminus_eq_H_mul_Delta α c v qStar omega hqx
  have hmargin := prescribedSecondCoreWeightMargin d hd q hqx a hax
  have hpos i := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-20 : ℤ)).trans (hmargin i)
  have hdet : (finiteMomentGram 4 (restartFourCoreRoot d q) (restartFourWeightQ d q a)).det ≠ 0 := by
    let e : Fin 4 → Fin 6 := Fin.castAdd 2
    exact finiteMomentGram_det_ne_zero_of_positive_subsystem _ _ e
      (hc.comp (Fin.castAdd_injective 4 2)) (fun i ↦ (hpos i).le) (fun i ↦ hpos (e i))
  have hw := restartFourCurrentIntrinsicScalarChartToWeight_fixedSheet_of_source hd
    hqx hfactor hc hdet hcx
  have hRec : prescribedRawChartInv d q (prescribedRawSheet a) =
      restartFourEmbeddedWeightP d q a := by
    funext i
    fin_cases i <;> simp [prescribedRawChartInv, prescribedRawWeights, prescribedRawSheet,
      restartFourEmbeddedWeightP]
  have hDecode : prescribedRawChart d q (restartFourEmbeddedWeightP d q a) = prescribedRawSheet a := by
    rw [← hRec]
    exact (prescribedRawAffineChart α c v qStar omega q hqx).2.2.1 _
  unfold prescribedUnscaledAffineWeightChart prescribedScalarToWeightChartWeights
  rw [show restartFourCurrentRescaledPhysicalPoint d (x,0) =
      (q,restartFourAffineFixedSheetState (restartFourCriticalB d q) a) from physicalPointZero d q x.2]
  change prescribedRawChart d q
    (restartFourCurrentIntrinsicScalarChartToWeight hd q
      (restartFourAffineFixedSheetState (restartFourCriticalB d q) a)) = _
  rw [hw]
  exact hDecode

end ForsytheCG
