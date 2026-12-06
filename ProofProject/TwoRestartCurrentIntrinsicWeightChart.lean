module

public import ProofProject.TwoRestartFactorCoordinateJointInverse
public import ProofProject.TwoRestartNonlinearCoefficientChartRightInverse
public import ProofProject.TwoRestartLogExternalCoordinates

@[expose] public section


/-!
# The current-parameter arbitrary-restart intrinsic weight chart

This is the full nonlinear chart: the joint factor inverse encodes the
normalized core, while the final two state entries are physical
external masses and scale the core by the remaining total mass.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Recover current-parameter coefficient coordinates from raw factor
coordinates using the single joint inverse chart. -/
def twoRestartCurrentPhaseCoordinateInverse
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (y : TwoRestartPhaseFactorState r) :
    TwoRestartPhaseCoefficientState r :=
  ((twoRestartPhaseCoordinateJointHomeomorph source hcoprime).symm
    (q, y)).2

/-- The joint factor inverse is an exact right inverse on its target. -/
theorem twoRestartCurrentPhaseCoordinateInverse_right_inv
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {y : TwoRestartPhaseFactorState r}
    (hy : (q, y) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).target) :
    twoRestartPhaseCoordinateMap source q
        (twoRestartCurrentPhaseCoordinateInverse
          source hcoprime q y) = y := by
  let e := twoRestartPhaseCoordinateJointHomeomorph source hcoprime
  have h := e.right_inv hy
  rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at h
  have hq := congrArg Prod.fst h
  have hphase := congrArg Prod.snd h
  change (e.symm (q, y)).1 = q at hq
  change twoRestartPhaseCoordinateMap source (e.symm (q, y)).1
      (e.symm (q, y)).2 = y at hphase
  rw [hq] at hphase
  exact hphase

/-- At the retained sheet the current inverse recovers the displayed
coefficient state. -/
@[simp] theorem twoRestartCurrentPhaseCoordinateInverse_apply_map_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    twoRestartCurrentPhaseCoordinateInverse source hcoprime
        source.parameter
        (twoRestartPhaseCoordinateMap source source.parameter
          (twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter))) =
      twoRestartPhaseCoefficientBase source source.parameter
        (source.germ.recovery source.parameter) := by
  let e := twoRestartPhaseCoordinateJointHomeomorph source hcoprime
  let p : TwoRestartParameterCoefficientState r :=
    (source.parameter,
      twoRestartPhaseCoefficientBase source source.parameter
        (source.germ.recovery source.parameter))
  have hp : p ∈ e.source := by
    simpa only [e, p] using
      twoRestartPhaseCoordinateJointBase_mem_source source hcoprime
  have hleft := e.left_inv hp
  rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at hleft
  exact congrArg Prod.snd hleft

/-- The current coefficient inverse is jointly analytic at the retained
intrinsic base. -/
theorem twoRestartCurrentPhaseCoordinateInverse_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    AnalyticAt ℝ
      (fun qy : ℝ × TwoRestartPhaseFactorState r ↦
        twoRestartCurrentPhaseCoordinateInverse
          source hcoprime qy.1 qy.2)
      (twoRestartPhaseCoordinateJointMap source
        (source.parameter,
          twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter))) := by
  change AnalyticAt ℝ
    (Prod.snd ∘
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).symm) _
  exact analyticAt_snd.comp
    (twoRestartPhaseCoordinateJointHomeomorph_symm_analyticAt_base
      source hcoprime)

/-- Encode raw factor coordinates as a normalized core weight. -/
def twoRestartCurrentIntrinsicCoreChartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (y : TwoRestartPhaseFactorState r) :
    Fin (r + 2) → ℝ :=
  twoRestartPhaseCoefficientChartToWeight source q
    (twoRestartCurrentPhaseCoordinateInverse
      source hcoprime q y)

/-- The normalized current core encoder is jointly analytic at the retained
intrinsic base. -/
theorem twoRestartCurrentIntrinsicCoreChartToWeight_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    AnalyticAt ℝ
      (fun qy : ℝ × TwoRestartPhaseFactorState r ↦
        twoRestartCurrentIntrinsicCoreChartToWeight
          source hcoprime qy.1 qy.2)
      (twoRestartPhaseCoordinateJointMap source
        (source.parameter,
          twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter))) := by
  let p := twoRestartPhaseCoordinateJointMap source
    (source.parameter,
      twoRestartPhaseCoefficientBase source source.parameter
        (source.germ.recovery source.parameter))
  have hq : AnalyticAt ℝ
      (fun qy : ℝ × TwoRestartPhaseFactorState r ↦ qy.1) p :=
    analyticAt_fst
  have hc : AnalyticAt ℝ
      (fun qy : ℝ × TwoRestartPhaseFactorState r ↦
        twoRestartCurrentPhaseCoordinateInverse
          source hcoprime qy.1 qy.2) p := by
    simpa only [p] using
      twoRestartCurrentPhaseCoordinateInverse_joint_analyticAt_base
        source hcoprime
  have hpair : AnalyticAt ℝ
      (fun qy : ℝ × TwoRestartPhaseFactorState r ↦
        (qy.1, twoRestartCurrentPhaseCoordinateInverse
          source hcoprime qy.1 qy.2)) p := hq.prod hc
  have hpairBase :
      (p.1, twoRestartCurrentPhaseCoordinateInverse source hcoprime
          p.1 p.2) =
        (source.parameter,
          twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter)) := by
    dsimp only [p, twoRestartPhaseCoordinateJointMap]
    rw [twoRestartCurrentPhaseCoordinateInverse_apply_map_base]
  change AnalyticAt ℝ
    ((fun qc : TwoRestartParameterCoefficientState r ↦
        twoRestartPhaseCoefficientChartToWeight
          source qc.1 qc.2) ∘
      fun qy : ℝ × TwoRestartPhaseFactorState r ↦
        (qy.1, twoRestartCurrentPhaseCoordinateInverse
          source hcoprime qy.1 qy.2)) p
  exact
    (twoRestartPhaseCoefficientChartToWeight_joint_analyticAt_base
      source).comp_of_eq hpair hpairBase

/-- Remaining mass after the two physical external entries are removed. -/
def twoRestartPhysicalRemainingMass
    {r : ℕ} (z : Fin (r + 3) → ℝ) : ℝ :=
  1 - ∑ g : Fin 2, scalarHopfStatePhi z g

/-- Full uncast reconstruction from physical scalar coordinates. -/
def twoRestartCurrentIntrinsicChartToUncastWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : Fin (r + 3) → ℝ) : TwoRestartUncastWeight r :=
  let core := twoRestartCurrentIntrinsicCoreChartToWeight
    source hcoprime q (twoRestartCurrentScalarToRawPhase source q z)
  let remaining := twoRestartPhysicalRemainingMass z
  Fin.append (fun i ↦ remaining * core i) (scalarHopfStatePhi z)

/-- Cast the nonlinear `core ++ external` encoder to specified `r+4` indexing. -/
def twoRestartCurrentIntrinsicChartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : Fin (r + 3) → ℝ) : Fin (r + 4) → ℝ :=
  twoRestartCurrentIntrinsicChartToUncastWeight source hcoprime q z ∘
    twoRestartWeightIndexEquiv r

/-- Normalize the core block of an uncast physical weight. -/
def twoRestartCurrentNormalizeUncastCoreWeight
    {r : ℕ} (w : TwoRestartUncastWeight r) : Fin (r + 2) → ℝ :=
  let external := twoRestartUncastExternalWeight w
  let remaining := 1 - ∑ g : Fin 2, external g
  fun i ↦ twoRestartUncastCoreWeight w i / remaining

/-- A mass-one physical weight with nonzero remaining core mass has
normalized core mass one. -/
theorem twoRestartCurrentNormalizeUncastCoreWeight_sum
    {r : ℕ} {w : TwoRestartUncastWeight r}
    (hw : ∑ i, w i = 1)
    (hremaining :
      1 - ∑ g : Fin 2, twoRestartUncastExternalWeight w g ≠ 0) :
    ∑ i, twoRestartCurrentNormalizeUncastCoreWeight w i = 1 := by
  let core := twoRestartUncastCoreWeight w
  let external := twoRestartUncastExternalWeight w
  let remaining := 1 - ∑ g : Fin 2, external g
  have hsplit : (∑ i, w i) =
      (∑ i : Fin (r + 2), core i) + ∑ g : Fin 2, external g := by
    simp [core, external, twoRestartUncastCoreWeight,
      twoRestartUncastExternalWeight, Fin.sum_univ_add]
  have hcore : (∑ i : Fin (r + 2), core i) = remaining := by
    dsimp only [remaining]
    linarith
  change ∑ i : Fin (r + 2), core i / remaining = 1
  rw [← Finset.sum_div, hcore, div_self]
  simpa only [remaining, external] using hremaining

/-- Normalize the core block of a fixed-index physical weight. -/
def twoRestartCurrentNormalizeCoreWeight
    {r : ℕ} (w : Fin (r + 4) → ℝ) : Fin (r + 2) → ℝ :=
  twoRestartCurrentNormalizeUncastCoreWeight
    (w ∘ (twoRestartWeightIndexEquiv r).symm)

/-- Decode a normalized core weight into raw factor coordinates. -/
def twoRestartCurrentIntrinsicCoreWeightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : Fin (r + 2) → ℝ) :
    TwoRestartPhaseFactorState r :=
  twoRestartPhaseCoordinateMap source q
    (twoRestartPhaseWeightToCoefficientChart source q w)

/-- Decode an uncast physical weight into the physical scalar convention. -/
def twoRestartCurrentIntrinsicUncastWeightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) : Fin (r + 3) → ℝ :=
  twoRestartCurrentRawPhaseToScalar source q
    (twoRestartCurrentIntrinsicCoreWeightToChart source q
      (twoRestartCurrentNormalizeUncastCoreWeight w))
    (twoRestartUncastExternalWeight w)

/-- Decoder on specified `r+4` indexing. -/
def twoRestartCurrentIntrinsicWeightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : Fin (r + 4) → ℝ) : Fin (r + 3) → ℝ :=
  twoRestartCurrentIntrinsicUncastWeightToChart source q
    (w ∘ (twoRestartWeightIndexEquiv r).symm)

@[simp] theorem twoRestartUncastExternalWeight_currentChartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    twoRestartUncastExternalWeight
        (twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime q z) = scalarHopfStatePhi z := by
  funext g
  simp [twoRestartUncastExternalWeight,
    twoRestartCurrentIntrinsicChartToUncastWeight]

@[simp] theorem twoRestartCurrentNormalizeUncastCoreWeight_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) {z : Fin (r + 3) → ℝ}
    (hremaining : twoRestartPhysicalRemainingMass z ≠ 0) :
    twoRestartCurrentNormalizeUncastCoreWeight
        (twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime q z) =
      twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z) := by
  funext i
  simp only [twoRestartCurrentNormalizeUncastCoreWeight,
    twoRestartCurrentIntrinsicChartToUncastWeight,
    twoRestartUncastCoreWeight, twoRestartUncastExternalWeight,
    Fin.append_left, Fin.append_right]
  change twoRestartPhysicalRemainingMass z *
      twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z) i /
        twoRestartPhysicalRemainingMass z = _
  exact mul_div_cancel_left₀ _ hremaining

/-- Encoding and decoding are exact on the joint factor target and ordinary
coefficient-chart regular locus. -/
theorem twoRestartCurrentIntrinsicUncastWeightToChart_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {z : Fin (r + 3) → ℝ}
    (hy : (q, twoRestartCurrentScalarToRawPhase source q z) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).target)
    (hremaining : twoRestartPhysicalRemainingMass z ≠ 0)
    (hAeval :
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)
      ∀ i : Fin (r + 2), (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hraw :
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q c.1
          (generalMonicPolynomial r c.2) i) ≠ 0)
    (hdet :
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0) :
    twoRestartCurrentIntrinsicUncastWeightToChart source q
        (twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime q z) = z := by
  let y := twoRestartCurrentScalarToRawPhase source q z
  let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q y
  let core := twoRestartCurrentIntrinsicCoreChartToWeight
    source hcoprime q y
  have hnormalize :
      twoRestartCurrentNormalizeUncastCoreWeight
          (twoRestartCurrentIntrinsicChartToUncastWeight
            source hcoprime q z) = core := by
    simpa only [core, y] using
      twoRestartCurrentNormalizeUncastCoreWeight_chartToWeight
        source hcoprime q hremaining
  have hcoefficient :
      twoRestartPhaseWeightToCoefficientChart source q core = c := by
    change twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartPhaseCoefficientChartToWeight source q c) = c
    exact twoRestartPhaseWeightToCoefficientChart_chartToWeight
      hq hAeval hraw hdet
  have hphase : twoRestartCurrentIntrinsicCoreWeightToChart
      source q core = y := by
    change twoRestartPhaseCoordinateMap source q
        (twoRestartPhaseWeightToCoefficientChart source q core) = y
    rw [hcoefficient]
    exact twoRestartCurrentPhaseCoordinateInverse_right_inv
      source hcoprime hy
  rw [twoRestartCurrentIntrinsicUncastWeightToChart, hnormalize, hphase,
    twoRestartUncastExternalWeight_currentChartToWeight]
  exact twoRestartCurrentRawPhaseToScalar_scalarToRawPhase source q z

/-- Decoding and then encoding recovers every regular mass-one uncast
physical weight on the source of the joint factor chart. -/
theorem twoRestartCurrentIntrinsicChartToUncastWeight_weightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : TwoRestartUncastWeight r} (hw : ∑ i, w i = 1)
    (hremaining :
      1 - ∑ g : Fin 2, twoRestartUncastExternalWeight w g ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartCurrentNormalizeUncastCoreWeight w)).det ≠ 0)
    (hscale :
      twoRestartRecoveredCoefficientScale source q
        (twoRestartCurrentNormalizeUncastCoreWeight w)
        (canonicalMonicPolynomial r (source.germ.coreRoot q)
          (twoRestartCurrentNormalizeUncastCoreWeight w)) ≠ 0)
    (hAeval : ∀ i : Fin (r + 2),
      (canonicalMonicPolynomial r (source.germ.coreRoot q)
          (twoRestartCurrentNormalizeUncastCoreWeight w)).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hc : (q, twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartCurrentNormalizeUncastCoreWeight w)) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentIntrinsicChartToUncastWeight source hcoprime q
        (twoRestartCurrentIntrinsicUncastWeightToChart source q w) =
      w := by
  let wn := twoRestartCurrentNormalizeUncastCoreWeight w
  let c := twoRestartPhaseWeightToCoefficientChart source q wn
  let y := twoRestartPhaseCoordinateMap source q c
  let external := twoRestartUncastExternalWeight w
  let remaining := 1 - ∑ g : Fin 2, external g
  have hsum : ∑ i : Fin (r + 2), wn i = 1 := by
    exact twoRestartCurrentNormalizeUncastCoreWeight_sum
      hw hremaining
  have hcoefficient :
      twoRestartPhaseCoefficientChartToWeight source q c = wn := by
    exact twoRestartPhaseCoefficientChartToWeight_weightToChart
      hq hdet hscale hAeval hsum
  have hinverse :
      twoRestartCurrentPhaseCoordinateInverse
        source hcoprime q y = c := by
    let e := twoRestartPhaseCoordinateJointHomeomorph source hcoprime
    have hleft := e.left_inv hc
    rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at hleft
    have hsnd := congrArg Prod.snd hleft
    simpa only [e, c, y, twoRestartPhaseCoordinateJointMap,
      twoRestartCurrentPhaseCoordinateInverse] using hsnd
  have hphase : twoRestartCurrentScalarToRawPhase source q
      (twoRestartCurrentIntrinsicUncastWeightToChart source q w) = y := by
    unfold twoRestartCurrentIntrinsicUncastWeightToChart
    rw [twoRestartCurrentScalarToRawPhase_rawPhaseToScalar]
    rfl
  have hexternal : scalarHopfStatePhi
      (twoRestartCurrentIntrinsicUncastWeightToChart source q w) =
        external := by
    unfold twoRestartCurrentIntrinsicUncastWeightToChart
    exact twoRestartCurrentRawPhaseToScalar_external source q _ _
  have hcoreChart :
      twoRestartCurrentIntrinsicCoreChartToWeight
        source hcoprime q y = wn := by
    change twoRestartPhaseCoefficientChartToWeight source q
      (twoRestartCurrentPhaseCoordinateInverse
        source hcoprime q y) = wn
    rw [hinverse]
    exact hcoefficient
  have hremainingChart : twoRestartPhysicalRemainingMass
      (twoRestartCurrentIntrinsicUncastWeightToChart source q w) =
        remaining := by
    simp only [twoRestartPhysicalRemainingMass, hexternal,
      remaining]
  funext i
  refine Fin.addCases (fun j : Fin (r + 2) ↦ ?_)
    (fun g : Fin 2 ↦ ?_) i
  · simp only [twoRestartCurrentIntrinsicChartToUncastWeight,
      Fin.append_left, hphase, hcoreChart, hremainingChart]
    change remaining * (twoRestartUncastCoreWeight w j / remaining) =
      twoRestartUncastCoreWeight w j
    exact mul_div_cancel₀ _ (by
      simpa only [remaining, external] using hremaining)
  · simp only [twoRestartCurrentIntrinsicChartToUncastWeight,
      Fin.append_right, hexternal, external,
      twoRestartUncastExternalWeight]

end

end ProofProject
