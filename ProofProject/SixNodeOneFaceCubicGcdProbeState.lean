module

public import ProofProject.SixNodeOneFaceCubicGcdCoefficientDeterminantBridge
public import ProofProject.SixNodePositiveCubicGcdProbeEvaluation

@[expose] public section


/-!
# Fixed-quadratic probe states in the signed one-face cubic-gcd chart

The determinant probes have zero free quadratic coordinate and zero signed
amplitude.  Hence the signed local inverse reads them as the prescribed
incoming cubic together with the base recovered quadratic.  This is the
boundary-regular analogue of the corresponding positive-chart identity.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-- A signed-root line with both one-face passive coordinates fixed at zero. -/
def sixNodeOneFaceRootKScalarLine (q : Fin 3 → ℝ) (t : ℝ) :
    SixNodeOneFaceCubicGcdRootKSource :=
  ((t • q, 0), 0)

@[simp]
theorem sixNodeOneFaceRootKScalarLine_zero (q : Fin 3 → ℝ) :
    sixNodeOneFaceRootKScalarLine q 0 = 0 := by
  simp [sixNodeOneFaceRootKScalarLine]

private theorem sixNodeOneFaceRootKScalarLine_tendsto (q : Fin 3 → ℝ) :
    Tendsto (sixNodeOneFaceRootKScalarLine q) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (sixNodeOneFaceRootKScalarLine q) 0 := by
    unfold sixNodeOneFaceRootKScalarLine
    fun_prop
  simpa using h.tendsto

private theorem explicitRecovered_eval_deleted_eq_zero
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam) (hwAlpha : w alpha = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    (sixNodeExplicitRecoveredQuadratic lam w).eval (lam alpha) = 0 := by
  have hi := sixNode_explicit_recovery_identity_of_regular
    hlam hdet henergy alpha
  rw [hwAlpha, zero_mul] at hi
  have hc : threeStepWeightEnergy lam w *
      sixNodeNodalWeight lam alpha ≠ 0 :=
    mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
  exact (mul_eq_zero.mp
    (by simpa [mul_assoc] using hi.symm)).resolve_left hc

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- On a zero-amplitude, fixed-free-`K₁` line, the signed one-face root/`K`
inverse realizes the prescribed incoming cubic and keeps the full recovered
quadratic fixed. -/
theorem eventually_oneFaceRootKScalarLine_cubic_quadratic
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (q : Fin 3 → ℝ) :
    let z : ℝ → SixNodeOneFaceWeightChartSpace alpha := fun t ↦
      d.oneFaceRootKChart hlam hap hbaseAlpha hsum hdet henergy hfixed
        (sixNodeOneFaceRootKScalarLine q t)
    let W : ℝ → Fin 6 → ℝ := fun t ↦
      sixNodeOneFaceWeight base alpha pivot (z t)
    ∀ᶠ t in nhds 0,
      sixNodeCanonicalCubic lam (W t) = d.positiveCubic (t • q) ∧
        sixNodeExplicitRecoveredQuadratic lam (W t) =
          sixNodeExplicitRecoveredQuadratic lam base := by
  dsimp only
  let z : ℝ → SixNodeOneFaceWeightChartSpace alpha := fun t ↦
    d.oneFaceRootKChart hlam hap hbaseAlpha hsum hdet henergy hfixed
      (sixNodeOneFaceRootKScalarLine q t)
  let W : ℝ → Fin 6 → ℝ := fun t ↦
    sixNodeOneFaceWeight base alpha pivot (z t)
  have hpT := sixNodeOneFaceRootKScalarLine_tendsto q
  have hstate := hpT.eventually
    (d.eventually_oneFacePKSignedCoordinateMap_oneFaceRootKChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hzDiff : ContDiffAt ℝ 12 z 0 := by
    have hout := d.oneFaceRootKChart_contDiffAt_twelve
      hlam hap hbaseAlpha hsum hdet henergy hfixed
    have hline : ContDiffAt ℝ 12 (sixNodeOneFaceRootKScalarLine q) 0 := by
      unfold sixNodeOneFaceRootKScalarLine
      fun_prop
    have houtAt : ContDiffAt ℝ 12
        (d.oneFaceRootKChart hlam hap hbaseAlpha hsum hdet henergy hfixed)
        (sixNodeOneFaceRootKScalarLine q 0) := by
      simpa using hout
    simpa [z, Function.comp_def] using houtAt.comp 0 hline
  have hzZero : z 0 = sixNodeOneFaceWeightChartOrigin alpha := by
    simp [z]
  have hWDiff : ContDiffAt ℝ 12 W 0 := by
    have hout : ContDiff ℝ 12
        (sixNodeOneFaceWeight base alpha pivot) :=
      (contDiff_sixNodeOneFaceWeight base alpha pivot).of_le (by simp)
    have houtAt : ContDiffAt ℝ 12
        (sixNodeOneFaceWeight base alpha pivot) (z 0) :=
      hout.contDiffAt
    simpa [W, Function.comp_def] using houtAt.comp 0 hzDiff
  have hWZero : W 0 = base := by
    simp [W, hzZero]
  have hWT : Tendsto W (nhds 0) (nhds base) := by
    simpa only [hWZero] using hWDiff.continuousAt.tendsto
  have hdetT :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp hWT
  have henergyT :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hWT
  have hregular : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (W t)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W t) ≠ 0 := by
    filter_upwards
      [hdetT.eventually (eventually_ne_nhds hdet),
        henergyT.eventually (eventually_ne_nhds henergy)] with t hd hH
    exact ⟨hd, hH⟩
  filter_upwards [hstate, hregular] with t hstateT hreg
  have hstateT' : sixNodeOneFacePKSignedCoordinateMap
      lam base alpha pivot (z t) =
        d.oneFaceRootKStateMap (sixNodeOneFaceRootKScalarLine q t) := by
    simpa [z] using hstateT
  have hxamp : (z t).2 = 0 := by
    have hx := congrArg Prod.snd hstateT'
    simpa [sixNodeOneFacePKSignedCoordinateMap, oneFaceRootKStateMap,
      sixNodeOneFaceRootKScalarLine] using hx
  have hWalpha : W t alpha = 0 := by
    rw [show W t = sixNodeOneFaceWeight base alpha pivot (z t) by rfl,
      sixNodeOneFaceWeight_alpha hbaseAlpha hap, hxamp, zero_pow]
    norm_num
  have hKactual := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hreg.1 hreg.2
  have hKbase := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy
  have hKactualRoot : (sixNodeExplicitRecoveredQuadratic lam (W t)).eval
      (lam alpha) = 0 :=
    explicitRecovered_eval_deleted_eq_zero hlam hWalpha hreg.1 hreg.2
  have hKbaseRoot : (sixNodeExplicitRecoveredQuadratic lam base).eval
      (lam alpha) = 0 :=
    explicitRecovered_eval_deleted_eq_zero hlam hbaseAlpha hdet henergy
  constructor
  · apply monicCubic_eq_of_centered_lower_coefficients
      (P₀ := sixNodeCanonicalCubic lam base)
      (Q₀ := d.positiveCubic 0)
      (sixNodeCanonicalCubic_isMonicOfDegree lam _)
      (d.positiveCubic_isMonicOfDegree (t • q))
    · exact hPzero.symm
    · intro j
      have hj := congrFun (congrArg (fun y ↦ y.1.1) hstateT') j
      dsimp only [sixNodeOneFacePKSignedCoordinateMap,
        oneFaceRootKStateMap, positiveCubicCoefficientMap,
        sixNodeOneFaceRootKScalarLine] at hj
      change
        (sixNodeCanonicalCubic lam (W t)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.positiveCubic (t • q)).coeff (j : ℕ) -
            (d.positiveCubic 0).coeff (j : ℕ)
      exact hj
  · apply monicQuadratic_eq_of_lower_coefficients hKactual hKbase
    intro j
    fin_cases j
    · have hactualEval := monicQuadratic_eval_eq_coefficients
        hKactual (lam alpha)
      have hbaseEval := monicQuadratic_eval_eq_coefficients
        hKbase (lam alpha)
      rw [hKactualRoot] at hactualEval
      rw [hKbaseRoot] at hbaseEval
      have hcoeffOne := congrArg (fun y ↦ y.1.2) hstateT'
      dsimp only [sixNodeOneFacePKSignedCoordinateMap,
        oneFaceRootKStateMap, sixNodeOneFaceRootKScalarLine] at hcoeffOne
      norm_num at hactualEval hbaseEval hcoeffOne ⊢
      have hc1 :
          (sixNodeExplicitRecoveredQuadratic lam (W t)).coeff 1 =
            (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 :=
        sub_eq_zero.mp hcoeffOne
      rw [hc1] at hactualEval
      linarith
    · have hcoeffOne := congrArg (fun y ↦ y.1.2) hstateT'
      dsimp only [sixNodeOneFacePKSignedCoordinateMap,
        oneFaceRootKStateMap, sixNodeOneFaceRootKScalarLine] at hcoeffOne
      norm_num at hcoeffOne ⊢
      linarith

@[simp]
theorem oneFaceFourLineToRootK_smul_primaryProbe (t : ℝ) :
    sixNodeOneFaceCubicGcdFourLineToRootK
        (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection) =
      sixNodeOneFaceRootKScalarLine positiveCubicGcdPrimaryRootDirection t := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      fin_cases i <;>
        simp [sixNodeOneFaceCubicGcdFourLineToRootK,
          sixNodeOneFaceCubicGcdPrimaryProbeDirection,
          sixNodeOneFaceRootKScalarLine,
          positiveCubicGcdPrimaryRootDirection] <;> ring
    · simp [sixNodeOneFaceCubicGcdFourLineToRootK,
        sixNodeOneFaceCubicGcdPrimaryProbeDirection,
        sixNodeOneFaceRootKScalarLine]
  · simp [sixNodeOneFaceCubicGcdFourLineToRootK,
      sixNodeOneFaceCubicGcdPrimaryProbeDirection,
      sixNodeOneFaceRootKScalarLine]

@[simp]
theorem oneFaceFourLineToRootK_smul_oppositeProbe (t : ℝ) :
    sixNodeOneFaceCubicGcdFourLineToRootK
        (t • sixNodeOneFaceCubicGcdOppositeProbeDirection) =
      sixNodeOneFaceRootKScalarLine positiveCubicGcdOppositeRootDirection t := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      fin_cases i <;>
        simp [sixNodeOneFaceCubicGcdFourLineToRootK,
          sixNodeOneFaceCubicGcdOppositeProbeDirection,
          sixNodeOneFaceRootKScalarLine,
          positiveCubicGcdOppositeRootDirection] <;> ring
    · simp [sixNodeOneFaceCubicGcdFourLineToRootK,
        sixNodeOneFaceCubicGcdOppositeProbeDirection,
        sixNodeOneFaceRootKScalarLine]
  · simp [sixNodeOneFaceCubicGcdFourLineToRootK,
      sixNodeOneFaceCubicGcdOppositeProbeDirection,
      sixNodeOneFaceRootKScalarLine]

end SixNodeCubicGcdSplitRootData

end

end ProofProject
