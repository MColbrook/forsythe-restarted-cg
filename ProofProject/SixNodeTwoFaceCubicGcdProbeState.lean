module

public import ProofProject.SixNodeTwoFaceCubicGcdCoefficientDeterminantBridge
public import ProofProject.SixNodeOneFaceCubicGcdProbeState

@[expose] public section


/-!
# Fixed-quadratic probe states in the signed two-face cubic-gcd chart

The determinant probes have both signed endpoint amplitudes equal to zero.
The two omitted weights therefore remain zero, so the recovered monic
quadratic retains its two distinct base roots while the incoming cubic is
the prescribed root perturbation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

/-- A root line with both signed endpoint amplitudes fixed at zero. -/
def sixNodeTwoFaceRootAmplitudeScalarLine (q : Fin 3 → ℝ) (t : ℝ) :
    SixNodeTwoFaceCubicGcdRootAmplitudeSource :=
  (t • q, (0, 0))

@[simp]
theorem sixNodeTwoFaceRootAmplitudeScalarLine_zero (q : Fin 3 → ℝ) :
    sixNodeTwoFaceRootAmplitudeScalarLine q 0 = 0 := by
  simp [sixNodeTwoFaceRootAmplitudeScalarLine]

private theorem sixNodeTwoFaceRootAmplitudeScalarLine_tendsto
    (q : Fin 3 → ℝ) :
    Tendsto (sixNodeTwoFaceRootAmplitudeScalarLine q) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (sixNodeTwoFaceRootAmplitudeScalarLine q) 0 := by
    unfold sixNodeTwoFaceRootAmplitudeScalarLine
    fun_prop
  simpa using h.tendsto

private theorem twoFace_explicitRecovered_eval_deleted_eq_zero
    {lam w : Fin 6 → ℝ} {i : Fin 6}
    (hlam : Function.Injective lam) (hw : w i = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) = 0 := by
  have hi := sixNode_explicit_recovery_identity_of_regular
    hlam hdet henergy i
  rw [hw, zero_mul] at hi
  have hc : threeStepWeightEnergy lam w * sixNodeNodalWeight lam i ≠ 0 :=
    mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam i)
  exact (mul_eq_zero.mp
    (by simpa [mul_assoc] using hi.symm)).resolve_left hc

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- Along a zero-amplitude two-face root line, the signed inverse realizes
the prescribed incoming cubic and keeps the recovered quadratic fixed. -/
theorem eventually_twoFaceRootAmplitudeScalarLine_cubic_quadratic
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (q : Fin 3 → ℝ) :
    let z : ℝ → SixNodeSignedEndpointWeightChartSpace gamma beta := fun t ↦
      d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
          (sixNodeTwoFaceRootAmplitudeScalarLine q t)
    let W : ℝ → Fin 6 → ℝ := fun t ↦
      sixNodeSignedEndpointWeight base gamma beta pivot (z t)
    ∀ᶠ t in nhds 0,
      sixNodeCanonicalCubic lam (W t) = d.positiveCubic (t • q) ∧
        sixNodeExplicitRecoveredQuadratic lam (W t) =
          sixNodeExplicitRecoveredQuadratic lam base := by
  dsimp only
  let z : ℝ → SixNodeSignedEndpointWeightChartSpace gamma beta := fun t ↦
    d.twoFaceRootAmplitudeChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
        (sixNodeTwoFaceRootAmplitudeScalarLine q t)
  let W : ℝ → Fin 6 → ℝ := fun t ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (z t)
  have hpT := sixNodeTwoFaceRootAmplitudeScalarLine_tendsto q
  have hstateTendsto : Tendsto
      (fun t ↦ d.twoFaceRootAmplitudeStateMap
        (sixNodeTwoFaceRootAmplitudeScalarLine q t))
      (nhds 0) (nhds 0) := by
    have hout := d.twoFaceRootAmplitudeStateMap_contDiffAt.continuousAt.tendsto
    have hcomp := hout.comp hpT
    rw [d.twoFaceRootAmplitudeStateMap_zero] at hcomp
    change Tendsto
      (fun t ↦ d.twoFaceRootAmplitudeStateMap
        (sixNodeTwoFaceRootAmplitudeScalarLine q t))
      (nhds 0) (nhds 0) at hcomp
    exact hcomp
  have hstate := hstateTendsto.eventually
    (eventually_sixNodeTwoFacePSignedCoordinateMap_inverse
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
  have hzDiff : ContDiffAt ℝ 12 z 0 := by
    have hout := d.twoFaceRootAmplitudeChart_contDiffAt_twelve
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hline : ContDiffAt ℝ 12
        (sixNodeTwoFaceRootAmplitudeScalarLine q) 0 := by
      unfold sixNodeTwoFaceRootAmplitudeScalarLine
      fun_prop
    have houtAt : ContDiffAt ℝ 12
        (d.twoFaceRootAmplitudeChart
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
        (sixNodeTwoFaceRootAmplitudeScalarLine q 0) := by
      simpa using hout
    simpa [z, Function.comp_def] using houtAt.comp 0 hline
  have hzZero : z 0 = sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    simp [z]
  have hWDiff : ContDiffAt ℝ 12 W 0 := by
    have hout : ContDiff ℝ 12
        (sixNodeSignedEndpointWeight base gamma beta pivot) :=
      (contDiff_sixNodeSignedEndpointWeight
        base gamma beta pivot).of_le (by simp)
    have houtAt : ContDiffAt ℝ 12
        (sixNodeSignedEndpointWeight base gamma beta pivot) (z 0) :=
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
  have hKbase := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy
  have hKbaseGamma : (sixNodeExplicitRecoveredQuadratic lam base).eval
      (lam gamma) = 0 :=
    twoFace_explicitRecovered_eval_deleted_eq_zero
      hlam hbaseGamma hdet henergy
  have hKbaseBeta : (sixNodeExplicitRecoveredQuadratic lam base).eval
      (lam beta) = 0 :=
    twoFace_explicitRecovered_eval_deleted_eq_zero
      hlam hbaseBeta hdet henergy
  filter_upwards [hstate, hregular] with t hstateT hreg
  have hstateT' : sixNodeTwoFacePSignedCoordinateMap
      lam base gamma beta pivot (z t) =
        d.twoFaceRootAmplitudeStateMap
          (sixNodeTwoFaceRootAmplitudeScalarLine q t) := by
    simpa [z, twoFaceRootAmplitudeChart] using hstateT
  have hamp : (z t).2 = (0, 0) := by
    have hx := congrArg Prod.snd hstateT'
    simpa [sixNodeTwoFacePSignedCoordinateMap, twoFaceRootAmplitudeStateMap,
      sixNodeTwoFaceRootAmplitudeScalarLine] using hx
  have hWgamma : W t gamma = 0 := by
    rw [show W t = sixNodeSignedEndpointWeight base gamma beta pivot (z t) by rfl,
      sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp, hamp]
    norm_num
  have hWbeta : W t beta = 0 := by
    rw [show W t = sixNodeSignedEndpointWeight base gamma beta pivot (z t) by rfl,
      sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp, hamp]
    norm_num
  have hKactual := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hreg.1 hreg.2
  have hKactualGamma : (sixNodeExplicitRecoveredQuadratic lam (W t)).eval
      (lam gamma) = 0 :=
    twoFace_explicitRecovered_eval_deleted_eq_zero
      hlam hWgamma hreg.1 hreg.2
  have hKactualBeta : (sixNodeExplicitRecoveredQuadratic lam (W t)).eval
      (lam beta) = 0 :=
    twoFace_explicitRecovered_eval_deleted_eq_zero
      hlam hWbeta hreg.1 hreg.2
  constructor
  · apply monicCubic_eq_of_centered_lower_coefficients
      (P₀ := sixNodeCanonicalCubic lam base)
      (Q₀ := d.positiveCubic 0)
      (sixNodeCanonicalCubic_isMonicOfDegree lam _)
      (d.positiveCubic_isMonicOfDegree (t • q))
    · exact hPzero.symm
    · intro j
      have hj := congrFun (congrArg (fun y ↦ y.1) hstateT') j
      dsimp only [sixNodeTwoFacePSignedCoordinateMap,
        twoFaceRootAmplitudeStateMap, positiveCubicCoefficientMap,
        sixNodeTwoFaceRootAmplitudeScalarLine] at hj
      change
        (sixNodeCanonicalCubic lam (W t)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.positiveCubic (t • q)).coeff (j : ℕ) -
            (d.positiveCubic 0).coeff (j : ℕ)
      exact hj
  · have hactualFactor := monicQuadratic_eq_of_returnedRootPair hKactual
      ⟨hKactualGamma, hKactualBeta, hlam.ne hgb⟩
    have hbaseFactor := monicQuadratic_eq_of_returnedRootPair hKbase
      ⟨hKbaseGamma, hKbaseBeta, hlam.ne hgb⟩
    exact hactualFactor.trans hbaseFactor.symm

@[simp]
theorem twoFaceFourLineToRootAmplitude_smul_primaryProbe (t : ℝ) :
    sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
        (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection) =
      sixNodeTwoFaceRootAmplitudeScalarLine
        positiveCubicGcdPrimaryRootDirection t := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
        sixNodeTwoFaceCubicGcdPrimaryProbeDirection,
        sixNodeTwoFaceRootAmplitudeScalarLine,
        positiveCubicGcdPrimaryRootDirection] <;> ring
  · simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
      sixNodeTwoFaceCubicGcdPrimaryProbeDirection,
      sixNodeTwoFaceRootAmplitudeScalarLine]

@[simp]
theorem twoFaceFourLineToRootAmplitude_smul_oppositeProbe (t : ℝ) :
    sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
        (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection) =
      sixNodeTwoFaceRootAmplitudeScalarLine
        positiveCubicGcdOppositeRootDirection t := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
        sixNodeTwoFaceCubicGcdOppositeProbeDirection,
        sixNodeTwoFaceRootAmplitudeScalarLine,
        positiveCubicGcdOppositeRootDirection] <;> ring
  · simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
      sixNodeTwoFaceCubicGcdOppositeProbeDirection,
      sixNodeTwoFaceRootAmplitudeScalarLine]

end SixNodeCubicGcdSplitRootData

end

end ProofProject
