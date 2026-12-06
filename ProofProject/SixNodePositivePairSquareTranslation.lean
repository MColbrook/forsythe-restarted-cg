module

public import ProofProject.SixNodePositiveLinearGcdRegularSquare

@[expose] public section


/-!
# Translation of the positive pair-square germ

An ordinary pair-square decomposition at one positive fixed weight is a
identity on a neighborhood in the affine probability hyperplane.
Consequently the same coefficient functions, translated by a nearby
tangent centre, form a pair-square decomposition in the affine chart based
at the nearby weight. This is the elementary germ bridge used to transport
the punctured coprime curvature formula through a common-factor collision.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2000000

private theorem sixNodeProbabilityAffineChart_recenter
    (base : Fin 6 → ℝ) (z v : SixNodeProbabilityTangent) :
    sixNodeProbabilityAffineChart
        (sixNodeProbabilityAffineChart base z) v =
      sixNodeProbabilityAffineChart base (z + v) := by
  funext i
  simp [sixNodeProbabilityAffineChart, add_assoc]

@[simp] theorem sixNodePositiveTangentCurrentLowerNormal_recenter
    (lam base : Fin 6 → ℝ) (z v : SixNodeProbabilityTangent) :
    sixNodePositiveTangentCurrentLowerNormal lam
        (sixNodeProbabilityAffineChart base z) v =
      sixNodePositiveTangentCurrentLowerNormal lam base (z + v) := by
  simp only [sixNodePositiveTangentCurrentLowerNormal,
    sixNodeProbabilityAffineChart_recenter]

@[simp] theorem sixNodePositiveTangentCurrentUpperNormal_recenter
    (lam base : Fin 6 → ℝ) (z v : SixNodeProbabilityTangent) :
    sixNodePositiveTangentCurrentUpperNormal lam
        (sixNodeProbabilityAffineChart base z) v =
      sixNodePositiveTangentCurrentUpperNormal lam base (z + v) := by
  simp only [sixNodePositiveTangentCurrentUpperNormal,
    sixNodeProbabilityAffineChart_recenter]

@[simp] theorem sixNodePositiveTangentReturnedLowerNormal_recenter
    (lam base : Fin 6 → ℝ) (z v : SixNodeProbabilityTangent) :
    sixNodePositiveTangentReturnedLowerNormal lam
        (sixNodeProbabilityAffineChart base z) v =
      sixNodePositiveTangentReturnedLowerNormal lam base (z + v) := by
  simp only [sixNodePositiveTangentReturnedLowerNormal,
    sixNodeProbabilityAffineChart_recenter]

@[simp] theorem sixNodePositiveTangentReturnedUpperNormal_recenter
    (lam base : Fin 6 → ℝ) (z v : SixNodeProbabilityTangent) :
    sixNodePositiveTangentReturnedUpperNormal lam
        (sixNodeProbabilityAffineChart base z) v =
      sixNodePositiveTangentReturnedUpperNormal lam base (z + v) := by
  simp only [sixNodePositiveTangentReturnedUpperNormal,
    sixNodeProbabilityAffineChart_recenter]

@[simp] theorem sixNodePositiveTangentLowerIncrement_recenter
    (lam base : Fin 6 → ℝ) (z v : SixNodeProbabilityTangent) :
    sixNodePositiveTangentLowerIncrement lam
        (sixNodeProbabilityAffineChart base z) v =
      sixNodePositiveTangentLowerIncrement lam base (z + v) := by
  simp [sixNodePositiveTangentLowerIncrement]

@[simp] theorem sixNodePositiveTangentUpperIncrement_recenter
    (lam base : Fin 6 → ℝ) (z v : SixNodeProbabilityTangent) :
    sixNodePositiveTangentUpperIncrement lam
        (sixNodeProbabilityAffineChart base z) v =
      sixNodePositiveTangentUpperIncrement lam base (z + v) := by
  simp [sixNodePositiveTangentUpperIncrement]

/-- A pair-square germ may be recentered at every sufficiently nearby
tangent point.  The two displayed equalities identify its opposite-square
coefficients with the original coefficient functions at that point. -/
theorem
    SixNodePositiveTangentReturnedNormalPairSquareData.eventually_recenter
    {lam base : Fin 6 → ℝ}
    (d : SixNodePositiveTangentReturnedNormalPairSquareData lam base) :
    ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      ∃ d' : SixNodePositiveTangentReturnedNormalPairSquareData
          lam (sixNodeProbabilityAffineChart base z),
        d'.lowerResidual 0 = d.lowerResidual z ∧
          d'.upperResidual 0 = d.upperResidual z := by
  have hlq := d.lowerQuad_contDiffAt.eventually (by norm_num)
  have hlc := d.lowerCross_contDiffAt.eventually (by norm_num)
  have hlr := d.lowerResidual_contDiffAt.eventually (by norm_num)
  have huq := d.upperQuad_contDiffAt.eventually (by norm_num)
  have huc := d.upperCross_contDiffAt.eventually (by norm_num)
  have hur := d.upperResidual_contDiffAt.eventually (by norm_num)
  have hls := d.lower_square.eventually_nhds
  have hus := d.upper_square.eventually_nhds
  filter_upwards [hlq, hlc, hlr, huq, huc, hur, hls, hus] with
      z hlqz hlcz hlrz huqz hucz hurz hlsz husz
  let shift : SixNodeProbabilityTangent → SixNodeProbabilityTangent :=
    fun v ↦ z + v
  have hshift : ContDiffAt ℝ 0 shift 0 := by
    dsimp only [shift]
    fun_prop
  let d' : SixNodePositiveTangentReturnedNormalPairSquareData
      lam (sixNodeProbabilityAffineChart base z) := {
    lowerQuad := fun v ↦ d.lowerQuad (shift v)
    lowerCross := fun v ↦ d.lowerCross (shift v)
    lowerResidual := fun v ↦ d.lowerResidual (shift v)
    upperQuad := fun v ↦ d.upperQuad (shift v)
    upperCross := fun v ↦ d.upperCross (shift v)
    upperResidual := fun v ↦ d.upperResidual (shift v)
    lowerQuad_contDiffAt := by
      have houter : ContDiffAt ℝ 0 d.lowerQuad (shift 0) := by
        simpa [shift] using hlqz
      exact houter.comp 0 hshift
    lowerCross_contDiffAt := by
      have houter : ContDiffAt ℝ 0 d.lowerCross (shift 0) := by
        simpa [shift] using hlcz
      exact houter.comp 0 hshift
    lowerResidual_contDiffAt := by
      have houter : ContDiffAt ℝ 0 d.lowerResidual (shift 0) := by
        simpa [shift] using hlrz
      exact houter.comp 0 hshift
    upperQuad_contDiffAt := by
      have houter : ContDiffAt ℝ 0 d.upperQuad (shift 0) := by
        simpa [shift] using huqz
      exact houter.comp 0 hshift
    upperCross_contDiffAt := by
      have houter : ContDiffAt ℝ 0 d.upperCross (shift 0) := by
        simpa [shift] using hucz
      exact houter.comp 0 hshift
    upperResidual_contDiffAt := by
      have houter : ContDiffAt ℝ 0 d.upperResidual (shift 0) := by
        simpa [shift] using hurz
      exact houter.comp 0 hshift
    lower_square := by
      have ht : Tendsto shift (nhds 0) (nhds z) := by
        simpa [shift] using hshift.continuousAt.tendsto
      filter_upwards [ht.eventually hlsz] with v hv
      simpa only [shift,
        sixNodePositiveTangentLowerIncrement_recenter,
        sixNodePositiveTangentCurrentLowerNormal_recenter,
        sixNodePositiveTangentCurrentUpperNormal_recenter] using hv
    upper_square := by
      have ht : Tendsto shift (nhds 0) (nhds z) := by
        simpa [shift] using hshift.continuousAt.tendsto
      filter_upwards [ht.eventually husz] with v hv
      simpa only [shift,
        sixNodePositiveTangentUpperIncrement_recenter,
        sixNodePositiveTangentCurrentLowerNormal_recenter,
        sixNodePositiveTangentCurrentUpperNormal_recenter] using hv }
  refine ⟨d', ?_, ?_⟩ <;> simp [d', shift]

end

end ProofProject
