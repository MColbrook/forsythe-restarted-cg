module

public import ProofProject.SixNodeActualSignedEndpointAmplitudes
public import ProofProject.ThreeStepSmoothness

@[expose] public section


/-!
# A signed-amplitude weight chart

This is the first non-opaque boundary chart used by the six-node argument.
Two endpoint weights are represented by independent signed amplitudes
`x,y`; their squares are inserted at the two omitted coordinates and the
same total mass is removed at one retained pivot. A retained tangent has
zero total mass and vanishes at the two omitted coordinates.

The reconstruction is polynomial, even in each signed amplitude, preserves
total mass exactly, and its two-block return preserves either zero-amplitude
face. On the regular moment locus the actual two-block weight return is
`C^∞` in these coordinates, including at `x=0` or `y=0`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

set_option maxHeartbeats 800000

/-- Retained perturbations: total mass zero and no motion in either omitted
endpoint coordinate. -/
def sixNodeSignedEndpointRetainedTangent
    (gamma beta : Fin 6) : Submodule ℝ (Fin 6 → ℝ) where
  carrier := {v | (∑ i : Fin 6, v i = 0) ∧ v gamma = 0 ∧ v beta = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, ha.1, hb.1, add_zero]
    · simp [ha.2.1, hb.2.1]
    · simp [ha.2.2, hb.2.2]
  smul_mem' := by
    intro c v hv
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv.1,
        mul_zero]
    · simp [hv.2.1]
    · simp [hv.2.2]

/-- Coordinates of one signed two-face chart. -/
abbrev SixNodeSignedEndpointWeightChartSpace
    (gamma beta : Fin 6) :=
  sixNodeSignedEndpointRetainedTangent gamma beta × (ℝ × ℝ)

/-- The zero section of the signed chart. -/
def sixNodeSignedEndpointWeightChartOrigin
    (gamma beta : Fin 6) :
    SixNodeSignedEndpointWeightChartSpace gamma beta :=
  (0, (0, 0))

/-- Polynomial signed-amplitude reconstruction.  The pivot is retained and
absorbs the total inserted squared mass. -/
def sixNodeSignedEndpointWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointWeightChartSpace gamma beta → (Fin 6 → ℝ) :=
  fun p ↦ base + (p.1 : Fin 6 → ℝ) +
    Pi.single gamma (p.2.1 ^ 2) +
    Pi.single beta (p.2.2 ^ 2) -
    Pi.single pivot (p.2.1 ^ 2 + p.2.2 ^ 2)

@[simp]
theorem sixNodeSignedEndpointWeight_origin
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = base := by
  funext i
  simp [sixNodeSignedEndpointWeight,
    sixNodeSignedEndpointWeightChartOrigin, Pi.single_apply]

/-- The reconstruction preserves total mass exactly. -/
theorem sum_sixNodeSignedEndpointWeight
    {base : Fin 6 → ℝ} (hbase : ∑ i : Fin 6, base i = 1)
    (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) :
    ∑ i : Fin 6,
      sixNodeSignedEndpointWeight base gamma beta pivot p i = 1 := by
  have hv := p.1.property.1
  simp only [sixNodeSignedEndpointWeight, Pi.add_apply, Pi.sub_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [hbase, hv]

/-- Evaluation at the first omitted coordinate is exactly `x²`. -/
theorem sixNodeSignedEndpointWeight_gamma
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbase : base gamma = 0) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) :
    sixNodeSignedEndpointWeight base gamma beta pivot p gamma =
      p.2.1 ^ 2 := by
  have hv := p.1.property.2.1
  simp [sixNodeSignedEndpointWeight, Pi.single_apply, hbase, hv,
    hgb, hgp]

/-- Evaluation at the second omitted coordinate is exactly `y²`. -/
theorem sixNodeSignedEndpointWeight_beta
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbase : base beta = 0) (hgb : gamma ≠ beta)
    (hbp : beta ≠ pivot)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) :
    sixNodeSignedEndpointWeight base gamma beta pivot p beta =
      p.2.2 ^ 2 := by
  have hv := p.1.property.2.2
  simp [sixNodeSignedEndpointWeight, Pi.single_apply, hbase, hv,
    hgb, hgb.symm, hbp]

/-- Evenness in the lower signed amplitude. -/
theorem sixNodeSignedEndpointWeight_neg_lower
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta)
    (x y : ℝ) :
    sixNodeSignedEndpointWeight base gamma beta pivot (v, (-x, y)) =
      sixNodeSignedEndpointWeight base gamma beta pivot (v, (x, y)) := by
  simp [sixNodeSignedEndpointWeight]

/-- Evenness in the upper signed amplitude. -/
theorem sixNodeSignedEndpointWeight_neg_upper
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta)
    (x y : ℝ) :
    sixNodeSignedEndpointWeight base gamma beta pivot (v, (x, -y)) =
      sixNodeSignedEndpointWeight base gamma beta pivot (v, (x, y)) := by
  simp [sixNodeSignedEndpointWeight]

/-- The signed-amplitude reconstruction is globally smooth. -/
theorem contDiff_sixNodeSignedEndpointWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    ContDiff ℝ ⊤
      (sixNodeSignedEndpointWeight base gamma beta pivot) := by
  rw [contDiff_pi]
  intro i
  have hv : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (p.1 : Fin 6 → ℝ) i) := by
    exact (contDiff_apply ℝ (fun _ ↦ ℝ) i).comp
      ((sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.contDiff.comp
        (by fun_prop))
  unfold sixNodeSignedEndpointWeight
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> fun_prop

/-- The two-block return is smooth at the zero section whenever the
four displayed moment/energy denominators are nonzero at the boundary base.
No positivity of the omitted weights is assumed. -/
theorem contDiffAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun p ↦ threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hchart : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointWeight base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt
  have hreturn := contDiffAt_threeStepWeightReturn
    lam hdet henergy hdetNext henergyNext
  have hreturn' : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam)
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [sixNodeSignedEndpointWeight_origin] using hreturn
  simpa only [Function.comp_def] using hreturn'.comp
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) hchart

/-- The lower zero-amplitude face is preserved by the actual two-block
weight return. -/
theorem threeStepWeightReturn_sixNodeSignedEndpointWeight_gamma_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbase : base gamma = 0) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (y : ℝ) :
    threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (v, (0, y)))
        gamma = 0 := by
  apply threeStepWeightReturn_zero_of_zero
  simpa using sixNodeSignedEndpointWeight_gamma
    hbase hgb hgp (v, (0, y))

/-- The upper zero-amplitude face is likewise preserved. -/
theorem threeStepWeightReturn_sixNodeSignedEndpointWeight_beta_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbase : base beta = 0) (hgb : gamma ≠ beta)
    (hbp : beta ≠ pivot)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x : ℝ) :
    threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (v, (x, 0)))
        beta = 0 := by
  apply threeStepWeightReturn_zero_of_zero
  simpa using sixNodeSignedEndpointWeight_beta
    hbase hgb hbp (v, (x, 0))

/-- Evenness of the actual two-block return in the lower amplitude. -/
theorem threeStepWeightReturn_sixNodeSignedEndpointWeight_neg_lower
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta)
    (x y : ℝ) :
    threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (v, (-x, y))) =
      threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (v, (x, y))) := by
  rw [sixNodeSignedEndpointWeight_neg_lower]

/-- Evenness of the actual two-block return in the upper amplitude. -/
theorem threeStepWeightReturn_sixNodeSignedEndpointWeight_neg_upper
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta)
    (x y : ℝ) :
    threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (v, (x, -y))) =
      threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (v, (x, y))) := by
  rw [sixNodeSignedEndpointWeight_neg_upper]

end

end ProofProject
