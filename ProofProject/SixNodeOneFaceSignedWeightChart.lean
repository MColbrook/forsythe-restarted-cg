module

public import ProofProject.SixNodeSignedEndpointWeightChart

@[expose] public section


/-!
# A signed-amplitude chart at one deleted six-node coordinate

At a unique-zero completion face only one squared weight needs a signed
square root.  The other four probability-hyperplane directions remain
ordinary linear directions.  This chart is therefore five-dimensional even
at its zero section, unlike the two-face chart whose retained tangent freezes
two coordinates.

The missing weight is `x^2` and the same mass is removed at one retained
pivot.  This makes nonnegativity of the missing weight automatic on the
whole chart and gives the exact one-face variable needed by the returned
normal barrier.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

set_option maxHeartbeats 1200000

/-- Probability tangents which preserve one deleted coordinate. -/
def sixNodeOneFaceRetainedTangent
    (alpha : Fin 6) : Submodule ℝ (Fin 6 → ℝ) where
  carrier := {v | (∑ i : Fin 6, v i = 0) ∧ v alpha = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    constructor
    · simp only [Pi.add_apply, Finset.sum_add_distrib, ha.1, hb.1,
        add_zero]
    · simp [ha.2, hb.2]
  smul_mem' := by
    intro c v hv
    constructor
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv.1,
        mul_zero]
    · simp [hv.2]

/-- Coordinates of a one-loss signed chart. -/
abbrev SixNodeOneFaceWeightChartSpace (alpha : Fin 6) :=
  sixNodeOneFaceRetainedTangent alpha × ℝ

/-- The zero section of the one-loss signed chart. -/
def sixNodeOneFaceWeightChartOrigin (alpha : Fin 6) :
    SixNodeOneFaceWeightChartSpace alpha :=
  (0, 0)

/-- Insert one signed squared amplitude and compensate at a retained pivot. -/
def sixNodeOneFaceWeight
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    SixNodeOneFaceWeightChartSpace alpha → (Fin 6 → ℝ) :=
  fun p ↦ base + (p.1 : Fin 6 → ℝ) +
    Pi.single alpha (p.2 ^ 2) - Pi.single pivot (p.2 ^ 2)

@[simp]
theorem sixNodeOneFaceWeight_origin
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    sixNodeOneFaceWeight base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) = base := by
  funext i
  simp [sixNodeOneFaceWeight, sixNodeOneFaceWeightChartOrigin,
    Pi.single_apply]

/-- The reconstruction preserves total mass exactly. -/
theorem sum_sixNodeOneFaceWeight
    {base : Fin 6 → ℝ} (hbase : ∑ i : Fin 6, base i = 1)
    (alpha pivot : Fin 6) (p : SixNodeOneFaceWeightChartSpace alpha) :
    ∑ i : Fin 6, sixNodeOneFaceWeight base alpha pivot p i = 1 := by
  have hv := p.1.property.1
  simp only [sixNodeOneFaceWeight, Pi.add_apply, Pi.sub_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [hbase, hv]

/-- The deleted coordinate is exactly the squared signed amplitude. -/
theorem sixNodeOneFaceWeight_alpha
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbase : base alpha = 0) (hap : alpha ≠ pivot)
    (p : SixNodeOneFaceWeightChartSpace alpha) :
    sixNodeOneFaceWeight base alpha pivot p alpha = p.2 ^ 2 := by
  have hv := p.1.property.2
  simp [sixNodeOneFaceWeight, Pi.single_apply, hbase, hv, hap]

/-- Every retained non-pivot coordinate is affine in the retained tangent. -/
theorem sixNodeOneFaceWeight_retained
    {base : Fin 6 → ℝ} {alpha pivot i : Fin 6}
    (hia : i ≠ alpha) (hip : i ≠ pivot)
    (p : SixNodeOneFaceWeightChartSpace alpha) :
    sixNodeOneFaceWeight base alpha pivot p i = base i + p.1.1 i := by
  simp [sixNodeOneFaceWeight, Pi.single_apply, hia, hip]

/-- The chart is even in its signed amplitude. -/
theorem sixNodeOneFaceWeight_neg
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (v : sixNodeOneFaceRetainedTangent alpha) (x : ℝ) :
    sixNodeOneFaceWeight base alpha pivot (v, -x) =
      sixNodeOneFaceWeight base alpha pivot (v, x) := by
  simp [sixNodeOneFaceWeight]

/-- The one-face signed reconstruction is polynomial, hence smooth. -/
theorem contDiff_sixNodeOneFaceWeight
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    ContDiff ℝ ⊤ (sixNodeOneFaceWeight base alpha pivot) := by
  rw [contDiff_pi]
  intro i
  have hv : ContDiff ℝ ⊤
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        (p.1 : Fin 6 → ℝ) i) := by
    exact (contDiff_apply ℝ (fun _ ↦ ℝ) i).comp
      ((sixNodeOneFaceRetainedTangent alpha).subtypeL.contDiff.comp
        (by fun_prop))
  unfold sixNodeOneFaceWeight
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> fun_prop

/-- The one-face reconstruction is polynomial, hence real analytic. -/
theorem analyticAt_sixNodeOneFaceWeight
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) :
    AnalyticAt ℝ (sixNodeOneFaceWeight base alpha pivot) p := by
  have hp1 : AnalyticAt ℝ
      (fun q : SixNodeOneFaceWeightChartSpace alpha ↦ q.1) p :=
    analyticAt_fst
  have hp2 : AnalyticAt ℝ
      (fun q : SixNodeOneFaceWeightChartSpace alpha ↦ q.2) p :=
    analyticAt_snd
  have hretained : AnalyticAt ℝ
      (fun q : SixNodeOneFaceWeightChartSpace alpha ↦
        (q.1 : Fin 6 → ℝ)) p := by
    have hsub :=
      (sixNodeOneFaceRetainedTangent alpha).subtypeL.analyticAt p.1
    simpa only [Function.comp_def, Submodule.subtypeL_apply] using
      hsub.comp hp1
  apply AnalyticAt.pi
  intro i
  have hretained_i : AnalyticAt ℝ
      (fun q : SixNodeOneFaceWeightChartSpace alpha ↦
        (q.1 : Fin 6 → ℝ) i) p := by
    exact ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt
      (p.1 : Fin 6 → ℝ)).comp
        (f := fun q : SixNodeOneFaceWeightChartSpace alpha ↦
          (q.1 : Fin 6 → ℝ)) hretained
  have halpha : AnalyticAt ℝ
      (fun q : SixNodeOneFaceWeightChartSpace alpha ↦
        (Pi.single alpha (q.2 ^ 2) : Fin 6 → ℝ) i) p := by
    by_cases h : alpha = i
    · subst i
      simp only [Pi.single_eq_same]
      exact hp2.pow 2
    · simp only [Pi.single_apply, if_neg (Ne.symm h)]
      exact analyticAt_const
  have hpivot : AnalyticAt ℝ
      (fun q : SixNodeOneFaceWeightChartSpace alpha ↦
        (Pi.single pivot (q.2 ^ 2) : Fin 6 → ℝ) i) p := by
    by_cases h : pivot = i
    · subst i
      simp only [Pi.single_eq_same]
      exact hp2.pow 2
    · simp only [Pi.single_apply, if_neg (Ne.symm h)]
      exact analyticAt_const
  change AnalyticAt ℝ (fun q ↦
    base i + (q.1 : Fin 6 → ℝ) i +
      (Pi.single alpha (q.2 ^ 2) : Fin 6 → ℝ) i -
        (Pi.single pivot (q.2 ^ 2) : Fin 6 → ℝ) i) p
  exact ((analyticAt_const.add hretained_i).add halpha).sub hpivot

/-- Regular moment and energy denominators persist in the one-face chart. -/
theorem eventually_sixNodeOneFaceWeight_regular_denominators
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      (finiteMomentGram 3 lam
          (sixNodeOneFaceWeight base alpha pivot p)).det ≠ 0 ∧
      threeStepWeightEnergy lam
          (sixNodeOneFaceWeight base alpha pivot p) ≠ 0 ∧
      (finiteMomentGram 3 lam
          (threeStepWeightMap lam
            (sixNodeOneFaceWeight base alpha pivot p))).det ≠ 0 ∧
      threeStepWeightEnergy lam
          (threeStepWeightMap lam
            (sixNodeOneFaceWeight base alpha pivot p)) ≠ 0 := by
  let W := sixNodeOneFaceWeight base alpha pivot
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  have hW : ContinuousAt W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).continuous.continuousAt
  have hW0 : W origin = base := by simp [W, origin]
  have hdetCont : ContinuousAt
      (fun p ↦ (finiteMomentGram 3 lam (W p)).det) origin := by
    exact (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hW
  have henergyCont : ContinuousAt
      (fun p ↦ threeStepWeightEnergy lam (W p)) origin := by
    have hout := (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt
    have hout' : ContinuousAt (threeStepWeightEnergy lam) (W origin) := by
      simpa only [hW0] using hout
    exact hout'.tendsto.comp hW.tendsto
  have hmap : ContinuousAt (fun p ↦ threeStepWeightMap lam (W p))
      origin := by
    have hout := (contDiffAt_threeStepWeightMap lam hdet henergy).continuousAt
    have hout' : ContinuousAt (threeStepWeightMap lam) (W origin) := by
      simpa only [hW0] using hout
    exact hout'.comp hW
  have hdetNextCont : ContinuousAt
      (fun p ↦ (finiteMomentGram 3 lam
        (threeStepWeightMap lam (W p))).det) origin := by
    exact (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hmap
  have henergyNextCont : ContinuousAt
      (fun p ↦ threeStepWeightEnergy lam
        (threeStepWeightMap lam (W p))) origin := by
    have hout :=
      (contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt
    have hout' : ContinuousAt (threeStepWeightEnergy lam)
        (threeStepWeightMap lam (W origin)) := by
      simpa only [hW0] using hout
    exact hout'.tendsto.comp hmap.tendsto
  have hdet0 : (fun p ↦
      (finiteMomentGram 3 lam (W p)).det) origin ≠ 0 := by
    simpa only [hW0] using hdet
  have henergy0 : (fun p ↦
      threeStepWeightEnergy lam (W p)) origin ≠ 0 := by
    simpa only [hW0] using henergy
  have hdetNext0 : (fun p ↦
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam (W p))).det) origin ≠ 0 := by
    simpa only [hW0] using hdetNext
  have henergyNext0 : (fun p ↦
      threeStepWeightEnergy lam
        (threeStepWeightMap lam (W p))) origin ≠ 0 := by
    simpa only [hW0] using henergyNext
  filter_upwards [hdetCont.eventually_ne hdet0,
      henergyCont.eventually_ne henergy0,
      hdetNextCont.eventually_ne hdetNext0,
      henergyNextCont.eventually_ne henergyNext0] with p hp hE hpNext hENext
  exact ⟨hp, hE, hpNext, hENext⟩

/-- Retained coordinates stay positive near a unique-zero base. -/
theorem eventually_sixNodeOneFaceWeight_retained_positive
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbase : ∀ i, i ≠ alpha → 0 < base i) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ∀ i, i ≠ alpha →
        0 < sixNodeOneFaceWeight base alpha pivot p i := by
  let W := sixNodeOneFaceWeight base alpha pivot
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  have hW : ContinuousAt W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).continuous.continuousAt
  apply Filter.eventually_all.mpr
  intro i
  have hi : ContinuousAt (fun p ↦ W p i) origin :=
    (continuous_apply i).continuousAt.comp hW
  have hi0 : W origin i = base i := by simp [W, origin]
  by_cases hia : i = alpha
  · filter_upwards [] with p
    intro hne
    exact (hne hia).elim
  · have ht : Tendsto (fun p ↦ W p i) (nhds origin) (nhds (base i)) := by
      simpa only [hi0] using hi.tendsto
    filter_upwards [ht.eventually (eventually_gt_nhds (hbase i hia))] with p hp
    intro _
    exact hp

end

end ProofProject
