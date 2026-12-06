module

public import ProofProject.SixNodeOneFaceSignedWeightChart

@[expose] public section


/-!
# Sampling actual weights in a one-face signed chart

At a probability weight with one limiting zero coordinate, take the
nonnegative square root of that coordinate and transfer its mass to a fixed
retained pivot.  The resulting retained displacement lies in the one-face
probability tangent, reconstructs the original weight exactly, and tends to
the chart origin whenever the weights tend to their one-face base.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

set_option maxHeartbeats 1200000

/-- Retained displacement after removing the missing-coordinate mass and
putting it back at the retained pivot. -/
def sixNodeOneFaceRetainedRaw
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  w - base - Pi.single alpha (w alpha) + Pi.single pivot (w alpha)

theorem sum_sixNodeOneFaceRetainedRaw
    {base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1) :
    ∑ i : Fin 6,
      sixNodeOneFaceRetainedRaw base alpha pivot w i = 0 := by
  simp only [sixNodeOneFaceRetainedRaw, Pi.sub_apply, Pi.add_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [hbaseSum, hwSum]

theorem sixNodeOneFaceRetainedRaw_alpha
    {base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot) :
    sixNodeOneFaceRetainedRaw base alpha pivot w alpha = 0 := by
  simp [sixNodeOneFaceRetainedRaw, Pi.single_apply, hbaseAlpha, hap]

/-- The retained ambient displacement as an element of the tangent
submodule. -/
def sixNodeOneFaceRetainedOfWeight
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : Fin 6 → ℝ) (hwSum : ∑ i : Fin 6, w i = 1) :
    sixNodeOneFaceRetainedTangent alpha :=
  ⟨sixNodeOneFaceRetainedRaw base alpha pivot w,
    sum_sixNodeOneFaceRetainedRaw hbaseSum hwSum,
    sixNodeOneFaceRetainedRaw_alpha hbaseAlpha hap⟩

/-- Direct signed source coordinates of an actual probability weight. -/
def sixNodeOneFaceSourceOfWeight
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : Fin 6 → ℝ) (hwSum : ∑ i : Fin 6, w i = 1) :
    SixNodeOneFaceWeightChartSpace alpha :=
  (sixNodeOneFaceRetainedOfWeight base alpha pivot hbaseAlpha hap
      hbaseSum w hwSum,
    Real.sqrt (w alpha))

/-- An ambient extension of the retained displacement. The last pivot
correction projects an arbitrary vector to the mass-one affine hyperplane;
it vanishes on probability weights. -/
def sixNodeOneFaceAmbientRetainedRaw
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  sixNodeOneFaceRetainedRaw base alpha pivot w -
    Pi.single pivot ((∑ i : Fin 6, w i) - 1)

theorem sum_sixNodeOneFaceAmbientRetainedRaw
    {base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    ∑ i : Fin 6,
      sixNodeOneFaceAmbientRetainedRaw base alpha pivot w i = 0 := by
  simp only [sixNodeOneFaceAmbientRetainedRaw,
    sixNodeOneFaceRetainedRaw, Pi.sub_apply, Pi.add_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [hbaseSum]

theorem sixNodeOneFaceAmbientRetainedRaw_alpha
    {base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot) :
    sixNodeOneFaceAmbientRetainedRaw base alpha pivot w alpha = 0 := by
  simp [sixNodeOneFaceAmbientRetainedRaw,
    sixNodeOneFaceRetainedRaw, Pi.single_apply, hbaseAlpha, hap]

theorem continuous_sixNodeOneFaceAmbientRetainedRaw
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    Continuous (sixNodeOneFaceAmbientRetainedRaw base alpha pivot) := by
  apply continuous_pi
  intro i
  unfold sixNodeOneFaceAmbientRetainedRaw sixNodeOneFaceRetainedRaw
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> fun_prop

/-- Continuous ambient source used to pull a chart neighbourhood back to an
open set of weight space. -/
def sixNodeOneFaceAmbientSource
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    (Fin 6 → ℝ) → SixNodeOneFaceWeightChartSpace alpha :=
  fun w ↦
    (⟨sixNodeOneFaceAmbientRetainedRaw base alpha pivot w,
      sum_sixNodeOneFaceAmbientRetainedRaw hbaseSum,
      sixNodeOneFaceAmbientRetainedRaw_alpha hbaseAlpha hap⟩,
      Real.sqrt (w alpha))

theorem continuous_sixNodeOneFaceAmbientSource
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    Continuous
      (sixNodeOneFaceAmbientSource base alpha pivot
        hbaseAlpha hap hbaseSum) := by
  apply Continuous.prodMk
  · exact Continuous.subtype_mk
      (continuous_sixNodeOneFaceAmbientRetainedRaw base alpha pivot) _
  · exact Real.continuous_sqrt.comp (continuous_apply alpha)

/-- On the mass-one hyperplane the ambient source is the direct source. -/
theorem sixNodeOneFaceAmbientSource_eq_sourceOfWeight
    {base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1) :
    sixNodeOneFaceAmbientSource base alpha pivot hbaseAlpha hap hbaseSum w =
      sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hbaseSum
        w hwSum := by
  apply Prod.ext
  · apply Subtype.ext
    simp [sixNodeOneFaceAmbientSource, sixNodeOneFaceSourceOfWeight,
      sixNodeOneFaceRetainedOfWeight, sixNodeOneFaceAmbientRetainedRaw,
      hwSum]
  · rfl

@[simp]
theorem sixNodeOneFaceAmbientSource_self
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    sixNodeOneFaceAmbientSource base alpha pivot hbaseAlpha hap hbaseSum base =
      sixNodeOneFaceWeightChartOrigin alpha := by
  rw [sixNodeOneFaceAmbientSource_eq_sourceOfWeight
    hbaseAlpha hap hbaseSum hbaseSum]
  apply Prod.ext
  · apply Subtype.ext
    simp [sixNodeOneFaceSourceOfWeight, sixNodeOneFaceRetainedOfWeight,
      sixNodeOneFaceRetainedRaw, sixNodeOneFaceWeightChartOrigin,
      hbaseAlpha]
  · simp [sixNodeOneFaceSourceOfWeight, sixNodeOneFaceWeightChartOrigin,
      hbaseAlpha]

/-- The direct one-face source reconstructs the supplied weight exactly. -/
theorem sixNodeOneFaceWeight_sourceOfWeight
    {base w : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1)
    (hwAlpha : 0 ≤ w alpha) :
    sixNodeOneFaceWeight base alpha pivot
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum w hwSum) = w := by
  change base + sixNodeOneFaceRetainedRaw base alpha pivot w +
      Pi.single alpha (Real.sqrt (w alpha) ^ 2) -
        Pi.single pivot (Real.sqrt (w alpha) ^ 2) = w
  rw [Real.sq_sqrt hwAlpha]
  unfold sixNodeOneFaceRetainedRaw
  abel

/-- On the nonnegative signed half-chart, direct sampling is inverse to the
one-face weight reconstruction. -/
theorem sixNodeOneFaceSourceOfWeight_weight_eq_self
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (p : SixNodeOneFaceWeightChartSpace alpha) (hx : 0 ≤ p.2) :
    sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hbaseSum
        (sixNodeOneFaceWeight base alpha pivot p)
        (sum_sixNodeOneFaceWeight hbaseSum alpha pivot p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    have halpha := sixNodeOneFaceWeight_alpha hbaseAlpha hap p
    change sixNodeOneFaceRetainedRaw base alpha pivot
        (sixNodeOneFaceWeight base alpha pivot p) = p.1
    unfold sixNodeOneFaceRetainedRaw
    rw [halpha]
    unfold sixNodeOneFaceWeight
    abel
  · change Real.sqrt
        (sixNodeOneFaceWeight base alpha pivot p alpha) = p.2
    rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap, Real.sqrt_sq hx]

theorem continuous_sixNodeOneFaceRetainedRaw
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    Continuous (sixNodeOneFaceRetainedRaw base alpha pivot) := by
  apply continuous_pi
  intro i
  unfold sixNodeOneFaceRetainedRaw
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> fun_prop

@[simp]
theorem sixNodeOneFaceRetainedRaw_self
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) :
    sixNodeOneFaceRetainedRaw base alpha pivot base = 0 := by
  funext i
  simp [sixNodeOneFaceRetainedRaw, hbaseAlpha]

/-- Convergent probability weights lift to convergent one-face signed
sources, with the limiting weight expressed in the same chart.  This is the
nearby-target form needed when one fixed boundary chart is used for all
cluster points in a small neighbourhood. -/
theorem tendsto_sixNodeOneFaceSourceOfWeight
    {base target : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (htargetSum : ∑ i : Fin 6, target i = 1)
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto w atTop (nhds target)) :
    Tendsto
      (fun n ↦ sixNodeOneFaceSourceOfWeight base alpha pivot
        hbaseAlpha hap hbaseSum (w n) (hwSum n))
      atTop
      (nhds (sixNodeOneFaceSourceOfWeight base alpha pivot
        hbaseAlpha hap hbaseSum target htargetSum)) := by
  have hwAlpha : Tendsto (fun n ↦ w n alpha) atTop
      (nhds (target alpha)) := (tendsto_pi_nhds.1 hw) alpha
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (w n alpha)) atTop
      (nhds (Real.sqrt (target alpha))) :=
    (Real.continuous_sqrt.tendsto (target alpha)).comp hwAlpha
  have hraw : Tendsto
      (fun n ↦ sixNodeOneFaceRetainedRaw base alpha pivot (w n))
      atTop
      (nhds (sixNodeOneFaceRetainedRaw base alpha pivot target)) :=
    (continuous_sixNodeOneFaceRetainedRaw base alpha pivot)
      |>.continuousAt.tendsto.comp hw
  have htangent : Tendsto
      (fun n ↦ sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hbaseSum (w n) (hwSum n)) atTop
      (nhds (sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hbaseSum target htargetSum)) := by
    rw [tendsto_subtype_rng]
    exact hraw
  exact htangent.prodMk_nhds hsqrt

/-- Convergent probability weights lift to convergent one-face signed
sources. -/
theorem tendsto_sixNodeOneFaceSourceOfWeight_origin
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto w atTop (nhds base)) :
    Tendsto
      (fun n ↦ sixNodeOneFaceSourceOfWeight base alpha pivot
        hbaseAlpha hap hbaseSum (w n) (hwSum n))
      atTop (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
  have hwAlpha : Tendsto (fun n ↦ w n alpha) atTop
      (nhds (base alpha)) := (tendsto_pi_nhds.1 hw) alpha
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (w n alpha)) atTop
      (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto (base alpha)).comp hwAlpha
    change Tendsto (fun n ↦ Real.sqrt (w n alpha)) atTop
      (nhds (Real.sqrt (base alpha))) at h
    simpa only [hbaseAlpha, Real.sqrt_zero] using h
  have hraw : Tendsto
      (fun n ↦ sixNodeOneFaceRetainedRaw base alpha pivot (w n))
      atTop (nhds 0) := by
    have h := (continuous_sixNodeOneFaceRetainedRaw base alpha pivot)
      |>.continuousAt.tendsto.comp hw
    change Tendsto
      (fun n ↦ sixNodeOneFaceRetainedRaw base alpha pivot (w n)) atTop
      (nhds (sixNodeOneFaceRetainedRaw base alpha pivot base)) at h
    simpa only [sixNodeOneFaceRetainedRaw_self hbaseAlpha] using h
  have htangent : Tendsto
      (fun n ↦ sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hbaseSum (w n) (hwSum n)) atTop (nhds 0) := by
    rw [tendsto_subtype_rng]
    exact hraw
  have hpair := htangent.prodMk_nhds hsqrt
  simpa only [sixNodeOneFaceSourceOfWeight,
    sixNodeOneFaceWeightChartOrigin] using hpair

end

end ProofProject
