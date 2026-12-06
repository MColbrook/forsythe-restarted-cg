module

public import ProofProject.SixNodeCompletionCompactMovingTwoFaceFamily
public import ProofProject.SixNodeCompletionRootRecovery
public import ProofProject.SixNodeCompletionPseudoOrbitRecurrence
public import ProofProject.SixNodeCompletionSignedChordTransport

@[expose] public section


/-!
# Direct completion weights in a signed two-endpoint chart

The signed endpoint inverse-function chart is parameterized by two signed
amplitudes and a retained tangent.  Nonnegative probability weights determine these coordinates.

For a two-face base `base`, the endpoint amplitudes are the nonnegative
square roots of the corresponding weights.  Their masses are removed from
the two omitted coordinates and put back at the retained pivot when the
retained tangent is formed.  The signed polynomial reconstruction is then
*exactly* the original weight.  Moreover, weights converging to the two-face
base give source coordinates converging to the zero section.  Consequently
they eventually belong to every local signed chart at that base, and their
moving-normal targets converge to the target germ center.

This is independent of completion-specific root selection: it
is the reusable analytic sampling step once a canonical two-face base and
one of the four endpoint indices have been chosen.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 2000000

/-- The ambient retained part of a weight relative to a two-face base.
Endpoint mass is transferred to the pivot so that the total sum is zero. -/
def sixNodeSignedEndpointRetainedRaw
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  w - base - Pi.single gamma (w gamma) - Pi.single beta (w beta) +
    Pi.single pivot (w gamma + w beta)

theorem sum_sixNodeSignedEndpointRetainedRaw
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1) :
    ∑ i : Fin 6,
      sixNodeSignedEndpointRetainedRaw base gamma beta pivot w i = 0 := by
  simp only [sixNodeSignedEndpointRetainedRaw, Pi.sub_apply, Pi.add_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [hbaseSum, hwSum]

theorem sixNodeSignedEndpointRetainedRaw_gamma
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) :
    sixNodeSignedEndpointRetainedRaw base gamma beta pivot w gamma = 0 := by
  simp [sixNodeSignedEndpointRetainedRaw, Pi.single_apply, hbaseGamma,
    hgb, hgp]

theorem sixNodeSignedEndpointRetainedRaw_beta
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseBeta : base beta = 0) (hgb : gamma ≠ beta)
    (hbp : beta ≠ pivot) :
    sixNodeSignedEndpointRetainedRaw base gamma beta pivot w beta = 0 := by
  simp [sixNodeSignedEndpointRetainedRaw, Pi.single_apply, hbaseBeta,
    hgb, hgb.symm, hbp]

/-- The retained ambient expression, regarded as the retained tangent. -/
def sixNodeSignedEndpointRetainedOfWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : Fin 6 → ℝ) (hwSum : ∑ i : Fin 6, w i = 1) :
    sixNodeSignedEndpointRetainedTangent gamma beta :=
  ⟨sixNodeSignedEndpointRetainedRaw base gamma beta pivot w,
    sum_sixNodeSignedEndpointRetainedRaw hbaseSum hwSum,
    sixNodeSignedEndpointRetainedRaw_gamma hbaseGamma hgb hgp,
    sixNodeSignedEndpointRetainedRaw_beta hbaseBeta hgb hbp⟩

/-- Direct signed source coordinates for a nonnegative endpoint weight. -/
def sixNodeSignedEndpointSourceOfWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : Fin 6 → ℝ) (hwSum : ∑ i : Fin 6, w i = 1) :
    SixNodeSignedEndpointParameterizedSource gamma beta :=
  ((Real.sqrt (w gamma), Real.sqrt (w beta)),
    sixNodeSignedEndpointRetainedOfWeight base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum)

/-! ## Continuous ambient extensions

The direct source above is indexed by a proof that the supplied weight has
mass one. Local compactness arguments need an continuous map on the
ambient weight space in order to pull source neighbourhoods back to open
sets. The following pivot correction removes the mass defect; it vanishes
identically on the probability hyperplane. -/

/-- Ambient retained displacement, with the total-mass defect transferred
to the retained pivot. -/
def sixNodeSignedEndpointAmbientRetainedRaw
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  sixNodeSignedEndpointRetainedRaw base gamma beta pivot w -
    Pi.single pivot ((∑ i : Fin 6, w i) - 1)

theorem sum_sixNodeSignedEndpointAmbientRetainedRaw
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    ∑ i : Fin 6,
      sixNodeSignedEndpointAmbientRetainedRaw
        base gamma beta pivot w i = 0 := by
  simp only [sixNodeSignedEndpointAmbientRetainedRaw,
    sixNodeSignedEndpointRetainedRaw, Pi.sub_apply, Pi.add_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [hbaseSum]

theorem sixNodeSignedEndpointAmbientRetainedRaw_gamma
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) :
    sixNodeSignedEndpointAmbientRetainedRaw
        base gamma beta pivot w gamma = 0 := by
  simp [sixNodeSignedEndpointAmbientRetainedRaw,
    sixNodeSignedEndpointRetainedRaw, Pi.single_apply, hbaseGamma, hgb, hgp]

theorem sixNodeSignedEndpointAmbientRetainedRaw_beta
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseBeta : base beta = 0) (hgb : gamma ≠ beta)
    (hbp : beta ≠ pivot) :
    sixNodeSignedEndpointAmbientRetainedRaw
        base gamma beta pivot w beta = 0 := by
  simp [sixNodeSignedEndpointAmbientRetainedRaw,
    sixNodeSignedEndpointRetainedRaw, Pi.single_apply, hbaseBeta,
    hgb, hgb.symm, hbp]

theorem continuous_sixNodeSignedEndpointAmbientRetainedRaw
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    Continuous
      (sixNodeSignedEndpointAmbientRetainedRaw base gamma beta pivot) := by
  apply continuous_pi
  intro i
  unfold sixNodeSignedEndpointAmbientRetainedRaw
    sixNodeSignedEndpointRetainedRaw
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> fun_prop

/-- Continuous ambient extension of the two-endpoint signed source. -/
def sixNodeSignedEndpointAmbientSource
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    (Fin 6 → ℝ) → SixNodeSignedEndpointParameterizedSource gamma beta :=
  fun w ↦
    ((Real.sqrt (w gamma), Real.sqrt (w beta)),
      ⟨sixNodeSignedEndpointAmbientRetainedRaw base gamma beta pivot w,
        sum_sixNodeSignedEndpointAmbientRetainedRaw hbaseSum,
        sixNodeSignedEndpointAmbientRetainedRaw_gamma
          hbaseGamma hgb hgp,
        sixNodeSignedEndpointAmbientRetainedRaw_beta
          hbaseBeta hgb hbp⟩)

theorem continuous_sixNodeSignedEndpointAmbientSource
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    Continuous
      (sixNodeSignedEndpointAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum) := by
  apply Continuous.prodMk
  · exact (Real.continuous_sqrt.comp (continuous_apply gamma)).prodMk
      (Real.continuous_sqrt.comp (continuous_apply beta))
  · exact Continuous.subtype_mk
      (continuous_sixNodeSignedEndpointAmbientRetainedRaw
        base gamma beta pivot) _

/-- On the probability hyperplane the ambient source is the direct source. -/
theorem sixNodeSignedEndpointAmbientSource_eq_sourceOfWeight
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1) :
    sixNodeSignedEndpointAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w =
      sixNodeSignedEndpointSourceOfWeight base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [sixNodeSignedEndpointAmbientSource,
      sixNodeSignedEndpointSourceOfWeight,
      sixNodeSignedEndpointRetainedOfWeight,
      sixNodeSignedEndpointAmbientRetainedRaw, hwSum]

@[simp]
theorem sixNodeSignedEndpointAmbientSource_self
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    sixNodeSignedEndpointAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum base = 0 := by
  rw [sixNodeSignedEndpointAmbientSource_eq_sourceOfWeight
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hbaseSum]
  apply Prod.ext
  · simp [sixNodeSignedEndpointSourceOfWeight, hbaseGamma, hbaseBeta]
  · apply Subtype.ext
    simp [sixNodeSignedEndpointSourceOfWeight,
      sixNodeSignedEndpointRetainedOfWeight,
      sixNodeSignedEndpointRetainedRaw, hbaseGamma, hbaseBeta]

/-- Lower collision ordering of the direct signed source of a probability
weight.  This definition belongs with the source adapter so that both its
ambient and probability-hyperplane forms share one dependency boundary. -/
def sixNodeSignedEndpointLowerRawSourceOfWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : Fin 6 → ℝ) (hwSum : ∑ i : Fin 6, w i = 1) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  let source := sixNodeSignedEndpointSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      w hwSum
  ((source.2, source.1.1), source.1.2)

/-- Upper collision ordering of the same direct signed source. -/
def sixNodeSignedEndpointUpperRawSourceOfWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : Fin 6 → ℝ) (hwSum : ∑ i : Fin 6, w i = 1) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  let source := sixNodeSignedEndpointSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      w hwSum
  ((source.2, source.1.2), source.1.1)

/-- Lower collision ordering of the ambient signed source. -/
def sixNodeSignedEndpointLowerRawAmbientSource
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    (Fin 6 → ℝ) →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  fun w ↦
    let source := sixNodeSignedEndpointAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w
    ((source.2, source.1.1), source.1.2)

/-- Upper collision ordering of the ambient signed source. -/
def sixNodeSignedEndpointUpperRawAmbientSource
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    (Fin 6 → ℝ) →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  fun w ↦
    let source := sixNodeSignedEndpointAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w
    ((source.2, source.1.2), source.1.1)

theorem continuous_sixNodeSignedEndpointLowerRawAmbientSource
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    Continuous
      (sixNodeSignedEndpointLowerRawAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum) := by
  change Continuous (fun w ↦
    let source := sixNodeSignedEndpointAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w
    ((source.2, source.1.1), source.1.2))
  have hsource :=
    continuous_sixNodeSignedEndpointAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
  exact ((hsource.snd.prodMk hsource.fst.fst).prodMk hsource.fst.snd)

theorem continuous_sixNodeSignedEndpointUpperRawAmbientSource
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    Continuous
      (sixNodeSignedEndpointUpperRawAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum) := by
  change Continuous (fun w ↦
    let source := sixNodeSignedEndpointAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w
    ((source.2, source.1.2), source.1.1))
  have hsource :=
    continuous_sixNodeSignedEndpointAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
  exact ((hsource.snd.prodMk hsource.fst.snd).prodMk hsource.fst.fst)

theorem sixNodeSignedEndpointLowerRawAmbientSource_eq_sourceOfWeight
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1) :
    sixNodeSignedEndpointLowerRawAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w =
      sixNodeSignedEndpointLowerRawSourceOfWeight base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum := by
  unfold sixNodeSignedEndpointLowerRawAmbientSource
    sixNodeSignedEndpointLowerRawSourceOfWeight
  rw [sixNodeSignedEndpointAmbientSource_eq_sourceOfWeight
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum]

theorem sixNodeSignedEndpointUpperRawAmbientSource_eq_sourceOfWeight
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1) :
    sixNodeSignedEndpointUpperRawAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w =
      sixNodeSignedEndpointUpperRawSourceOfWeight base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum := by
  unfold sixNodeSignedEndpointUpperRawAmbientSource
    sixNodeSignedEndpointUpperRawSourceOfWeight
  rw [sixNodeSignedEndpointAmbientSource_eq_sourceOfWeight
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum]

@[simp]
theorem sixNodeSignedEndpointLowerRawAmbientSource_self
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    sixNodeSignedEndpointLowerRawAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum base = 0 := by
  simp [sixNodeSignedEndpointLowerRawAmbientSource,
    sixNodeSignedEndpointAmbientSource_self hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum]

@[simp]
theorem sixNodeSignedEndpointUpperRawAmbientSource_self
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    sixNodeSignedEndpointUpperRawAmbientSource base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum base = 0 := by
  simp [sixNodeSignedEndpointUpperRawAmbientSource,
    sixNodeSignedEndpointAmbientSource_self hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum]

/-- The direct signed source reconstructs the supplied weight exactly. -/
theorem sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1)
    (hwGamma : 0 ≤ w gamma) (hwBeta : 0 ≤ w beta) :
    sixNodeSignedEndpointParameterizedWeight base gamma beta pivot
        (sixNodeSignedEndpointSourceOfWeight base gamma beta pivot
          hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum) =
      w := by
  change base +
      (sixNodeSignedEndpointRetainedRaw base gamma beta pivot w) +
      Pi.single gamma (Real.sqrt (w gamma) ^ 2) +
      Pi.single beta (Real.sqrt (w beta) ^ 2) -
      Pi.single pivot
        (Real.sqrt (w gamma) ^ 2 + Real.sqrt (w beta) ^ 2) = w
  rw [Real.sq_sqrt hwGamma, Real.sq_sqrt hwBeta]
  unfold sixNodeSignedEndpointRetainedRaw
  abel

/-- The ambient retained expression depends continuously on the weight. -/
theorem continuous_sixNodeSignedEndpointRetainedRaw
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    Continuous (sixNodeSignedEndpointRetainedRaw base gamma beta pivot) := by
  apply continuous_pi
  intro i
  unfold sixNodeSignedEndpointRetainedRaw
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> fun_prop

/-- At a two-face base the raw retained expression vanishes. -/
@[simp]
theorem sixNodeSignedEndpointRetainedRaw_self
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    sixNodeSignedEndpointRetainedRaw base gamma beta pivot base = 0 := by
  funext i
  simp [sixNodeSignedEndpointRetainedRaw, hbaseGamma, hbaseBeta]

/-- Convergence of probability weights to the two-face base lifts to
convergence of their direct signed source coordinates to the zero section. -/
theorem tendsto_sixNodeSignedEndpointSourceOfWeight_zero
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto w atTop (nhds base)) :
    Tendsto
      (fun n ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n))
      atTop (nhds 0) := by
  have hwGamma : Tendsto (fun n ↦ w n gamma) atTop
      (nhds (base gamma)) := (tendsto_pi_nhds.1 hw) gamma
  have hwBeta : Tendsto (fun n ↦ w n beta) atTop
      (nhds (base beta)) := (tendsto_pi_nhds.1 hw) beta
  have hsqrtGamma : Tendsto (fun n ↦ Real.sqrt (w n gamma)) atTop
      (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto (base gamma)).comp hwGamma
    change Tendsto (fun n ↦ Real.sqrt (w n gamma)) atTop
      (nhds (Real.sqrt (base gamma))) at h
    simpa only [hbaseGamma, Real.sqrt_zero] using h
  have hsqrtBeta : Tendsto (fun n ↦ Real.sqrt (w n beta)) atTop
      (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto (base beta)).comp hwBeta
    change Tendsto (fun n ↦ Real.sqrt (w n beta)) atTop
      (nhds (Real.sqrt (base beta))) at h
    simpa only [hbaseBeta, Real.sqrt_zero] using h
  have hraw : Tendsto
      (fun n ↦ sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot (w n)) atTop (nhds 0) := by
    have h := (continuous_sixNodeSignedEndpointRetainedRaw
      base gamma beta pivot).continuousAt.tendsto.comp hw
    change Tendsto
      (fun n ↦ sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot (w n)) atTop
      (nhds (sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot base)) at h
    simpa only [sixNodeSignedEndpointRetainedRaw_self
      hbaseGamma hbaseBeta] using h
  have htangent : Tendsto
      (fun n ↦ sixNodeSignedEndpointRetainedOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)) atTop (nhds 0) := by
    rw [tendsto_subtype_rng]
    exact hraw
  exact (hsqrtGamma.prodMk_nhds hsqrtBeta).prodMk_nhds htangent

/-- Direct signed sources eventually lie in the local parameterized IFT
chart at their limiting two-face base. -/
theorem eventually_sourceOfWeight_mem_signedEndpointJointChart
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto w atTop (nhds base)) :
    ∀ᶠ n in atTop,
      sixNodeSignedEndpointSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
            (w n) (hwSum n) ∈
        (sixNodeSignedEndpointJointCoordinateHomeomorph
          (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
            hdetNext henergyNext hbaseSum hfixed hcoprime).source := by
  let e := sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  have hzero : (0 : SixNodeSignedEndpointParameterizedSource gamma beta) ∈
      e.source :=
    zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
  have hnhds : e.source ∈
      nhds (0 : SixNodeSignedEndpointParameterizedSource gamma beta) :=
    e.open_source.mem_nhds hzero
  exact (tendsto_sixNodeSignedEndpointSourceOfWeight_zero
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw).eventually hnhds

/-- The moving-normal target sampled from direct signed sources converges to
the local colon germ center. -/
theorem tendsto_signedEndpointMovingTarget_sourceOfWeight
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto w atTop (nhds base)) :
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
    let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
      fun n ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)
    let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
      sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv
          (sixNodeSignedEndpointJointCoordinateMap
            lam base gamma beta pivot (source n))
    Tendsto target atTop
      (nhds (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0)) := by
  dsimp only
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let joint := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot
  let moving := sixNodeSignedEndpointMovingNormalCoordinateMap
    lam base gamma beta pivot inv
  let target0 := joint 0
  have hsource := tendsto_sixNodeSignedEndpointSourceOfWeight_zero
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have hjointAt : ContinuousAt joint 0 :=
    (contDiffAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext).continuousAt
  have hjoint : Tendsto
      (fun n ↦ joint (sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n))) atTop (nhds target0) := by
    exact hjointAt.tendsto.comp hsource
  have hmovingAt : ContinuousAt moving target0 :=
    (contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateMap
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime).continuousAt
  have hmoving0 : moving target0 = target0 :=
    sixNodeSignedEndpointMovingNormalCoordinateMap_target0
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
  have h := hmovingAt.tendsto.comp hjoint
  change Tendsto
    (fun n ↦ moving (joint (sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)))) atTop (nhds (moving target0)) at h
  rw [hmoving0] at h
  exact h

/-- Eventually both local inverses recover the direct source exactly.  In
particular, the weight reconstructed from the final moving-normal target is
the original sampled weight, not merely an asymptotic surrogate. -/
theorem eventually_signedEndpointMovingTarget_inverse_reconstruction
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
    let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
      fun n ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)
    let jointTarget : ℕ → SixNodeSignedEndpointParameterizedTarget :=
      fun n ↦ sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot (source n)
    let movingTarget : ℕ → SixNodeSignedEndpointParameterizedTarget :=
      fun n ↦ sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv (jointTarget n)
    ∀ᶠ n in atTop,
      movingInv (movingTarget n) = jointTarget n ∧
      inv (movingInv (movingTarget n)) = source n ∧
      sixNodeSignedEndpointTargetWeight base gamma beta pivot inv
          (movingInv (movingTarget n)) = w n := by
  dsimp only
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun n ↦ sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let jointTarget : ℕ → SixNodeSignedEndpointParameterizedTarget :=
    fun n ↦ sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot (source n)
  let moving := sixNodeSignedEndpointMovingNormalCoordinateMap
    lam base gamma beta pivot inv
  let movingTarget : ℕ → SixNodeSignedEndpointParameterizedTarget :=
    fun n ↦ moving (jointTarget n)
  let jointChart := sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingChart := sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  have hsourceMem : ∀ᶠ n in atTop, source n ∈ jointChart.source := by
    simpa only [source, jointChart] using
      eventually_sourceOfWeight_mem_signedEndpointJointChart
        hlam hbaseGamma hbaseBeta hgb hgp hbp hdet henergy hdetNext
          henergyNext hbaseSum hfixed hcoprime hwSum hw
  have hsourceT : Tendsto source atTop (nhds 0) := by
    simpa only [source] using
      tendsto_sixNodeSignedEndpointSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have hjointAt : ContinuousAt
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot) 0 :=
    (contDiffAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext).continuousAt
  have hjointT : Tendsto jointTarget atTop
      (nhds (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0)) := by
    have h := hjointAt.tendsto.comp hsourceT
    change Tendsto
      (fun n ↦ sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot (source n)) atTop
      (nhds (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0)) at h
    exact h
  have htarget0Mem : sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0 ∈ movingChart.source :=
    sixNodeSignedEndpointMovingNormalCoordinateHomeomorph_target0_mem_source
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
  have hjointMem : ∀ᶠ n in atTop, jointTarget n ∈ movingChart.source :=
    hjointT.eventually (movingChart.open_source.mem_nhds htarget0Mem)
  filter_upwards [hsourceMem, hjointMem] with n hnSource hnJoint
  have hmovingLeft : movingInv (movingTarget n) = jointTarget n := by
    change movingChart.symm (movingChart (jointTarget n)) = jointTarget n
    exact movingChart.left_inv hnJoint
  have hjointLeft : inv (jointTarget n) = source n := by
    change jointChart.symm (jointChart (source n)) = source n
    exact jointChart.left_inv hnSource
  refine ⟨hmovingLeft, ?_, ?_⟩
  · change inv (movingInv (movingTarget n)) = source n
    rw [hmovingLeft]
    exact hjointLeft
  · change sixNodeSignedEndpointTargetWeight base gamma beta pivot inv
      (movingInv (movingTarget n)) = w n
    rw [hmovingLeft]
    unfold sixNodeSignedEndpointTargetWeight
    rw [hjointLeft]
    exact sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)

/-! ## Exact labelled-root transport after reconstruction -/

/-- Any signed source reconstructing a weight with a factored recovered
quadratic has the prescribed current lower root. -/
theorem sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {p : SixNodeSignedEndpointWeightChartSpace gamma beta}
    {rho sigma : ℝ}
    (hweight : sixNodeSignedEndpointWeight
      base gamma beta pivot p = w)
    (hfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot p = rho := by
  unfold sixNodeSignedEndpointCurrentLowerRoot
    sixNodeSignedEndpointCurrentQuadraticCoefficients
  apply sixNodeLowerRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).coeff 0 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).coeff 1 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact hrs

/-- Upper-root counterpart of
`sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction`. -/
theorem sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {p : SixNodeSignedEndpointWeightChartSpace gamma beta}
    {rho sigma : ℝ}
    (hweight : sixNodeSignedEndpointWeight
      base gamma beta pivot p = w)
    (hfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot p = sigma := by
  unfold sixNodeSignedEndpointCurrentUpperRoot
    sixNodeSignedEndpointCurrentQuadraticCoefficients
  apply sixNodeUpperRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).coeff 0 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).coeff 1 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact hrs

/-- Exact returned lower root after the same source reconstruction. -/
theorem sixNodeSignedEndpointReturnedLowerRoot_eq_of_reconstruction
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {p : SixNodeSignedEndpointWeightChartSpace gamma beta}
    {rhoReturn sigmaReturn : ℝ}
    (hweight : sixNodeSignedEndpointWeight
      base gamma beta pivot p = w)
    (hfactor : sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam w) =
      (Polynomial.X - Polynomial.C rhoReturn) *
        (Polynomial.X - Polynomial.C sigmaReturn))
    (hrs : rhoReturn < sigmaReturn) :
    sixNodeSignedEndpointReturnedLowerRoot
      lam base gamma beta pivot p = rhoReturn := by
  unfold sixNodeSignedEndpointReturnedLowerRoot
    sixNodeSignedEndpointReturnedQuadraticCoefficients
  apply sixNodeLowerRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))).coeff 0 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))).coeff 1 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact hrs

/-- Exact returned upper root after the same source reconstruction. -/
theorem sixNodeSignedEndpointReturnedUpperRoot_eq_of_reconstruction
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {p : SixNodeSignedEndpointWeightChartSpace gamma beta}
    {rhoReturn sigmaReturn : ℝ}
    (hweight : sixNodeSignedEndpointWeight
      base gamma beta pivot p = w)
    (hfactor : sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam w) =
      (Polynomial.X - Polynomial.C rhoReturn) *
        (Polynomial.X - Polynomial.C sigmaReturn))
    (hrs : rhoReturn < sigmaReturn) :
    sixNodeSignedEndpointReturnedUpperRoot
      lam base gamma beta pivot p = sigmaReturn := by
  unfold sixNodeSignedEndpointReturnedUpperRoot
    sixNodeSignedEndpointReturnedQuadraticCoefficients
  apply sixNodeUpperRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))).coeff 0 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p))).coeff 1 = _
    rw [hweight, hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact hrs

/-! ## The actual recovered-gap germ at one signed corner -/

/-- The pointwise signed corner construction already supplies continuous
recovered-gap coefficients whose primary values are the canonical
regularized endpoint coefficients.  This packages the zero-section product
identities that were used to prove their signs.

The statement is intentionally local in one two-face base.  It is the exact
germ consumed by the masked finite-chart uniformization, and exposes that
the remaining completion-wide issue is selecting these germs over all
possible cluster corners. -/
theorem
    exists_sixNodeSignedEndpointMovingNormalRecoveredPrimaryGerm_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    let W := fun t ↦ sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv t)
    let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv t)
    let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv t)
    let lowerUnit := fun t ↦ sixNodeExplicitLowerEndpointRecoveryUnit
      gamma lam (W t) (lower t) (upper t)
    let upperUnit := fun t ↦ sixNodeExplicitUpperEndpointRecoveryUnit
      beta lam (W t) (lower t) (upper t)
    ∃ data : SixNodeSignedEndpointMovingNormalOuterCollisionData
        deltaRho deltaSigma target₀,
      ∃ division : SixNodeSignedEndpointMovingNormalLocalColonDivision
          deltaRho deltaSigma target₀
            data.collisionJets.lower.principal
            data.collisionJets.upper.principal,
        ContinuousAt (division.recoveredLowerPrimary lowerUnit) target₀ ∧
        ContinuousAt (division.recoveredUpperPrimary upperUnit) target₀ ∧
        ContinuousAt
          (division.recoveredLowerTransverse lowerUnit upperUnit) target₀ ∧
        ContinuousAt
          (division.recoveredUpperTransverse lowerUnit upperUnit) target₀ ∧
        division.recoveredLowerPrimary lowerUnit target₀ =
          sixNodeLowerRootRegularizedPrincipalCoefficient lam base
            (lam gamma) (lam beta) ∧
        division.recoveredUpperPrimary upperUnit target₀ =
          sixNodeUpperRootRegularizedPrincipalCoefficient lam base
            (lam gamma) (lam beta) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  let source := fun t ↦ inv (movingInv t)
  let chart := fun t ↦ ((source t).2, (source t).1)
  let W := fun t ↦ sixNodeSignedEndpointTargetWeight
    base gamma beta pivot inv (movingInv t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  let lowerUnit := fun t ↦ sixNodeExplicitLowerEndpointRecoveryUnit
    gamma lam (W t) (lower t) (upper t)
  let upperUnit := fun t ↦ sixNodeExplicitUpperEndpointRecoveryUnit
    beta lam (W t) (lower t) (upper t)
  let lowerRegularized := fun t ↦
    sixNodeLowerRootRegularizedPrincipalCoefficient
      lam (W t) (lower t) (upper t)
  let upperRegularized := fun t ↦
    sixNodeUpperRootRegularizedPrincipalCoefficient
      lam (W t) (lower t) (upper t)
  let dRho : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![1, 0]))
  let dSigma : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![0, 1]))
  obtain ⟨data, hprimary⟩ :=
    exists_sixNodeSignedEndpointMovingNormalOuterCollisionData_primary_fderiv_exact_of_positive
      (pivot := pivot) hord.injective hgb hgp hbp horder hbaseGamma
      hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum
      hfixed hcoprime
  obtain ⟨hWSmooth, hlowerSmooth, hupperSmooth, hW₀, hlower₀, hupper₀⟩ :=
    sixNodeSignedEndpointMovingNormal_state_smooth_base
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  change ContDiffAt ℝ ⊤ W target₀ at hWSmooth
  change ContDiffAt ℝ ⊤ lower target₀ at hlowerSmooth
  change ContDiffAt ℝ ⊤ upper target₀ at hupperSmooth
  change W target₀ = base at hW₀
  change lower target₀ = lam gamma at hlower₀
  change upper target₀ = lam beta at hupper₀
  have hamplitude₀ : target₀.1 = 0 := by rfl
  have hnormal₀ : target₀.2.2 = 0 :=
    sixNodeSignedEndpointJointCoordinateMap_zero_normal
      hord.injective hdet henergy hdetNext henergyNext hfixed
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hstateSmooth : ContDiffAt ℝ ⊤
      (fun t ↦ (W t, (lower t, upper t))) target₀ :=
    hWSmooth.prodMk (hlowerSmooth.prodMk hupperSmooth)
  have hstate₀ : (W target₀, (lower target₀, upper target₀)) =
      (base, (lam gamma, lam beta)) := by
    rw [hW₀, hlower₀, hupper₀]
  have hlowerUnitSmooth : ContDiffAt ℝ ⊤ lowerUnit target₀ := by
    have houter := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ lowerUnit target₀ at hc
    exact hc
  have hupperUnitSmooth : ContDiffAt ℝ ⊤ upperUnit target₀ := by
    have houter := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ upperUnit target₀ at hc
    exact hc
  have hlowerRegularizedSmooth : ContDiffAt ℝ ⊤ lowerRegularized target₀ := by
    have houter := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ lowerRegularized target₀ at hc
    exact hc
  have hupperRegularizedSmooth : ContDiffAt ℝ ⊤ upperRegularized target₀ := by
    have houter := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ upperRegularized target₀ at hc
    exact hc
  have hretainedPositive : ∀ᶠ t in nhds target₀,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W t i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with t
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with t
      intro _ hne
      exact (hne hib).elim
    have hi : Tendsto (fun t ↦ W t i) (nhds target₀)
        (nhds (base i)) := by
      have ht := (continuousAt_apply i (W target₀)).tendsto.comp
        hWSmooth.continuousAt.tendsto
      simpa only [Function.comp_def, hW₀] using ht
    have hpos := hi.eventually
      (eventually_gt_nhds (hbaseRetained i hig hib))
    filter_upwards [hpos] with t ht
    intro _ _
    exact ht
  have hmoving₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  have hmovingSmooth : ContDiffAt ℝ ⊤ movingInv target₀ :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  have hmovingT : Tendsto movingInv (nhds target₀) (nhds target₀) := by
    simpa only [hmoving₀] using hmovingSmooth.continuousAt.tendsto
  have hmovingAmp :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  have hinvAmpRaw :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvAmp := hmovingT.eventually hinvAmpRaw
  have hsourceAmp : ∀ᶠ t in nhds target₀, (source t).1 = t.1 := by
    filter_upwards [hmovingAmp, hinvAmp] with t hm hi
    rw [show (source t).1 = (movingInv t).1 by exact hi, hm]
  have hfactor :=
    eventually_sixNodeSignedEndpointMovingNormal_positiveSheet_factorData
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  have hpairs : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      t.1.1 ≠ 0 → t.1.2 ≠ 0 →
        lowerUnit t * (fderiv ℝ data.qRho t) dRho =
            lowerRegularized t ∧
          upperUnit t * (fderiv ℝ data.qSigma t) dSigma =
            upperRegularized t := by
    filter_upwards [hprimary, hfactor, hretainedPositive, hsourceAmp] with
      t hjet hgeom hretained hamp
    intro hnormal hx hy
    have hWgamma : W t gamma = t.1.1 ^ 2 := by
      change sixNodeSignedEndpointWeight base gamma beta pivot
        (chart t) gamma = t.1.1 ^ 2
      rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp]
      change (source t).1.1 ^ 2 = t.1.1 ^ 2
      rw [hamp]
    have hWbeta : W t beta = t.1.2 ^ 2 := by
      change sixNodeSignedEndpointWeight base gamma beta pivot
        (chart t) beta = t.1.2 ^ 2
      rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp]
      change (source t).1.2 ^ 2 = t.1.2 ^ 2
      rw [hamp]
    have hwpos : ∀ i, 0 < W t i := by
      intro i
      by_cases hig : i = gamma
      · subst i
        rw [hWgamma]
        exact sq_pos_of_ne_zero hx
      by_cases hib : i = beta
      · subst i
        rw [hWbeta]
        exact sq_pos_of_ne_zero hy
      exact hretained i hig hib
    obtain ⟨hregular, hrs, hfixedW, hK⟩ := hgeom hnormal hwpos
    have hroots := sixNode_positiveFixedSheet_namedRoots_mem_Ioo
      hord hwpos hfixedW hrs hK
    have hcubicRaw :=
      sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
        hord.injective hwpos hfixedW
    have hcubic : ∀ i,
        (sixNodeCanonicalCubic lam (W t)).eval (lam i) ≠ 0 := by
      intro i
      simpa [sixNodeCanonicalCubic_eval] using hcubicRaw i
    have hlowerRecovery : t.1.1 ^ 2 =
        sixNodeLowerRootGapWeight lam (lower t) * lowerUnit t := by
      rw [← hWgamma]
      simpa only [lowerUnit] using
        weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
          hgamma hord.injective hregular.1 hregular.2.1 hK hcubic hroots.1
    have hupperRecovery : t.1.2 ^ 2 =
        sixNodeUpperRootGapWeight lam (upper t) * upperUnit t := by
      rw [← hWbeta]
      simpa only [upperUnit] using
        weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
          hbeta hord.injective hregular.1 hregular.2.1 hK hcubic hroots.2
    obtain ⟨hjetRho, hjetSigma⟩ := hjet hnormal hwpos hx hy
    constructor
    · simpa only [lowerRegularized] using
        lowerRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
          hregular.2.1 (ne_of_lt hrs) hx hlowerRecovery hjetRho
    · simpa only [upperRegularized] using
        upperRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
          hregular.2.1 (ne_of_lt hrs) hy hupperRecovery hjetSigma
  have hprincipalProducts := data.principal_products_of_punctured
    hamplitude₀ hnormal₀ hlowerUnitSmooth.continuousAt
      hupperUnitSmooth.continuousAt hlowerRegularizedSmooth.continuousAt
      hupperRegularizedSmooth.continuousAt
      (hpairs.mono fun t ht hn hx hy ↦ by
        simpa only [dRho, dSigma] using ht hn hx hy)
  obtain ⟨division⟩ := data.localColonDivision hamplitude₀ hnormal₀
  have hcontinuous := division.recoveredCoefficients_continuousAt
    hlowerUnitSmooth.continuousAt hupperUnitSmooth.continuousAt
  have hdivisionBase := division.recoveredPrimary_base lowerUnit upperUnit
  refine ⟨data, division, hcontinuous.1, hcontinuous.2.1,
    hcontinuous.2.2.1, hcontinuous.2.2.2, ?_, ?_⟩
  · have h := hdivisionBase.1.trans hprincipalProducts.1
    change division.recoveredLowerPrimary lowerUnit target₀ =
      lowerRegularized target₀ at h
    change division.recoveredLowerPrimary lowerUnit target₀ =
      sixNodeLowerRootRegularizedPrincipalCoefficient lam (W target₀)
        (lower target₀) (upper target₀) at h
    rwa [hW₀, hlower₀, hupper₀] at h
  · have h := hdivisionBase.2.trans hprincipalProducts.2
    change division.recoveredUpperPrimary upperUnit target₀ =
      upperRegularized target₀ at h
    change division.recoveredUpperPrimary upperUnit target₀ =
      sixNodeUpperRootRegularizedPrincipalCoefficient lam (W target₀)
        (lower target₀) (upper target₀) at h
    rwa [hW₀, hlower₀, hupper₀] at h

namespace SixNodePseudoOrbitFactorSequenceData

/-- The direct signed amplitudes satisfy the endpoint-gap recovery
identities along a positive pseudo-orbit. The recovery units are evaluated
at the same moving-normal target used by the local colon germ, so this lemma
can be combined without any coordinate conversion with the exact normal and
increment identifications below. -/
theorem eventually_signedEndpointAmplitudeRecovery_eq_pseudoOrbitGaps
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hbaseSum hfixed hcoprime
    let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
      fun n ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)
    let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
      sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv
          (sixNodeSignedEndpointJointCoordinateMap
            lam base gamma beta pivot (source n))
    let W := fun t ↦ sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv t)
    let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv t)
    let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv t)
    let lowerUnit := fun t ↦ sixNodeExplicitLowerEndpointRecoveryUnit
      gamma lam (W t) (lower t) (upper t)
    let upperUnit := fun t ↦ sixNodeExplicitUpperEndpointRecoveryUnit
      beta lam (W t) (lower t) (upper t)
    ∀ᶠ n in atTop,
      (target n).1.1 ^ 2 =
          sixNodeLowerRootGapWeight lam (rho n) * lowerUnit (target n) ∧
      (target n).1.2 ^ 2 =
          sixNodeUpperRootGapWeight lam (sigma n) * upperUnit (target n) := by
  dsimp only
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hbaseSum hfixed hcoprime
  let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun n ↦ sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot (source n))
  let W := fun t ↦ sixNodeSignedEndpointTargetWeight
    base gamma beta pivot inv (movingInv t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  let lowerUnit := fun t ↦ sixNodeExplicitLowerEndpointRecoveryUnit
    gamma lam (W t) (lower t) (upper t)
  let upperUnit := fun t ↦ sixNodeExplicitUpperEndpointRecoveryUnit
    beta lam (W t) (lower t) (upper t)
  have hreconstruct := eventually_signedEndpointMovingTarget_inverse_reconstruction
    hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime hwSum hwNonneg hw
  filter_upwards [hreconstruct] with n hrec
  have hweight : W (target n) = w n := by
    exact hrec.2.2
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hrho : lower (target n) = rho n := by
    apply sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    · exact hweight
    · exact hfactor
    · exact hrs
  have hsigma : upper (target n) = sigma n := by
    apply sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    · exact hweight
    · exact hfactor
    · exact hrs
  have hwpos : ∀ i, 0 < w n i := by
    intro i
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (0 : Fin 4) i
  have hdetW : (finiteMomentGram 3 lam (w n)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hwpos
  have henergyW : threeStepWeightEnergy lam (w n) ≠ 0 := by
    have henergyEq : (data.block n).phase0.energy =
        threeStepWeightEnergy lam (w n) := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).phase0_canonical.energy_eq
    rw [← henergyEq]
    exact (data.block n).phase0.energy_ne
  have hcubic : ∀ i,
      (sixNodeCanonicalCubic lam (w n)).eval (lam i) ≠ 0 := by
    intro i
    have hcubicEq : (data.block n).phase0.cubic =
        sixNodeCanonicalCubic lam (w n) := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).phase0_canonical.cubic_eq
    rw [← hcubicEq]
    have hnodal : sixNodeNodalWeight lam i ≠ 0 := by
      fin_cases i
      · exact (sixNodeNodalWeight_zero_neg hord).ne
      · exact (sixNodeNodalWeight_one_pos hord).ne'
      · exact (sixNodeNodalWeight_two_neg hord).ne
      · exact (sixNodeNodalWeight_three_pos hord).ne'
      · exact (sixNodeNodalWeight_four_neg hord).ne
      · exact (sixNodeNodalWeight_five_pos hord).ne'
    exact (data.block n).phaseZero_cubic_eval_node_ne_zero i
      hnodal
      ((data.block n).phaseZero_secondKind_eval_node_ne_zero
        hord (data.root0 n) i)
  have hlowerActual : w n gamma =
      sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeExplicitLowerEndpointRecoveryUnit
          gamma lam (w n) (rho n) (sigma n) :=
    weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
      hgamma hord.injective hdetW henergyW hfactor hcubic
        (data.root0 n).2.1
  have hupperActual : w n beta =
      sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeExplicitUpperEndpointRecoveryUnit
          beta lam (w n) (rho n) (sigma n) :=
    weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
      hbeta hord.injective hdetW henergyW hfactor hcubic
        (data.root0 n).2.2
  have hampLower : (target n).1.1 ^ 2 = w n gamma := by
    change Real.sqrt (w n gamma) ^ 2 = w n gamma
    exact Real.sq_sqrt (hwNonneg n gamma)
  have hampUpper : (target n).1.2 ^ 2 = w n beta := by
    change Real.sqrt (w n beta) ^ 2 = w n beta
    exact Real.sq_sqrt (hwNonneg n beta)
  have hweight' : sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv (target n)) = w n := hweight
  have hrho' : sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv (target n)) = rho n := hrho
  have hsigma' : sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv (target n)) = sigma n := hsigma
  constructor
  · rw [hampLower, hlowerActual]
    rw [hweight', hrho', hsigma']
  · rw [hampUpper, hupperActual]
    rw [hweight', hrho', hsigma']

/-- For a pseudo-orbit converging to a regular coprime two-face base, the
two local moving-normal increment functions sampled by the direct signed
sources are eventually the labelled current-to-return increments.
This is the exact increment-identification field required by the finite
signed-endpoint completion sampler. -/
theorem eventually_signedEndpointMovingRootIncrements_eq_pseudoOrbit
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hbaseSum hfixed hcoprime
    let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
      fun n ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)
    let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
      sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv
          (sixNodeSignedEndpointJointCoordinateMap
            lam base gamma beta pivot (source n))
    ∀ᶠ n in atTop,
      sixNodeSignedEndpointMovingNormalLowerRootIncrement
          lam base gamma beta pivot inv movingInv (target n) =
        rhoReturn n - rho n ∧
      sixNodeSignedEndpointMovingNormalUpperRootIncrement
          lam base gamma beta pivot inv movingInv (target n) =
        sigmaReturn n - sigma n := by
  dsimp only
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hbaseSum hfixed hcoprime
  let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun n ↦ sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot (source n))
  have hreconstruct := eventually_signedEndpointMovingTarget_inverse_reconstruction
    hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime hwSum hwNonneg hw
  filter_upwards [hreconstruct] with n hn
  have hweight : sixNodeSignedEndpointWeight base gamma beta pivot
      ((inv (movingInv (target n))).2,
        (inv (movingInv (target n))).1) = w n := by
    exact hn.2.2
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hfactorReturn := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hrsReturn : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hrho := sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    hweight hfactor hrs
  have hsigma := sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    hweight hfactor hrs
  have hrhoReturn :=
    sixNodeSignedEndpointReturnedLowerRoot_eq_of_reconstruction
      hweight hfactorReturn hrsReturn
  have hsigmaReturn :=
    sixNodeSignedEndpointReturnedUpperRoot_eq_of_reconstruction
      hweight hfactorReturn hrsReturn
  constructor
  · unfold sixNodeSignedEndpointMovingNormalLowerRootIncrement
      sixNodeSignedEndpointLowerRootIncrement
    rw [hrho, hrhoReturn]
  · unfold sixNodeSignedEndpointMovingNormalUpperRootIncrement
      sixNodeSignedEndpointUpperRootIncrement
    rw [hsigma, hsigmaReturn]

/-- The two moving-normal target coordinates sampled by the direct signed
sources are eventually the actual incoming affine normal evaluated at the
two labelled current roots.  Together with
`eventually_signedEndpointMovingRootIncrements_eq_pseudoOrbit`, this
identifies all four non-amplitude fields needed by a signed endpoint
completion sample. -/
theorem eventually_signedEndpointMovingNormalCoordinates_eq_pseudoOrbit
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hbaseSum hfixed hcoprime
    let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
      fun n ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)
    let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
      sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv
          (sixNodeSignedEndpointJointCoordinateMap
            lam base gamma beta pivot (source n))
    ∀ᶠ n in atTop,
      (target n).2.2 0 = data.lowerIncomingNormal n ∧
      (target n).2.2 1 = data.upperIncomingNormal n := by
  dsimp only
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hbaseSum hfixed hcoprime
  let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun n ↦ sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot (source n))
  have htarget : Tendsto target atTop
      (nhds (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0)) := by
    simpa only [inv, source, target] using
      tendsto_signedEndpointMovingTarget_sourceOfWeight
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta hdet
          henergy hdetNext henergyNext hbaseSum hfixed hcoprime hwSum hw
  have hnormal : ∀ᶠ n in atTop,
      (sixNodeSignedEndpointTargetCurrentFactorNormal
          lam base gamma beta pivot inv (movingInv (target n))).eval
            (sixNodeSignedEndpointTargetCurrentLowerRoot
              lam base gamma beta pivot inv (movingInv (target n))) =
          (target n).2.2 0 ∧
      (sixNodeSignedEndpointTargetCurrentFactorNormal
          lam base gamma beta pivot inv (movingInv (target n))).eval
            (sixNodeSignedEndpointTargetCurrentUpperRoot
              lam base gamma beta pivot inv (movingInv (target n))) =
          (target n).2.2 1 := by
    exact htarget.eventually
      (eventually_sixNodeSignedEndpointMovingNormalInverse_currentFactorNormal_evals_eq
        (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
          henergy hdetNext henergyNext hbaseSum hfixed hcoprime)
  have hreconstruct := eventually_signedEndpointMovingTarget_inverse_reconstruction
    hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime hwSum hwNonneg hw
  filter_upwards [hnormal, hreconstruct] with n hn hrec
  have hweight : sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv (target n)) = w n := hrec.2.2
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hrho : sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv (target n)) = rho n := by
    unfold sixNodeSignedEndpointTargetCurrentLowerRoot
    apply sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    · exact hweight
    · exact hfactor
    · exact hrs
  have hsigma : sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv (target n)) = sigma n := by
    unfold sixNodeSignedEndpointTargetCurrentUpperRoot
    apply sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    · exact hweight
    · exact hfactor
    · exact hrs
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hnormalPolynomial : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  constructor
  · rw [← hn.1]
    unfold sixNodeSignedEndpointTargetCurrentFactorNormal
    rw [hweight, hrho, hnormalPolynomial]
    rfl
  · rw [← hn.2]
    unfold sixNodeSignedEndpointTargetCurrentFactorNormal
    rw [hweight, hsigma, hnormalPolynomial]
    rfl

/-! ## A masked sequence-level signed-colon chart -/

/-- A convergent positive pseudo-orbit approaching one regular coprime
two-face corner is eventually represented by a single signed moving-normal
colon germ.  The four coefficient functions are continuous at the corner,
their primary zero-section values are the canonical regularized endpoint
coefficients, and their samples satisfy the exact scalar gap-colon
equations.

This is the sequence-level alternative to constructing a jointly continuous
family over a whole compact base set: after a tail shift, the eventual
equations below hold at every index. -/
theorem exists_eventually_signedEndpointScalarColonEquations
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hbaseSum hfixed hcoprime
    let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
      fun n ↦ sixNodeSignedEndpointSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)
    let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
      sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv
          (sixNodeSignedEndpointJointCoordinateMap
            lam base gamma beta pivot (source n))
    let W := fun t ↦ sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv t)
    let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv t)
    let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv t)
    let lowerUnit := fun t ↦ sixNodeExplicitLowerEndpointRecoveryUnit
      gamma lam (W t) (lower t) (upper t)
    let upperUnit := fun t ↦ sixNodeExplicitUpperEndpointRecoveryUnit
      beta lam (W t) (lower t) (upper t)
    ∃ lowerPrimary upperPrimary lowerTransverse upperTransverse :
        SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContinuousAt lowerPrimary target₀ ∧
      ContinuousAt upperPrimary target₀ ∧
      ContinuousAt lowerTransverse target₀ ∧
      ContinuousAt upperTransverse target₀ ∧
      lowerPrimary target₀ =
        sixNodeLowerRootRegularizedPrincipalCoefficient lam base
          (lam gamma) (lam beta) ∧
      upperPrimary target₀ =
        sixNodeUpperRootRegularizedPrincipalCoefficient lam base
          (lam gamma) (lam beta) ∧
      Tendsto target atTop (nhds target₀) ∧
      ∀ᶠ n in atTop,
        rhoReturn n - rho n =
            sixNodeLowerRootGapWeight lam (rho n) *
              (data.lowerIncomingNormal n * lowerPrimary (target n) +
                sixNodeUpperRootGapWeight lam (sigma n) *
                  data.upperIncomingNormal n ^ 2 *
                    lowerTransverse (target n)) ∧
          sigmaReturn n - sigma n =
            sixNodeUpperRootGapWeight lam (sigma n) *
              (data.upperIncomingNormal n * upperPrimary (target n) +
                sixNodeLowerRootGapWeight lam (rho n) *
                  data.lowerIncomingNormal n ^ 2 *
                    upperTransverse (target n)) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hbaseSum hfixed hcoprime
  let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun n ↦ sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot (source n))
  let W := fun t ↦ sixNodeSignedEndpointTargetWeight
    base gamma beta pivot inv (movingInv t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  let lowerUnit := fun t ↦ sixNodeExplicitLowerEndpointRecoveryUnit
    gamma lam (W t) (lower t) (upper t)
  let upperUnit := fun t ↦ sixNodeExplicitUpperEndpointRecoveryUnit
    beta lam (W t) (lower t) (upper t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  obtain ⟨colonData, division, hlowerPrimary, hupperPrimary,
      hlowerTransverse, hupperTransverse, hlowerPrimary₀,
      hupperPrimary₀⟩ :=
    exists_sixNodeSignedEndpointMovingNormalRecoveredPrimaryGerm_actual
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hbaseSum hfixed
        hcoprime
  let lowerPrimary := division.recoveredLowerPrimary lowerUnit
  let upperPrimary := division.recoveredUpperPrimary upperUnit
  let lowerTransverse :=
    division.recoveredLowerTransverse lowerUnit upperUnit
  let upperTransverse :=
    division.recoveredUpperTransverse lowerUnit upperUnit
  have htarget : Tendsto target atTop (nhds target₀) := by
    simpa only [inv, movingInv, source, target, target₀] using
      tendsto_signedEndpointMovingTarget_sourceOfWeight
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta hdet
          henergy hdetNext henergyNext hbaseSum hfixed hcoprime hwSum hw
  have hlocal : ∀ᶠ n in atTop,
      deltaRho (target n) = (target n).1.1 ^ 2 *
          ((target n).2.2 0 * division.lowerA (target n) +
            (target n).1.2 ^ 2 * (target n).2.2 1 ^ 2 *
              division.lowerB (target n)) ∧
        deltaSigma (target n) = (target n).1.2 ^ 2 *
          ((target n).2.2 1 * division.upperA (target n) +
            (target n).1.1 ^ 2 * (target n).2.2 0 ^ 2 *
              division.upperB (target n)) := by
    exact htarget.eventually (division.lower_return.and division.upper_return)
  have hamplitude : ∀ᶠ n in atTop,
      (target n).1.1 ^ 2 =
          sixNodeLowerRootGapWeight lam (rho n) * lowerUnit (target n) ∧
        (target n).1.2 ^ 2 =
          sixNodeUpperRootGapWeight lam (sigma n) * upperUnit (target n) := by
    simpa only [inv, movingInv, source, target, W, lower, upper, lowerUnit,
      upperUnit] using
      data.eventually_signedEndpointAmplitudeRecovery_eq_pseudoOrbitGaps
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta hdet
          henergy hdetNext henergyNext hbaseSum hfixed hcoprime hwSum
          hwNonneg hw
  have hincrement : ∀ᶠ n in atTop,
      deltaRho (target n) = rhoReturn n - rho n ∧
        deltaSigma (target n) = sigmaReturn n - sigma n := by
    simpa only [inv, movingInv, source, target, deltaRho, deltaSigma] using
      data.eventually_signedEndpointMovingRootIncrements_eq_pseudoOrbit
        hord hgb hgp hbp horder hbaseGamma hbaseBeta hdet henergy hdetNext
          henergyNext hbaseSum hfixed hcoprime hwSum hwNonneg hw
  have hnormal : ∀ᶠ n in atTop,
      (target n).2.2 0 = data.lowerIncomingNormal n ∧
        (target n).2.2 1 = data.upperIncomingNormal n := by
    simpa only [inv, movingInv, source, target] using
      data.eventually_signedEndpointMovingNormalCoordinates_eq_pseudoOrbit
        hord hgb hgp hbp horder hbaseGamma hbaseBeta hdet henergy hdetNext
          henergyNext hbaseSum hfixed hcoprime hwSum hwNonneg hw
  refine ⟨lowerPrimary, upperPrimary, lowerTransverse, upperTransverse,
    ?_, ?_, ?_, ?_, ?_, ?_, htarget, ?_⟩
  · simpa only [lowerPrimary, lowerUnit, target₀, inv, movingInv, W,
      lower, upper] using hlowerPrimary
  · simpa only [upperPrimary, upperUnit, target₀, inv, movingInv, W,
      lower, upper] using hupperPrimary
  · simpa only [lowerTransverse, lowerUnit, upperUnit, target₀, inv,
      movingInv, W, lower, upper] using hlowerTransverse
  · simpa only [upperTransverse, lowerUnit, upperUnit, target₀, inv,
      movingInv, W, lower, upper] using hupperTransverse
  · simpa only [lowerPrimary, lowerUnit, target₀, inv, movingInv, W,
      lower, upper] using hlowerPrimary₀
  · simpa only [upperPrimary, upperUnit, target₀, inv, movingInv, W,
      lower, upper] using hupperPrimary₀
  · filter_upwards [hlocal, hamplitude, hincrement, hnormal] with
      n hloc hamp hinc hnorm
    constructor
    · rw [← hinc.1, hloc.1, hamp.1, hamp.2, hnorm.1, hnorm.2]
      simp only [lowerPrimary, lowerTransverse,
        SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredLowerPrimary,
        SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredLowerTransverse]
      ring
    · rw [← hinc.2, hloc.2, hamp.1, hamp.2, hnorm.1, hnorm.2]
      simp only [upperPrimary, upperTransverse,
        SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredUpperPrimary,
        SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredUpperTransverse]
      ring

/-- A pseudo-orbit converging to one regular coprime two-face corner
has the quantitative current/return normal form on a tail, directly in the
signed endpoint chart.

This bypasses the ordinary positive-base joint chart. At a
support boundary such a clean base cannot converge to the actual two-face
state, while the source adapter above has already identified the root increments and incoming normals. Continuity of its four recovered
colon germs supplies a common tail bound; the strict endpoint signs of the
two nominal recovered principal coefficients supply positive rates. -/
theorem
    exists_shift_nonempty_uniformCurrentReturnRootNormalForm_of_tendsto_regularTwoFace
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)) := by
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hbaseSum hfixed hcoprime
  let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun n ↦ sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot (source n))
  obtain ⟨lowerPrimary, upperPrimary, lowerTransverse, upperTransverse,
      hlowerPrimaryContinuous, hupperPrimaryContinuous,
      hlowerTransverseContinuous, hupperTransverseContinuous,
      hlowerPrimary₀, hupperPrimary₀, htarget, hcolon⟩ :=
    data.exists_eventually_signedEndpointScalarColonEquations
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hbaseSum hfixed
        hcoprime hwSum hwNonneg hw
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hrhoBase : lam gamma ∈ Icc (lam 1) (lam 2) := by
    rcases hgamma with rfl | rfl
    · exact ⟨le_rfl, hord.2.1.le⟩
    · exact ⟨hord.2.1.le, le_rfl⟩
  have hsigmaBase : lam beta ∈ Icc (lam 3) (lam 4) := by
    rcases hbeta with rfl | rfl
    · exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · exact ⟨hord.2.2.2.1.le, le_rfl⟩
  have hlower₀neg : lowerPrimary target₀ < 0 := by
    rw [hlowerPrimary₀]
    exact sixNodeLowerRootRegularizedPrincipalCoefficient_neg
      hord hH hrhoBase hsigmaBase
  have hupper₀pos : 0 < upperPrimary target₀ := by
    rw [hupperPrimary₀]
    exact sixNodeUpperRootRegularizedPrincipalCoefficient_pos
      hord hH hrhoBase hsigmaBase
  let lowerRate : ℝ := -(lowerPrimary target₀) / 2
  let upperRate : ℝ := upperPrimary target₀ / 2
  let crossBound : ℝ :=
    |lowerTransverse target₀| + |upperTransverse target₀| + 2
  have hlowerRate : 0 < lowerRate := by
    dsimp only [lowerRate]
    exact div_pos (neg_pos.mpr hlower₀neg) (by norm_num)
  have hupperRate : 0 < upperRate := by
    dsimp only [upperRate]
    exact div_pos hupper₀pos (by norm_num)
  have hcrossBound : 0 ≤ crossBound := by
    dsimp only [crossBound]
    positivity
  have hlowerTendsto : Tendsto (fun n ↦ lowerPrimary (target n))
      atTop (nhds (lowerPrimary target₀)) := by
    exact hlowerPrimaryContinuous.tendsto.comp htarget
  have hupperTendsto : Tendsto (fun n ↦ upperPrimary (target n))
      atTop (nhds (upperPrimary target₀)) := by
    exact hupperPrimaryContinuous.tendsto.comp htarget
  have hlowerTransverseTendsto :
      Tendsto (fun n ↦ |lowerTransverse (target n)|)
        atTop (nhds |lowerTransverse target₀|) := by
    exact hlowerTransverseContinuous.abs.tendsto.comp htarget
  have hupperTransverseTendsto :
      Tendsto (fun n ↦ |upperTransverse (target n)|)
        atTop (nhds |upperTransverse target₀|) := by
    exact hupperTransverseContinuous.abs.tendsto.comp htarget
  have hlowerCoefficient : ∀ᶠ n in atTop,
      lowerPrimary (target n) ≤ -lowerRate := by
    have hlt : lowerPrimary target₀ < -lowerRate := by
      dsimp only [lowerRate]
      linarith
    exact (hlowerTendsto.eventually (eventually_lt_nhds hlt)).mono
      fun _ hn ↦ hn.le
  have hupperCoefficient : ∀ᶠ n in atTop,
      upperRate ≤ upperPrimary (target n) := by
    have hlt : upperRate < upperPrimary target₀ := by
      dsimp only [upperRate]
      linarith
    exact (hupperTendsto.eventually (eventually_gt_nhds hlt)).mono
      fun _ hn ↦ hn.le
  have hlowerTransverseBound : ∀ᶠ n in atTop,
      |lowerTransverse (target n)| ≤ crossBound := by
    have hlt : |lowerTransverse target₀| < crossBound := by
      dsimp only [crossBound]
      linarith [abs_nonneg (upperTransverse target₀)]
    exact (hlowerTransverseTendsto.eventually
      (eventually_lt_nhds hlt)).mono fun _ hn ↦ hn.le
  have hupperTransverseBound : ∀ᶠ n in atTop,
      |upperTransverse (target n)| ≤ crossBound := by
    have hlt : |upperTransverse target₀| < crossBound := by
      dsimp only [crossBound]
      linarith [abs_nonneg (lowerTransverse target₀)]
    exact (hupperTransverseTendsto.eventually
      (eventually_lt_nhds hlt)).mono fun _ hn ↦ hn.le
  have hall : ∀ᶠ n in atTop,
      (rhoReturn n - rho n =
          sixNodeLowerRootGapWeight lam (rho n) *
            (data.lowerIncomingNormal n * lowerPrimary (target n) +
              sixNodeUpperRootGapWeight lam (sigma n) *
                data.upperIncomingNormal n ^ 2 *
                  lowerTransverse (target n)) ∧
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight lam (sigma n) *
            (data.upperIncomingNormal n * upperPrimary (target n) +
              sixNodeLowerRootGapWeight lam (rho n) *
                data.lowerIncomingNormal n ^ 2 *
                  upperTransverse (target n))) ∧
      lowerPrimary (target n) ≤ -lowerRate ∧
      upperRate ≤ upperPrimary (target n) ∧
      |lowerTransverse (target n)| ≤ crossBound ∧
      |upperTransverse (target n)| ≤ crossBound := by
    filter_upwards [hcolon, hlowerCoefficient, hupperCoefficient,
      hlowerTransverseBound, hupperTransverseBound] with n
        hcolonN hlowerN hupperN hlowerTransverseN hupperTransverseN
    exact ⟨hcolonN, hlowerN, hupperN,
      hlowerTransverseN, hupperTransverseN⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  let normalForm : CurrentReturnRootNormalForm (data.shift N) := {
    coefficientRho := fun n ↦ lowerPrimary (target (N + n))
    coefficientSigma := fun n ↦ upperPrimary (target (N + n))
    crossCoeffRho := fun n ↦ lowerTransverse (target (N + n))
    crossCoeffSigma := fun n ↦ upperTransverse (target (N + n))
    lower_currentToReturn := by
      intro n
      have hn := (hN (N + n) (Nat.le_add_right N n)).1.1
      simp only [shift_lowerIncomingNormal, shift_upperIncomingNormal]
      rw [hn]
      ring
    upper_currentToReturn := by
      intro n
      have hn := (hN (N + n) (Nat.le_add_right N n)).1.2
      simp only [shift_lowerIncomingNormal, shift_upperIncomingNormal]
      rw [hn]
      ring }
  refine ⟨N, ⟨{
    normalForm := normalForm
    lowerRate := lowerRate
    upperRate := upperRate
    crossBound := crossBound
    lowerRate_pos := hlowerRate
    upperRate_pos := hupperRate
    crossBound_nonneg := hcrossBound
    coefficientRho_le := ?_
    coefficientSigma_ge := ?_
    crossCoeffRho_bound := ?_
    crossCoeffSigma_bound := ?_ }⟩⟩
  · intro n
    exact (hN (N + n) (Nat.le_add_right N n)).2.1
  · intro n
    exact (hN (N + n) (Nat.le_add_right N n)).2.2.1
  · intro n
    exact (hN (N + n) (Nat.le_add_right N n)).2.2.2.1
  · intro n
    exact (hN (N + n) (Nat.le_add_right N n)).2.2.2.2

/-- Completion specialization of the regular two-face signed
source theorem. The weight sequence is now the shifted ordered
completion retraction, so its simplex normalization and nonnegativity are
discharged internally. The signed source adapter supplies the tail normal
form and the existing one-crossing/root-recovery consumer supplies the exact
even/odd orbit convergence conclusion.

This is the complete ordinary regular-coprime two-face branch. It leaves
only the conormal one-sided alternatives and the standard summability
budgets, all of which are independent of the signed-family construction. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_shifted_completion_tendsto_regularTwoFace_and_eventually_oneSided
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ambientLam : ι → ℝ} (hlam : Function.Injective ambientLam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k,
      IsThreeStepSpectralBlock ambientLam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData ambientLam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (horder : orderedCompletionSpectrum hlam completion hcard gamma <
      orderedCompletionSpectrum hlam completion hcard beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3
      (orderedCompletionSpectrum hlam completion hcard) base).det ≠ 0)
    (henergy : threeStepWeightEnergy
      (orderedCompletionSpectrum hlam completion hcard) base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 (orderedCompletionSpectrum hlam completion hcard)
        (threeStepWeightMap
          (orderedCompletionSpectrum hlam completion hcard) base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy
        (orderedCompletionSpectrum hlam completion hcard)
        (threeStepWeightMap
          (orderedCompletionSpectrum hlam completion hcard) base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed :
      sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam completion hcard) base *
        sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam completion hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam completion hcard) base) =
      sixNodeNodalPolynomial
          (orderedCompletionSpectrum hlam completion hcard) +
        Polynomial.C (threeStepWeightEnergy
          (orderedCompletionSpectrum hlam completion hcard) base))
    (hcoprime : IsCoprime
      (sixNodeCanonicalCubic
        (orderedCompletionSpectrum hlam completion hcard) base)
      (sixNodeCanonicalCubic
        (orderedCompletionSpectrum hlam completion hcard)
        (threeStepWeightMap
          (orderedCompletionSpectrum hlam completion hcard) base)))
    (hw : Tendsto
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      atTop (nhds base))
    (honeRho :
      (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n) ∨
        (∀ᶠ n in atTop, factorData.lowerIncomingNormal n ≤ 0))
    (honeSigma :
      (∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n) ∨
        (∀ᶠ n in atTop, factorData.upperIncomingNormal n ≤ 0))
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
        factorData.upperIncomingNormal n ^ 2))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hwSimplex (n : ℕ) :
      (fun i ↦ orderedCompletionRetraction hlam completion hcard
        (N + n) i) ∈ stdSimplex ℝ (Fin 6) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by norm_num) (N + n)
  have hwSum (n : ℕ) :
      ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 :=
    (hwSimplex n).2
  have hwNonneg (n : ℕ) (i : Fin 6) :
      0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i :=
    (hwSimplex n).1 i
  have huniform : ∃ M : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (factorData.shift M)) := by
    exact factorData.exists_shift_nonempty_uniformCurrentReturnRootNormalForm_of_tendsto_regularTwoFace
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hbaseSum hfixed
        hcoprime hwSum hwNonneg hw
  exact
    threeStepOrbit_even_odd_tendsto_of_shifted_completion_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
      hlam hblock hnonzero completion hcard factorData huniform
        honeRho honeSigma hweightedRho hweightedSigma hrootRho hrootSigma

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
