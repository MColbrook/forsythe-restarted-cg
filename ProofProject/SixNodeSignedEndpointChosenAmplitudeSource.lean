module

public import ProofProject.SixNodeCompletionSignedEndpointSourceAdapter

@[expose] public section


/-!
# Signed endpoint sources with prescribed amplitude signs

The completion sampler uses nonnegative square roots.  The quadratic-gcd
allocation sheets instead come with already chosen signed amplitudes.  This
small adapter records the same retained-weight reconstruction with those
signs and proves the exact weight identity from the two endpoint-square
equalities.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

/-- Source coordinates reconstructed from a weight and two prescribed
signed endpoint amplitudes. -/
def sixNodeSignedEndpointChosenAmplitudeSource
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : Fin 6 → ℝ) (hwSum : ∑ i : Fin 6, w i = 1)
    (x y : ℝ) :
    SixNodeSignedEndpointParameterizedSource gamma beta :=
  ((x, y), sixNodeSignedEndpointRetainedOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum)

/-- The chosen-amplitude source reconstructs the supplied weight whenever
the two endpoint weights are the corresponding squares. -/
theorem sixNodeSignedEndpointParameterizedWeight_chosenAmplitudeSource
    {base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hwSum : ∑ i : Fin 6, w i = 1)
    {x y : ℝ} (hwGamma : w gamma = x ^ 2)
    (hwBeta : w beta = y ^ 2) :
    sixNodeSignedEndpointParameterizedWeight base gamma beta pivot
        (sixNodeSignedEndpointChosenAmplitudeSource
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum w hwSum x y) = w := by
  change base + sixNodeSignedEndpointRetainedRaw base gamma beta pivot w +
      Pi.single gamma (x ^ 2) + Pi.single beta (y ^ 2) -
        Pi.single pivot (x ^ 2 + y ^ 2) = w
  rw [← hwGamma, ← hwBeta]
  unfold sixNodeSignedEndpointRetainedRaw
  abel

/-- At the two-face base and zero amplitudes the chosen source is the
origin. -/
@[simp]
theorem sixNodeSignedEndpointChosenAmplitudeSource_self
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1) :
    sixNodeSignedEndpointChosenAmplitudeSource
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
        hbaseSum base hbaseSum 0 0 = 0 := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact sixNodeSignedEndpointRetainedRaw_self hbaseGamma hbaseBeta

/-- Chosen-amplitude sources converge to the zero source whenever their
weights converge to the two-face base and both chosen amplitudes converge
to zero.  No square-root convention is involved. -/
theorem tendsto_sixNodeSignedEndpointChosenAmplitudeSource_zero
    {T : Type} {l : Filter T}
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : T → Fin 6 → ℝ} (hwSum : ∀ t, ∑ i : Fin 6, w t i = 1)
    {x y : T → ℝ}
    (hw : Tendsto w l (nhds base))
    (hx : Tendsto x l (nhds 0)) (hy : Tendsto y l (nhds 0)) :
    Tendsto
      (fun t ↦ sixNodeSignedEndpointChosenAmplitudeSource
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w t) (hwSum t) (x t) (y t))
      l (nhds 0) := by
  have hraw : Tendsto
      (fun t ↦ sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot (w t)) l (nhds 0) := by
    have h := (continuous_sixNodeSignedEndpointRetainedRaw
      base gamma beta pivot).continuousAt.tendsto.comp hw
    change Tendsto
      (fun t ↦ sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot (w t)) l
      (nhds (sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot base)) at h
    simpa only [sixNodeSignedEndpointRetainedRaw_self
      hbaseGamma hbaseBeta] using h
  have htangent : Tendsto
      (fun t ↦ sixNodeSignedEndpointRetainedOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w t) (hwSum t)) l (nhds 0) := by
    rw [tendsto_subtype_rng]
    exact hraw
  exact (hx.prodMk_nhds hy).prodMk_nhds htangent

end

end ProofProject
