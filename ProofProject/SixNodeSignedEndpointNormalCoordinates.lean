module

public import ProofProject.SixNodeSignedEndpointReconstructedReturn

@[expose] public section


/-!
# Signed endpoint return in normal target coordinates

The parameterized inverse chart keeps both signed amplitudes as external
parameters and inverts only the retained variables. This module transfers
the exact outer Hadamard factors from the raw polynomial reconstruction to
the target coordinates `(x,y,H,U(gamma),U(beta))`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

set_option maxHeartbeats 2400000

/-- The local inverse preserves the two signed amplitudes exactly on a
neighborhood of the target base.  This is the formal parameterized-IFT
statement: no square map is inverted. -/
theorem eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ∀ᶠ t in nhds target0, (inv t).1 = t.1 := by
  dsimp only
  let e := sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hzero : (0 : SixNodeSignedEndpointParameterizedSource gamma beta) ∈
      e.source :=
    zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have htarget0 : sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0 ∈ e.target := e.map_source hzero
  have htarget : ∀ᶠ t in nhds
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0), t ∈ e.target :=
    e.open_target.mem_nhds htarget0
  filter_upwards [htarget] with t ht
  have hright := e.right_inv ht
  have hfirst := congrArg Prod.fst hright
  change (e.symm t).1 = t.1
  exact hfirst

/-- In target coordinates the lower labelled root increment still
has the exact factor `x²`. The quotient is an continuous germ. -/
theorem exists_sixNodeSignedEndpointTargetLowerRootIncrement_sq_factor
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (horder : lam gamma < lam beta) :
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ∃ q : SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContinuousAt q target0 ∧
      ∀ᶠ t in nhds target0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot ((inv t).2, (inv t).1) =
          t.1.1 ^ 2 * q t := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    fun s ↦ ((s.2, s.1.2), s.1.1)
  obtain ⟨qRaw, hqRawCont, hqRaw⟩ :=
    exists_sixNodeSignedEndpointLowerRootIncrement_sq_factor
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hgp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  let q : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ qRaw (reorder (inv t))
  have hinv0 : inv target0 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hinvCont : ContinuousAt inv target0 :=
    (contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime).continuousAt
  have hreorder : ContinuousAt reorder 0 := by
    fun_prop
  have hreorder0 : reorder 0 = 0 := by
    rfl
  have hreorderInv : ContinuousAt (fun t ↦ reorder (inv t)) target0 := by
    have hinvCont0 : ContinuousAt inv target0 := hinvCont
    exact hreorder.comp_of_eq hinvCont0 hinv0
  have hreorderInv0 : reorder (inv target0) = 0 := by
    rw [hinv0, hreorder0]
  have hqCont : ContinuousAt q target0 := by
    change ContinuousAt (fun t ↦ qRaw (reorder (inv t))) target0
    exact hqRawCont.comp_of_eq hreorderInv hreorderInv0
  refine ⟨q, hqCont, ?_⟩
  have hreorderInvT : Tendsto (fun t ↦ reorder (inv t))
      (nhds target0) (nhds 0) := by
    simpa only [hreorderInv0] using hreorderInv.tendsto
  have hraw : ∀ᶠ t in nhds target0,
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot (reorder (inv t)) =
        (reorder (inv t)).2 ^ 2 * qRaw (reorder (inv t)) :=
    hreorderInvT.eventually hqRaw
  have hamp :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  filter_upwards [hraw, hamp] with t ht hampT
  change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot ((inv t).2, (inv t).1) =
    t.1.1 ^ 2 * q t
  rw [← hampT]
  simpa [sixNodeSignedEndpointLowerRootIncrementParameterized,
    reorder, q] using ht

/-- Upper target-coordinate counterpart, with the exact factor `y²`. -/
theorem exists_sixNodeSignedEndpointTargetUpperRootIncrement_sq_factor
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (horder : lam gamma < lam beta) :
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ∃ q : SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContinuousAt q target0 ∧
      ∀ᶠ t in nhds target0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot ((inv t).2, (inv t).1) =
          t.1.2 ^ 2 * q t := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    fun s ↦ ((s.2, s.1.1), s.1.2)
  obtain ⟨qRaw, hqRawCont, hqRaw⟩ :=
    exists_sixNodeSignedEndpointUpperRootIncrement_sq_factor
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  let q : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ qRaw (reorder (inv t))
  have hinv0 : inv target0 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hinvCont : ContinuousAt inv target0 :=
    (contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime).continuousAt
  have hreorder : ContinuousAt reorder 0 := by
    fun_prop
  have hreorder0 : reorder 0 = 0 := by
    rfl
  have hreorderInv : ContinuousAt (fun t ↦ reorder (inv t)) target0 := by
    exact hreorder.comp_of_eq hinvCont hinv0
  have hreorderInv0 : reorder (inv target0) = 0 := by
    rw [hinv0, hreorder0]
  have hqCont : ContinuousAt q target0 := by
    change ContinuousAt (fun t ↦ qRaw (reorder (inv t))) target0
    exact hqRawCont.comp_of_eq hreorderInv hreorderInv0
  refine ⟨q, hqCont, ?_⟩
  have hreorderInvT : Tendsto (fun t ↦ reorder (inv t))
      (nhds target0) (nhds 0) := by
    simpa only [hreorderInv0] using hreorderInv.tendsto
  have hraw : ∀ᶠ t in nhds target0,
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot (reorder (inv t)) =
        (reorder (inv t)).2 ^ 2 * qRaw (reorder (inv t)) :=
    hreorderInvT.eventually hqRaw
  have hamp :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  filter_upwards [hraw, hamp] with t ht hampT
  change sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot ((inv t).2, (inv t).1) =
    t.1.2 ^ 2 * q t
  rw [← hampT]
  simpa [sixNodeSignedEndpointUpperRootIncrementParameterized,
    reorder, q] using ht

/-! ## Identification of the target normal with the actual affine normal -/

/-- Reconstructed weight associated with a target point and a supplied
parameterized inverse. -/
def sixNodeSignedEndpointTargetWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (inv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta)
    (t : SixNodeSignedEndpointParameterizedTarget) : Fin 6 → ℝ :=
  sixNodeSignedEndpointWeight base gamma beta pivot
    ((inv t).2, (inv t).1)

/-- Actual current affine factor normal reconstructed from target
coordinates. -/
def sixNodeSignedEndpointTargetCurrentFactorNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (inv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta)
    (t : SixNodeSignedEndpointParameterizedTarget) : Polynomial ℝ :=
  sixNodeExplicitFactorNormal lam
    (sixNodeSignedEndpointTargetWeight base gamma beta pivot inv t)

/-- The four one-step denominator conditions persist throughout a
neighborhood of the raw signed-chart origin. -/
theorem eventually_sixNodeSignedEndpointWeight_regular_denominators
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ∀ᶠ p in nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta),
      (finiteMomentGram 3 lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p)).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p) ≠ 0 ∧
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p))).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (threeStepWeightMap lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p)) ≠ 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let W₁ := fun p ↦ threeStepWeightMap lam (W p)
  have hW : ContinuousAt W origin :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).continuous.continuousAt
  have hW0 : W origin = base := by
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hWt : Tendsto W (nhds origin) (nhds base) := by
    simpa only [hW0] using hW.tendsto
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) base :=
    contDiffAt_threeStepWeightMap lam hdet henergy
  have hW₁t : Tendsto W₁ (nhds origin)
      (nhds (threeStepWeightMap lam base)) := by
    simpa only [W₁, Function.comp_def] using
      hmap.continuousAt.tendsto.comp hWt
  have hdetT : Tendsto
      (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
      (nhds origin) (nhds (finiteMomentGram 3 lam base).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hWt
  have henergyT : Tendsto
      (fun p ↦ threeStepWeightEnergy lam (W p))
      (nhds origin) (nhds (threeStepWeightEnergy lam base)) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hWt
  have hdetNextT : Tendsto
      (fun p ↦ (finiteMomentGram 3 lam (W₁ p)).det)
      (nhds origin)
      (nhds (finiteMomentGram 3 lam
        (threeStepWeightMap lam base)).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hW₁t
  have henergyNextT : Tendsto
      (fun p ↦ threeStepWeightEnergy lam (W₁ p))
      (nhds origin)
      (nhds (threeStepWeightEnergy lam
        (threeStepWeightMap lam base))) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt.tendsto.comp
        hW₁t
  filter_upwards
    [hdetT.eventually (eventually_ne_nhds hdet),
      henergyT.eventually (eventually_ne_nhds henergy),
      hdetNextT.eventually (eventually_ne_nhds hdetNext),
      henergyNextT.eventually (eventually_ne_nhds henergyNext)] with
      p hpDet hpEnergy hpDetNext hpEnergyNext
  exact ⟨hpDet, hpEnergy, hpDetNext, hpEnergyNext⟩

/-- The same four regularity conditions, transported through the parameterized inverse chart. -/
theorem eventually_sixNodeSignedEndpointTargetWeight_regular_denominators
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ∀ᶠ t in nhds target0,
      (finiteMomentGram 3 lam
        (sixNodeSignedEndpointTargetWeight
          base gamma beta pivot inv t)).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (sixNodeSignedEndpointTargetWeight
          base gamma beta pivot inv t) ≠ 0 ∧
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam
          (sixNodeSignedEndpointTargetWeight
            base gamma beta pivot inv t))).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (threeStepWeightMap lam
          (sixNodeSignedEndpointTargetWeight
            base gamma beta pivot inv t)) ≠ 0 := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hinv0 : inv target0 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hinvCont : ContinuousAt inv target0 :=
    (contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime).continuousAt
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun s ↦ (s.2, s.1)
  have hreorder : ContinuousAt reorder 0 := by
    fun_prop
  have hcomp : ContinuousAt (fun t ↦ reorder (inv t)) target0 :=
    hreorder.comp_of_eq hinvCont hinv0
  have hvalue : reorder (inv target0) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rw [hinv0]
    rfl
  have hreorderInv : Tendsto (fun t ↦ reorder (inv t))
      (nhds target0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hvalue]
    exact hcomp.tendsto
  have hraw :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have htransport := hreorderInv.eventually hraw
  simpa only [reorder, sixNodeSignedEndpointTargetWeight] using htransport

/-- On the target neighborhood, the stored two normal coordinates
are exactly the actual affine normal evaluated at the two omitted spectral
nodes. -/
theorem eventually_sixNodeSignedEndpointTargetCurrentFactorNormal_evals_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ∀ᶠ t in nhds target0,
      (sixNodeSignedEndpointTargetCurrentFactorNormal
          lam base gamma beta pivot inv t).eval (lam gamma) = t.2.2 0 ∧
      (sixNodeSignedEndpointTargetCurrentFactorNormal
          lam base gamma beta pivot inv t).eval (lam beta) = t.2.2 1 := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let e := sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hzero : (0 : SixNodeSignedEndpointParameterizedSource gamma beta) ∈
      e.source :=
    zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have htarget0 : target0 ∈ e.target := e.map_source hzero
  have htarget : ∀ᶠ t in nhds target0, t ∈ e.target :=
    e.open_target.mem_nhds htarget0
  have hinv0 : inv target0 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime hzero
  have hinvCont : ContinuousAt inv target0 :=
    (contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime).continuousAt
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun s ↦ (s.2, s.1)
  have hreorder : ContinuousAt reorder 0 := by
    fun_prop
  have hreorderInv : Tendsto (fun t ↦ reorder (inv t))
      (nhds target0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hcomp : ContinuousAt (fun t ↦ reorder (inv t)) target0 :=
      hreorder.comp_of_eq hinvCont hinv0
    have hvalue : reorder (inv target0) =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rw [hinv0]
      rfl
    rw [← hvalue]
    exact hcomp.tendsto
  have hregularRaw :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hregular := hreorderInv.eventually hregularRaw
  filter_upwards [htarget, hregular] with t ht hreg
  have hright := e.right_inv ht
  change sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot (e.symm t) = t at hright
  have hpassive := congrArg (fun q : SixNodeSignedEndpointParameterizedTarget
    ↦ q.2) hright
  have hinve : inv t = e.symm t := by
    rfl
  have hprojection :
      sixNodeBoundaryFactorProjection lam gamma beta
        (sixNodeExplicitFactorCoordinates lam
          (sixNodeSignedEndpointTargetWeight
            base gamma beta pivot inv t)) = t.2 := by
    change sixNodeBoundaryFactorProjection lam gamma beta
      (sixNodeExplicitFactorCoordinates lam
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot (inv t))) = t.2
    rw [hinve]
    exact hpassive
  rw [sixNodeBoundaryFactorProjection_apply] at hprojection
  have hnormalValues := congrArg
    (fun q : SixNodeBoundaryPassiveNormalSpace ↦ q.2) hprojection
  have hnormalDeg :
      (sixNodeSignedEndpointTargetCurrentFactorNormal
        lam base gamma beta pivot inv t).natDegree ≤ 1 := by
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  constructor
  · rw [affinePolynomial_eval_eq_coefficients hnormalDeg]
    have h := congrFun hnormalValues 0
    simpa [sixNodeSignedEndpointTargetCurrentFactorNormal,
      sixNodeSignedEndpointTargetWeight,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using h
  · rw [affinePolynomial_eval_eq_coefficients hnormalDeg]
    have h := congrFun hnormalValues 1
    simpa [sixNodeSignedEndpointTargetCurrentFactorNormal,
      sixNodeSignedEndpointTargetWeight,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using h

/-- Equivalently, the actual current normal polynomial is the explicit
affine interpolation of the two target normal coordinates. -/
theorem eventually_sixNodeSignedEndpointTargetCurrentFactorNormal_eq_affine
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ∀ᶠ t in nhds target0,
      sixNodeSignedEndpointTargetCurrentFactorNormal
          lam base gamma beta pivot inv t =
        sixNodeAffineFromRootValues (lam gamma) (lam beta) t.2.2 := by
  dsimp only
  have hevals :=
    eventually_sixNodeSignedEndpointTargetCurrentFactorNormal_evals_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hregular :=
    eventually_sixNodeSignedEndpointTargetWeight_regular_denominators
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  filter_upwards [hevals, hregular] with t ht hreg
  let U := sixNodeSignedEndpointTargetCurrentFactorNormal
    lam base gamma beta pivot
      (sixNodeSignedEndpointJointCoordinateInverse
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime) t
  have hdegree : U.natDegree ≤ 1 := by
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  calc
    U = sixNodeAffineFromRootValues (lam gamma) (lam beta)
        ![U.eval (lam gamma), U.eval (lam beta)] :=
      (sixNodeAffineFromRootValues_evals_eq (hlam.ne hgb) hdegree).symm
    _ = sixNodeAffineFromRootValues (lam gamma) (lam beta) t.2.2 := by
      congr 1
      funext j
      fin_cases j
      · exact ht.1
      · exact ht.2

end

end ProofProject
