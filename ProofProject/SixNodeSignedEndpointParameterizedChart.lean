module

public import ProofProject.SixNodeBoundaryFactorCoordinates

@[expose] public section


/-!
# A parameterized signed-endpoint factor chart

The signed endpoint amplitudes are external parameters.  Only the three
retained weight variables are inverted.  Equivalently, the ordinary inverse
function theorem is applied to the joint map

`((x,y),v) ↦ ((x,y), (H,U(λγ),U(λβ)))`.

At the two-face zero section its derivative is block diagonal: the identity
on the signed amplitudes and the boundary retained-coordinate equivalence.
Thus the construction never attempts to invert either squaring map.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

set_option maxHeartbeats 1200000

/-- The local inverse-function chart for the three retained coordinates at
the two-face zero section. -/
noncomputable def sixNodeBoundaryRetainedCoordinateHomeomorph
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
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
    OpenPartialHomeomorph
      (sixNodeSignedEndpointRetainedTangent gamma beta)
      SixNodeBoundaryPassiveNormalSpace := by
  let hdiff :=
    contDiffAt_sixNodeBoundaryRetainedCoordinateMap_of_regular
      (gamma := gamma) (beta := beta)
      hlam hdet henergy hdetNext henergyNext
  let hderiv :=
    hasFDerivAt_sixNodeBoundaryRetainedCoordinateMap_of_regular
      (gamma := gamma) (beta := beta)
      hlam hdet henergy hdetNext henergyNext
  rw [← sixNodeBoundaryRetainedCoordinateLinearEquiv_toContinuousLinearMap
    hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
    hsum hfixed hcoprime] at hderiv
  exact hdiff.toOpenPartialHomeomorph
    (sixNodeBoundaryRetainedCoordinateMap lam base gamma beta)
    hderiv (by simp)

/-- The retained origin belongs to the source of its boundary chart. -/
theorem zero_mem_sixNodeBoundaryRetainedCoordinateHomeomorph_source
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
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
    (0 : sixNodeSignedEndpointRetainedTangent gamma beta) ∈
      (sixNodeBoundaryRetainedCoordinateHomeomorph
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime).source := by
  let hdiff :=
    contDiffAt_sixNodeBoundaryRetainedCoordinateMap_of_regular
      (gamma := gamma) (beta := beta)
      hlam hdet henergy hdetNext henergyNext
  let hderiv :=
    hasFDerivAt_sixNodeBoundaryRetainedCoordinateMap_of_regular
      (gamma := gamma) (beta := beta)
      hlam hdet henergy hdetNext henergyNext
  rw [← sixNodeBoundaryRetainedCoordinateLinearEquiv_toContinuousLinearMap
    hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
    hsum hfixed hcoprime] at hderiv
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

/-- Source space of the joint parameterized chart. -/
abbrev SixNodeSignedEndpointParameterizedSource
    (gamma beta : Fin 6) :=
  (ℝ × ℝ) × sixNodeSignedEndpointRetainedTangent gamma beta

/-- Target space of the joint parameterized chart. -/
abbrev SixNodeSignedEndpointParameterizedTarget :=
  (ℝ × ℝ) × SixNodeBoundaryPassiveNormalSpace

/-- Signed-amplitude weight reconstruction, with the external amplitudes
placed before the retained variables. -/
def sixNodeSignedEndpointParameterizedWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointParameterizedSource gamma beta → (Fin 6 → ℝ) :=
  fun p ↦ sixNodeSignedEndpointWeight base gamma beta pivot (p.2, p.1)

@[simp]
theorem sixNodeSignedEndpointParameterizedWeight_zero
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    sixNodeSignedEndpointParameterizedWeight base gamma beta pivot 0 =
      base := by
  change sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = base
  exact sixNodeSignedEndpointWeight_origin base gamma beta pivot

/-- First derivative of the signed weight reconstruction at the zero
section.  Signed amplitudes have no first-order contribution; only the
retained variable survives. -/
def sixNodeSignedEndpointParameterizedWeightFDeriv
    (gamma beta : Fin 6) :
    SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
      (Fin 6 → ℝ) :=
  (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.comp
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
      (sixNodeSignedEndpointRetainedTangent gamma beta))

@[simp]
theorem sixNodeSignedEndpointParameterizedWeightFDeriv_apply
    (gamma beta : Fin 6)
    (p : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeSignedEndpointParameterizedWeightFDeriv gamma beta p = p.2.1 :=
  rfl

/-- Exact first jet of the signed reconstruction at the zero section. -/
theorem hasFDerivAt_sixNodeSignedEndpointParameterizedWeight_zero
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    HasFDerivAt
      (sixNodeSignedEndpointParameterizedWeight base gamma beta pivot)
      (sixNodeSignedEndpointParameterizedWeightFDeriv gamma beta) 0 := by
  let Source := SixNodeSignedEndpointParameterizedSource gamma beta
  let fstAmp : Source →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ)
      (sixNodeSignedEndpointRetainedTangent gamma beta)
  let xCoord : Source →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp fstAmp
  let yCoord : Source →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp fstAmp
  have hx : HasFDerivAt (fun p : Source ↦ p.1.1)
      xCoord 0 := by
    change HasFDerivAt (xCoord : Source → ℝ) xCoord 0
    exact xCoord.hasFDerivAt
  have hy : HasFDerivAt (fun p : Source ↦ p.1.2)
      yCoord 0 := by
    change HasFDerivAt (yCoord : Source → ℝ) yCoord 0
    exact yCoord.hasFDerivAt
  have hx2 : HasFDerivAt (fun p : Source ↦ p.1.1 ^ 2)
      (0 : Source →L[ℝ] ℝ) (0 : Source) := by
    simpa using hx.pow 2
  have hy2 : HasFDerivAt (fun p : Source ↦ p.1.2 ^ 2)
      (0 : Source →L[ℝ] ℝ) (0 : Source) := by
    simpa using hy.pow 2
  have hsingleX : HasFDerivAt
      (fun p : Source ↦ Pi.single gamma (p.1.1 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) (0 : Source) := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) gamma).hasFDerivAt.comp
        0 hx2
  have hsingleY : HasFDerivAt
      (fun p : Source ↦ Pi.single beta (p.1.2 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) (0 : Source) := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) beta).hasFDerivAt.comp
        0 hy2
  have hsinglePivot : HasFDerivAt
      (fun p : Source ↦ Pi.single pivot (p.1.1 ^ 2 + p.1.2 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) (0 : Source) := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) pivot).hasFDerivAt.comp
        0 (hx2.add hy2)
  have hbase : HasFDerivAt (fun _ : Source ↦ base)
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) (0 : Source) :=
    hasFDerivAt_const (E := Source) base 0
  have hv : HasFDerivAt
      (fun p : Source ↦ (p.2.1 : Fin 6 → ℝ))
      (sixNodeSignedEndpointParameterizedWeightFDeriv gamma beta) 0 := by
    exact (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.hasFDerivAt.comp
      0 ((ContinuousLinearMap.snd ℝ (ℝ × ℝ)
        (sixNodeSignedEndpointRetainedTangent gamma beta)).hasFDerivAt)
  change HasFDerivAt
    (fun p : Source ↦ base + (p.2.1 : Fin 6 → ℝ) +
      Pi.single gamma (p.1.1 ^ 2) + Pi.single beta (p.1.2 ^ 2) -
        Pi.single pivot (p.1.1 ^ 2 + p.1.2 ^ 2))
    (sixNodeSignedEndpointParameterizedWeightFDeriv gamma beta) 0
  simpa using (((hbase.add hv).add hsingleX).add hsingleY).sub hsinglePivot

/-- The joint map leaves signed amplitudes untouched and records the three
retained factor coordinates of the reconstructed weight. -/
def sixNodeSignedEndpointJointCoordinateMap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointParameterizedTarget :=
  fun p ↦ (p.1,
    sixNodeBoundaryFactorProjection lam gamma beta
      (sixNodeExplicitFactorCoordinates lam
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot p)))

/-- The parameter-first signed reconstruction is globally smooth. -/
theorem contDiff_sixNodeSignedEndpointParameterizedWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    ContDiff ℝ ⊤
      (sixNodeSignedEndpointParameterizedWeight base gamma beta pivot) := by
  have hreorder : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
        ((p.2, p.1) : SixNodeSignedEndpointWeightChartSpace gamma beta)) := by
    fun_prop
  change ContDiff ℝ ⊤
    (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
      sixNodeSignedEndpointWeight base gamma beta pivot (p.2, p.1))
  exact (contDiff_sixNodeSignedEndpointWeight base gamma beta pivot).comp
    hreorder

/-- The actual block-diagonal derivative of the joint parameterized map at
the zero section, before bundling it as an equivalence. -/
def sixNodeSignedEndpointJointCoordinateFDeriv
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
      SixNodeSignedEndpointParameterizedTarget :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
      (sixNodeSignedEndpointRetainedTangent gamma beta)).prod
    ((sixNodeBoundaryFactorProjection lam gamma beta).comp
      ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base).comp
        (sixNodeSignedEndpointParameterizedWeightFDeriv gamma beta)))

@[simp]
theorem sixNodeSignedEndpointJointCoordinateFDeriv_apply
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeSignedEndpointJointCoordinateFDeriv lam base gamma beta p =
      (p.1, sixNodeBoundaryFactorProjection lam gamma beta
        ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) p.2.1)) :=
  rfl

/-- The joint parameterized coordinate map has its displayed exact first
jet at the zero section. -/
theorem hasFDerivAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    HasFDerivAt
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot)
      (sixNodeSignedEndpointJointCoordinateFDeriv
        lam base gamma beta) 0 := by
  have hweight :=
    hasFDerivAt_sixNodeSignedEndpointParameterizedWeight_zero
      base gamma beta pivot
  have hcoordBase : HasFDerivAt
      (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) base :=
    ((contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
      hlam hdet henergy hdetNext henergyNext).differentiableAt
        (by simp)).hasFDerivAt
  have hcoordAt : HasFDerivAt
      (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base)
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot 0) := by
    simpa using hcoordBase
  have hfactor := hcoordAt.comp 0 hweight
  have hprojected :=
    (sixNodeBoundaryFactorProjection lam gamma beta).hasFDerivAt.comp
      0 hfactor
  have hfirst : HasFDerivAt
      (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦ p.1)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
        (sixNodeSignedEndpointRetainedTangent gamma beta)) 0 :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
      (sixNodeSignedEndpointRetainedTangent gamma beta)).hasFDerivAt
  change HasFDerivAt
    (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
      (p.1, sixNodeBoundaryFactorProjection lam gamma beta
        (sixNodeExplicitFactorCoordinates lam
          (sixNodeSignedEndpointParameterizedWeight
            base gamma beta pivot p))))
    (sixNodeSignedEndpointJointCoordinateFDeriv lam base gamma beta) 0
  exact hfirst.prodMk hprojected

/-- Smoothness of the joint parameterized coordinate map at the boundary
zero section. -/
theorem contDiffAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot) 0 := by
  have hweight : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointParameterizedWeight base gamma beta pivot) 0 :=
    (contDiff_sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot).contDiffAt
  have hcoordBase := contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
    hlam hdet henergy hdetNext henergyNext
  have hcoordAt : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam)
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot 0) := by
    simpa using hcoordBase
  have hfactor := hcoordAt.comp 0 hweight
  have hprojected :=
    (sixNodeBoundaryFactorProjection lam gamma beta).contDiff.contDiffAt.comp
      0 hfactor
  change ContDiffAt ℝ ⊤
    (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
      (p.1, sixNodeBoundaryFactorProjection lam gamma beta
        (sixNodeExplicitFactorCoordinates lam
          (sixNodeSignedEndpointParameterizedWeight
            base gamma beta pivot p)))) 0
  exact (by fun_prop : ContDiffAt ℝ ⊤
    (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦ p.1) 0).prodMk
      hprojected

/-- Block-diagonal continuous linear equivalence at the zero section. -/
noncomputable def sixNodeSignedEndpointJointCoordinateLinearEquiv
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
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
    SixNodeSignedEndpointParameterizedSource gamma beta ≃L[ℝ]
      SixNodeSignedEndpointParameterizedTarget :=
  (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
    (sixNodeBoundaryRetainedCoordinateLinearEquiv
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hsum hfixed hcoprime)

/-- The block equivalence is exactly the actual joint derivative. -/
theorem sixNodeSignedEndpointJointCoordinateLinearEquiv_toContinuousLinearMap
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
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
    (sixNodeSignedEndpointJointCoordinateLinearEquiv
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hsum hfixed hcoprime :
        SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
          SixNodeSignedEndpointParameterizedTarget) =
      sixNodeSignedEndpointJointCoordinateFDeriv
        lam base gamma beta := by
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · rfl
  · change (sixNodeBoundaryRetainedCoordinateLinearEquiv
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime) p.2 =
      sixNodeBoundaryFactorProjection lam gamma beta
        ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) base) p.2.1)
    have hmap := congrArg
      (fun L : sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ]
          SixNodeBoundaryPassiveNormalSpace ↦ L p.2)
      (sixNodeBoundaryRetainedCoordinateLinearEquiv_toContinuousLinearMap
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime)
    simpa [sixNodeBoundaryRetainedCoordinateFDeriv] using hmap

/-- The derivative of the joint map is the block-diagonal
equivalence. -/
theorem hasFDerivAt_sixNodeSignedEndpointJointCoordinateMap_equiv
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
    HasFDerivAt
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot)
      (sixNodeSignedEndpointJointCoordinateLinearEquiv
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime :
          SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
            SixNodeSignedEndpointParameterizedTarget) 0 := by
  rw [sixNodeSignedEndpointJointCoordinateLinearEquiv_toContinuousLinearMap
    hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
    hsum hfixed hcoprime]
  exact hasFDerivAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext

/-- The ordinary inverse-function theorem applied to the joint map.  Since
the amplitude block is the identity, this is precisely a parameterized IFT
in the retained variables. -/
noncomputable def sixNodeSignedEndpointJointCoordinateHomeomorph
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
    OpenPartialHomeomorph
      (SixNodeSignedEndpointParameterizedSource gamma beta)
      SixNodeSignedEndpointParameterizedTarget := by
  let hdiff :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext
  let hderiv :=
    hasFDerivAt_sixNodeSignedEndpointJointCoordinateMap_equiv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  exact hdiff.toOpenPartialHomeomorph
    (sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot) hderiv (by simp)

/-- The joint zero section belongs to the source of the parameterized
chart. -/
theorem zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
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
    (0 : SixNodeSignedEndpointParameterizedSource gamma beta) ∈
      (sixNodeSignedEndpointJointCoordinateHomeomorph
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hsum hfixed hcoprime).source := by
  let hdiff :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext
  let hderiv :=
    hasFDerivAt_sixNodeSignedEndpointJointCoordinateMap_equiv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

/-- Total-function presentation of the local parameterized inverse. -/
noncomputable def sixNodeSignedEndpointJointCoordinateInverse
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
    SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta :=
  (sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime).symm

/-- Exact left-inverse identity on the source of the parameterized chart. -/
theorem sixNodeSignedEndpointJointCoordinateInverse_left_inv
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
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {p : SixNodeSignedEndpointParameterizedSource gamma beta}
    (hp : p ∈ (sixNodeSignedEndpointJointCoordinateHomeomorph
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime).source) :
    sixNodeSignedEndpointJointCoordinateInverse
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot p) = p := by
  exact (sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime).left_inv hp

/-- The joint inverse is `C^∞` at the zero-section image. -/
theorem contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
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
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointJointCoordinateInverse
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0) := by
  let e := sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hzero : (0 : SixNodeSignedEndpointParameterizedSource gamma beta) ∈
      e.source :=
    zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have htarget : sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0 ∈ e.target := by
    exact e.map_source hzero
  have hinvzero : e.symm
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0) = 0 := by
    exact e.left_inv hzero
  have hderiv : HasFDerivAt e
      (sixNodeSignedEndpointJointCoordinateLinearEquiv
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime :
          SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
            SixNodeSignedEndpointParameterizedTarget)
      (e.symm (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0)) := by
    rw [hinvzero]
    change HasFDerivAt
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot)
      (sixNodeSignedEndpointJointCoordinateLinearEquiv
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hcoprime :
          SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
            SixNodeSignedEndpointParameterizedTarget) 0
    exact hasFDerivAt_sixNodeSignedEndpointJointCoordinateMap_equiv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hsmooth : ContDiffAt ℝ ⊤ e
      (e.symm (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0)) := by
    rw [hinvzero]
    change ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot) 0
    exact contDiffAt_sixNodeSignedEndpointJointCoordinateMap_of_regular
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext
  change ContDiffAt ℝ ⊤ e.symm
    (sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0)
  exact e.contDiffAt_symm htarget hderiv hsmooth

end

end ProofProject
