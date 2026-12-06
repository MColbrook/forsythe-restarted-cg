module

public import ProofProject.SixNodeBoundaryFactorCoordinates

@[expose] public section


/-!
# A local factor chart at a boundary-regular fixed-sheet point

The boundary factor-coordinate differential was invertible
under the four actual denominator hypotheses and coprimality. This file
applies the ordinary inverse-function theorem to that differential. It is
the one-face analogue of `SixNodeLocalFactorChart`; no positivity hypothesis
is used.
-/

namespace ProofProject

noncomputable section

/-- The boundary-regular factor-coordinate differential as a continuous
linear equivalence. -/
noncomputable def sixNodeBoundaryLocalFactorCoordinateLinearEquiv
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeProbabilityTangent ≃L[ℝ] SixNodeFactorCoordinateSpace :=
  sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_regular_cleanFixedSheet
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime

theorem sixNodeBoundaryLocalFactorCoordinateLinearEquiv_coe
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    (sixNodeBoundaryLocalFactorCoordinateLinearEquiv
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime :
        SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) =
      sixNodeExplicitFactorCoordinateTangentFDeriv lam w := by
  rfl

/-- Smoothness of the affine probability chart followed by the regular
factor-coordinate map. -/
theorem contDiffAt_sixNodeLocalFactorCoordinateMap_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    ContDiffAt ℝ ⊤ (sixNodeLocalFactorCoordinateMap lam w) 0 := by
  have hweight : ContDiffAt ℝ ⊤
      (sixNodeProbabilityAffineChart w) 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ w) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦ w + z.1) 0
    exact hconst.add hsub
  have hcoord : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam)
      (sixNodeProbabilityAffineChart w 0) := by
    simpa using contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
      hlam hdet henergy hdetNext henergyNext
  exact hcoord.comp 0 hweight

/-- The actual derivative of the boundary local factor chart is the
boundary-regular linear equivalence. -/
theorem hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    HasFDerivAt (sixNodeLocalFactorCoordinateMap lam w)
      (sixNodeBoundaryLocalFactorCoordinateLinearEquiv
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) 0 := by
  have hcoord : HasFDerivAt (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) w :=
    ((contDiffAt_sixNodeExplicitFactorCoordinates_of_regular
      hlam hdet henergy hdetNext henergyNext).differentiableAt
        (by simp)).hasFDerivAt
  have hweight := hasFDerivAt_sixNodeProbabilityAffineChart w
  have hcoord0 : HasFDerivAt (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w)
      (sixNodeProbabilityAffineChart w 0) := by
    simpa using hcoord
  have hcomp := hcoord0.comp 0 hweight
  rw [sixNodeBoundaryLocalFactorCoordinateLinearEquiv_coe
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime]
  change HasFDerivAt
    ((sixNodeExplicitFactorCoordinates lam) ∘
      sixNodeProbabilityAffineChart w)
    ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w).comp
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL) 0
  exact hcomp

/-- Local inverse-function chart at a regular, possibly boundary, fixed
sheet point. -/
noncomputable def sixNodeBoundaryLocalFactorCoordinateHomeomorph
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    OpenPartialHomeomorph SixNodeProbabilityTangent
      SixNodeFactorCoordinateSpace := by
  let hdiff := contDiffAt_sixNodeLocalFactorCoordinateMap_of_regular
    hlam hdet henergy hdetNext henergyNext
  let hderiv :=
    hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_regular
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  exact hdiff.toOpenPartialHomeomorph
    (sixNodeLocalFactorCoordinateMap lam w) hderiv (by simp)

/-- The forward map of the boundary partial homeomorphism is the explicit
local factor-coordinate map. -/
theorem sixNodeBoundaryLocalFactorCoordinateHomeomorph_coe
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ((sixNodeBoundaryLocalFactorCoordinateHomeomorph
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime) :
        SixNodeProbabilityTangent → SixNodeFactorCoordinateSpace) =
      sixNodeLocalFactorCoordinateMap lam w := by
  let hdiff := contDiffAt_sixNodeLocalFactorCoordinateMap_of_regular
    hlam hdet henergy hdetNext henergyNext
  let hderiv :=
    hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_regular
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  exact hdiff.toOpenPartialHomeomorph_coe hderiv (by simp)

theorem zero_mem_sixNodeBoundaryLocalFactorCoordinateHomeomorph_source
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    (0 : SixNodeProbabilityTangent) ∈
      (sixNodeBoundaryLocalFactorCoordinateHomeomorph
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).source := by
  let hdiff := contDiffAt_sixNodeLocalFactorCoordinateMap_of_regular
    hlam hdet henergy hdetNext henergyNext
  let hderiv :=
    hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_regular
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

/-- Total spelling of the local inverse; all identities below are used only
on the corresponding target. -/
noncomputable def sixNodeBoundaryLocalFactorCoordinateInverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeFactorCoordinateSpace → SixNodeProbabilityTangent :=
  (sixNodeBoundaryLocalFactorCoordinateHomeomorph
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).symm

theorem sixNodeBoundaryLocalFactorCoordinateInverse_left_inv
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {z : SixNodeProbabilityTangent}
    (hz : z ∈ (sixNodeBoundaryLocalFactorCoordinateHomeomorph
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).source) :
    sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        (sixNodeLocalFactorCoordinateMap lam w z) = z := by
  exact (sixNodeBoundaryLocalFactorCoordinateHomeomorph
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).left_inv hz

theorem sixNodeBoundaryLocalFactorCoordinateInverse_right_inv
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {c : SixNodeFactorCoordinateSpace}
    (hc : c ∈ (sixNodeBoundaryLocalFactorCoordinateHomeomorph
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).target) :
    sixNodeLocalFactorCoordinateMap lam w
        (sixNodeBoundaryLocalFactorCoordinateInverse
          hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime c) = c := by
  exact (sixNodeBoundaryLocalFactorCoordinateHomeomorph
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).right_inv hc

theorem sixNodeExplicitFactorCoordinates_mem_boundaryLocalFactorChart_target
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeExplicitFactorCoordinates lam w ∈
      (sixNodeBoundaryLocalFactorCoordinateHomeomorph
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).target := by
  have hz := zero_mem_sixNodeBoundaryLocalFactorCoordinateHomeomorph_source
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hmap := (sixNodeBoundaryLocalFactorCoordinateHomeomorph
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).map_source hz
  rw [sixNodeBoundaryLocalFactorCoordinateHomeomorph_coe
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime] at hmap
  simpa [sixNodeLocalFactorCoordinateMap] using hmap

@[simp]
theorem sixNodeBoundaryLocalFactorCoordinateInverse_apply_base
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        (sixNodeExplicitFactorCoordinates lam w) = 0 := by
  have hz := zero_mem_sixNodeBoundaryLocalFactorCoordinateHomeomorph_source
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  simpa using sixNodeBoundaryLocalFactorCoordinateInverse_left_inv
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime hz

/-- The boundary local inverse is smooth at the fixed-sheet base
coordinates. -/
theorem contDiffAt_sixNodeBoundaryLocalFactorCoordinateInverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ContDiffAt ℝ ⊤
      (sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let e := sixNodeBoundaryLocalFactorCoordinateHomeomorph
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have ha : sixNodeExplicitFactorCoordinates lam w ∈ e.target :=
    sixNodeExplicitFactorCoordinates_mem_boundaryLocalFactorChart_target
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hinv0 : e.symm (sixNodeExplicitFactorCoordinates lam w) = 0 :=
    sixNodeBoundaryLocalFactorCoordinateInverse_apply_base
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hderiv : HasFDerivAt e
      (sixNodeBoundaryLocalFactorCoordinateLinearEquiv
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace)
      (e.symm (sixNodeExplicitFactorCoordinates lam w)) := by
    rw [hinv0]
    exact hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_regular
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hsmooth : ContDiffAt ℝ ⊤ e
      (e.symm (sixNodeExplicitFactorCoordinates lam w)) := by
    rw [hinv0]
    exact contDiffAt_sixNodeLocalFactorCoordinateMap_of_regular
      hlam hdet henergy hdetNext henergyNext
  exact e.contDiffAt_symm ha hderiv hsmooth

/-- The derivative of the boundary local inverse is the inverse of the
regular factor-coordinate differential.  This is the boundary analogue of
`hasFDerivAt_sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet`; it
does not use positivity. -/
theorem hasFDerivAt_sixNodeBoundaryLocalFactorCoordinateInverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    HasFDerivAt
      (sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime)
      ((sixNodeBoundaryLocalFactorCoordinateLinearEquiv
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).symm :
          SixNodeFactorCoordinateSpace →L[ℝ] SixNodeProbabilityTangent)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let e := sixNodeBoundaryLocalFactorCoordinateHomeomorph
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have ha : sixNodeExplicitFactorCoordinates lam w ∈ e.target :=
    sixNodeExplicitFactorCoordinates_mem_boundaryLocalFactorChart_target
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hinv0 : e.symm (sixNodeExplicitFactorCoordinates lam w) = 0 :=
    sixNodeBoundaryLocalFactorCoordinateInverse_apply_base
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hforward : HasFDerivAt e
      (sixNodeBoundaryLocalFactorCoordinateLinearEquiv
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace)
      (e.symm (sixNodeExplicitFactorCoordinates lam w)) := by
    rw [hinv0]
    exact hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_regular
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  change HasFDerivAt e.symm
    ((sixNodeBoundaryLocalFactorCoordinateLinearEquiv
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).symm :
        SixNodeFactorCoordinateSpace →L[ℝ] SixNodeProbabilityTangent)
    (sixNodeExplicitFactorCoordinates lam w)
  exact e.hasFDerivAt_symm ha hforward

end

end ProofProject
