module

public import ProofProject.SixNodeActualCoordinateDerivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


/-!
# Local factor coordinates on the six-node probability simplex

At a positive clean fixed point, the five explicit coordinates `(H,K,U)`
form a local chart on the five-dimensional probability simplex.
This module gives the affine tangent parametrisation and the inverse
function theorem once, so the later return-map Taylor calculations can be
performed directly in factor coordinates.
-/

namespace ProofProject

noncomputable section

/-- Affine parametrisation of the probability hyperplane through `w`. -/
def sixNodeProbabilityAffineChart
    (w : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : Fin 6 → ℝ :=
  w + z.1

@[simp]
theorem sixNodeProbabilityAffineChart_zero (w : Fin 6 → ℝ) :
    sixNodeProbabilityAffineChart w 0 = w := by
  simp [sixNodeProbabilityAffineChart]

/-- The affine parametrisation has the canonical tangent inclusion as its
Fréchet derivative. -/
theorem hasFDerivAt_sixNodeProbabilityAffineChart
    (w : Fin 6 → ℝ) :
    HasFDerivAt (sixNodeProbabilityAffineChart w)
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL 0 := by
  have hconst : HasFDerivAt
      (fun _ : SixNodeProbabilityTangent ↦ w) 0 0 :=
    hasFDerivAt_const (𝕜 := ℝ)
      (x := (0 : SixNodeProbabilityTangent)) w
  have hsub : HasFDerivAt
      (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ))
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL 0 :=
    (LinearMap.ker sixNodeWeightSumLinear).subtypeL.hasFDerivAt
  change HasFDerivAt
    (fun z : SixNodeProbabilityTangent ↦ w + z.1)
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL 0
  simpa using hconst.add hsub

/-- Explicit factor coordinates pulled back to the affine probability
tangent chart. -/
def sixNodeLocalFactorCoordinateMap
    (lam w : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) :
    SixNodeFactorCoordinateSpace :=
  sixNodeExplicitFactorCoordinates lam (sixNodeProbabilityAffineChart w z)

@[simp]
theorem sixNodeLocalFactorCoordinateMap_zero
    (lam w : Fin 6 → ℝ) :
    sixNodeLocalFactorCoordinateMap lam w 0 =
      sixNodeExplicitFactorCoordinates lam w := by
  simp [sixNodeLocalFactorCoordinateMap]

/-- The derivative of the pulled-back coordinate map is exactly the
restricted derivative defined in `SixNodeCoordinateKernel`. -/
theorem hasFDerivAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    HasFDerivAt (sixNodeLocalFactorCoordinateMap lam w)
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam w) 0 := by
  have hcoord :=
    hasFDerivAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hw heval
  have haff := hasFDerivAt_sixNodeProbabilityAffineChart w
  have hcoord0 : HasFDerivAt (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w)
      (sixNodeProbabilityAffineChart w 0) := by
    simpa using hcoord
  change HasFDerivAt
    (fun z : SixNodeProbabilityTangent ↦
      sixNodeExplicitFactorCoordinates lam
        (sixNodeProbabilityAffineChart w z))
    ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w).comp
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL) 0
  exact hcoord0.comp 0 haff

/-- Smoothness of the pulled-back coordinate map at the chart origin. -/
theorem contDiffAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    ContDiffAt ℝ ⊤ (sixNodeLocalFactorCoordinateMap lam w) 0 := by
  have hcoord :=
    contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hw heval
  have haff : ContDiffAt ℝ ⊤ (sixNodeProbabilityAffineChart w) 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ w) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦ w + z.1) 0
    simpa using hconst.add hsub
  have hcoord0 : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam)
      (sixNodeProbabilityAffineChart w 0) := by
    simpa using hcoord
  change ContDiffAt ℝ ⊤
    (fun z : SixNodeProbabilityTangent ↦
      sixNodeExplicitFactorCoordinates lam
        (sixNodeProbabilityAffineChart w z)) 0
  exact hcoord0.comp 0 haff

/-- The restricted derivative, promoted to a continuous linear equivalence
using finite dimensionality. -/
noncomputable def sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeProbabilityTangent ≃L[ℝ] SixNodeFactorCoordinateSpace :=
  (sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime).toContinuousLinearEquiv

theorem sixNodeLocalFactorCoordinateLinearEquiv_toContinuousLinearMap
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    (sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime :
        SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) =
      sixNodeExplicitFactorCoordinateTangentFDeriv lam w := by
  apply ContinuousLinearMap.ext
  intro z
  change
    (sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime) z =
      sixNodeExplicitFactorCoordinateTangentFDeriv lam w z
  rfl

/-- The local factor map has the displayed invertible derivative at the
origin of the probability-tangent chart. -/
theorem hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    HasFDerivAt (sixNodeLocalFactorCoordinateMap lam w)
      (sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) 0 := by
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  rw [sixNodeLocalFactorCoordinateLinearEquiv_toContinuousLinearMap
    hlam hw hsum hfixed hcoprime]
  exact hasFDerivAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
    hlam hw heval

/-- Local homeomorphism supplied by the inverse-function theorem. -/
noncomputable def sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    OpenPartialHomeomorph SixNodeProbabilityTangent
      SixNodeFactorCoordinateSpace := by
  let heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  let hdiff := contDiffAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
    hlam hw heval
  let hderiv :=
    hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  exact hdiff.toOpenPartialHomeomorph
    (sixNodeLocalFactorCoordinateMap lam w) hderiv (by simp)

/-- The origin belongs to the source of the local factor chart. -/
theorem zero_mem_sixNodeLocalFactorCoordinateHomeomorph_source
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    (0 : SixNodeProbabilityTangent) ∈
      (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime).source := by
  let heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  let hdiff := contDiffAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
    hlam hw heval
  let hderiv :=
    hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

/-- The local inverse, regarded as a total function but used on the target
of the accompanying open partial homeomorphism. -/
noncomputable def sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeFactorCoordinateSpace → SixNodeProbabilityTangent :=
  (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime).symm

/-- Exact left-inverse identity on the source of the local chart. -/
theorem sixNodeLocalFactorCoordinateInverse_left_inv
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {z : SixNodeProbabilityTangent}
    (hz : z ∈ (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime).source) :
    sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime
        (sixNodeLocalFactorCoordinateMap lam w z) = z := by
  exact (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime).left_inv hz

/-- Exact right-inverse identity on the target of the local chart. -/
theorem sixNodeLocalFactorCoordinateInverse_right_inv
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {c : SixNodeFactorCoordinateSpace}
    (hc : c ∈ (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime).target) :
    sixNodeLocalFactorCoordinateMap lam w
        (sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
          hlam hw hsum hfixed hcoprime c) = c := by
  exact (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime).right_inv hc

/-- The base factor coordinates lie in the target of the local chart. -/
theorem sixNodeExplicitFactorCoordinates_mem_localFactorChart_target
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeExplicitFactorCoordinates lam w ∈
      (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime).target := by
  have hz := zero_mem_sixNodeLocalFactorCoordinateHomeomorph_source
    hlam hw hsum hfixed hcoprime
  simpa [sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet,
    sixNodeLocalFactorCoordinateMap] using
    (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime).map_source hz

/-- The local inverse sends the base factor coordinates back to the zero
tangent vector. -/
@[simp]
theorem sixNodeLocalFactorCoordinateInverse_apply_base
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime
        (sixNodeExplicitFactorCoordinates lam w) = 0 := by
  have hz := zero_mem_sixNodeLocalFactorCoordinateHomeomorph_source
    hlam hw hsum hfixed hcoprime
  simpa using sixNodeLocalFactorCoordinateInverse_left_inv
    hlam hw hsum hfixed hcoprime hz

/-- The local inverse is smooth at the base factor coordinates. -/
theorem contDiffAt_sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ContDiffAt ℝ ⊤
      (sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let e := sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have ha : sixNodeExplicitFactorCoordinates lam w ∈ e.target := by
    exact sixNodeExplicitFactorCoordinates_mem_localFactorChart_target
      hlam hw hsum hfixed hcoprime
  have hinv0 : e.symm (sixNodeExplicitFactorCoordinates lam w) = 0 := by
    exact sixNodeLocalFactorCoordinateInverse_apply_base
      hlam hw hsum hfixed hcoprime
  have hderiv : HasFDerivAt e
      (sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace)
      (e.symm (sixNodeExplicitFactorCoordinates lam w)) := by
    rw [hinv0]
    change HasFDerivAt (sixNodeLocalFactorCoordinateMap lam w)
      (sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) 0
    exact hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  have hsmooth : ContDiffAt ℝ ⊤ e
      (e.symm (sixNodeExplicitFactorCoordinates lam w)) := by
    rw [hinv0]
    change ContDiffAt ℝ ⊤ (sixNodeLocalFactorCoordinateMap lam w) 0
    exact contDiffAt_sixNodeLocalFactorCoordinateMap_of_positive_regular
      hlam hw heval
  change ContDiffAt ℝ ⊤ e.symm (sixNodeExplicitFactorCoordinates lam w)
  exact e.contDiffAt_symm ha hderiv hsmooth

/-- Its derivative is the inverse of the actual coordinate differential. -/
theorem hasFDerivAt_sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    HasFDerivAt
      (sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime)
      ((sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime).symm :
          SixNodeFactorCoordinateSpace →L[ℝ] SixNodeProbabilityTangent)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let e := sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime
  have ha : sixNodeExplicitFactorCoordinates lam w ∈ e.target := by
    exact sixNodeExplicitFactorCoordinates_mem_localFactorChart_target
      hlam hw hsum hfixed hcoprime
  have hinv0 : e.symm (sixNodeExplicitFactorCoordinates lam w) = 0 := by
    exact sixNodeLocalFactorCoordinateInverse_apply_base
      hlam hw hsum hfixed hcoprime
  have hforward : HasFDerivAt e
      (sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace)
      (e.symm (sixNodeExplicitFactorCoordinates lam w)) := by
    rw [hinv0]
    change HasFDerivAt (sixNodeLocalFactorCoordinateMap lam w)
      (sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) 0
    exact hasFDerivAt_sixNodeLocalFactorCoordinateMap_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  change HasFDerivAt e.symm
    ((sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime).symm :
        SixNodeFactorCoordinateSpace →L[ℝ] SixNodeProbabilityTangent)
    (sixNodeExplicitFactorCoordinates lam w)
  exact e.hasFDerivAt_symm ha hforward

/-- Vary only the two affine-normal coordinates while holding the energy and
recovered quadratic at their base values. -/
def sixNodeFixedBaseNormalCoordinates
    (lam w : Fin 6 → ℝ) (u : Fin 2 → ℝ) :
    SixNodeFactorCoordinateSpace :=
  (threeStepWeightEnergy lam w,
    sixNodeExplicitRecoveredQuadraticCoefficients lam w, u)

/-- Linear inclusion of the two affine-normal coefficients into the full
five-dimensional factor-coordinate space. -/
def sixNodeFactorNormalCoordinateLinear :
    (Fin 2 → ℝ) →ₗ[ℝ] SixNodeFactorCoordinateSpace where
  toFun u := (0, 0, u)
  map_add' u v := by
    ext <;> simp
  map_smul' a u := by
    ext <;> simp

/-- The same inclusion as a continuous linear map. -/
noncomputable def sixNodeFactorNormalCoordinateInclusion :
    (Fin 2 → ℝ) →L[ℝ] SixNodeFactorCoordinateSpace :=
  sixNodeFactorNormalCoordinateLinear.toContinuousLinearMap

@[simp]
theorem sixNodeFactorNormalCoordinateInclusion_apply (u : Fin 2 → ℝ) :
    sixNodeFactorNormalCoordinateInclusion u = (0, 0, u) := rfl

theorem hasFDerivAt_sixNodeFixedBaseNormalCoordinates
    (lam w : Fin 6 → ℝ) :
    HasFDerivAt (sixNodeFixedBaseNormalCoordinates lam w)
      sixNodeFactorNormalCoordinateInclusion 0 := by
  let c : SixNodeFactorCoordinateSpace :=
    (threeStepWeightEnergy lam w,
      sixNodeExplicitRecoveredQuadraticCoefficients lam w, 0)
  have hconst : HasFDerivAt (fun _ : Fin 2 → ℝ ↦ c) 0 0 :=
    hasFDerivAt_const (𝕜 := ℝ) (x := (0 : Fin 2 → ℝ)) c
  have hlinear : HasFDerivAt
      sixNodeFactorNormalCoordinateInclusion
      sixNodeFactorNormalCoordinateInclusion 0 :=
    sixNodeFactorNormalCoordinateInclusion.hasFDerivAt
  have hsum := hconst.add hlinear
  change HasFDerivAt
    (fun u : Fin 2 → ℝ ↦
      (threeStepWeightEnergy lam w,
        sixNodeExplicitRecoveredQuadraticCoefficients lam w, u))
      sixNodeFactorNormalCoordinateInclusion 0
  convert hsum using 1 <;> ext <;> simp [c]

theorem continuous_sixNodeFixedBaseNormalCoordinates
    (lam w : Fin 6 → ℝ) :
    Continuous (sixNodeFixedBaseNormalCoordinates lam w) := by
  exact continuous_const.prodMk (continuous_const.prodMk continuous_id)

/-- At a fixed sheet the normal fibre passes through the actual base
coordinates because the explicit affine normal vanishes. -/
@[simp]
theorem sixNodeFixedBaseNormalCoordinates_zero_of_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeFixedBaseNormalCoordinates lam w 0 =
      sixNodeExplicitFactorCoordinates lam w := by
  obtain ⟨_henergy, _hquadratic, hnormal⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  have hcoeff : sixNodeExplicitFactorNormalCoefficients lam w = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormal]
  simp [sixNodeFixedBaseNormalCoordinates,
    sixNodeExplicitFactorCoordinates, hcoeff]

/-- The actual tangent vector with prescribed small affine-normal
coordinates and frozen base `(H,K)`. -/
noncomputable def sixNodeLocalNormalTangent_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Fin 2 → ℝ) : SixNodeProbabilityTangent :=
  sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime
      (sixNodeFixedBaseNormalCoordinates lam w u)

@[simp]
theorem sixNodeLocalNormalTangent_zero_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeLocalNormalTangent_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime 0 = 0 := by
  simp [sixNodeLocalNormalTangent_of_cleanFixedSheet,
    sixNodeFixedBaseNormalCoordinates_zero_of_fixedSheet hlam hw hfixed]

/-- Differential of the local normal fibre: lift the two prescribed normal
coefficients through the inverse factor-coordinate differential. -/
theorem hasFDerivAt_sixNodeLocalNormalTangent_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    HasFDerivAt
      (sixNodeLocalNormalTangent_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime)
      ((sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
          hlam hw hsum hfixed hcoprime).symm.toContinuousLinearMap.comp
        sixNodeFactorNormalCoordinateInclusion) 0 := by
  have hinv :=
    hasFDerivAt_sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  have hfiber := hasFDerivAt_sixNodeFixedBaseNormalCoordinates lam w
  have hbase : sixNodeFixedBaseNormalCoordinates lam w 0 =
      sixNodeExplicitFactorCoordinates lam w :=
    sixNodeFixedBaseNormalCoordinates_zero_of_fixedSheet hlam hw hfixed
  have hinv' : HasFDerivAt
      (sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime)
      ((sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime).symm :
          SixNodeFactorCoordinateSpace →L[ℝ] SixNodeProbabilityTangent)
      (sixNodeFixedBaseNormalCoordinates lam w 0) := by
    rw [hbase]
    exact hinv
  change HasFDerivAt
    (fun u : Fin 2 → ℝ ↦
      sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime
          (sixNodeFixedBaseNormalCoordinates lam w u))
    ((sixNodeLocalFactorCoordinateLinearEquiv_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime).symm.toContinuousLinearMap.comp
      sixNodeFactorNormalCoordinateInclusion) 0
  exact hinv'.comp 0 hfiber

/-- A whole neighbourhood of zero normal coordinates lies in the target of
the local factor chart. -/
theorem eventually_sixNodeFixedBaseNormalCoordinates_mem_target
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ u : Fin 2 → ℝ in nhds 0,
      sixNodeFixedBaseNormalCoordinates lam w u ∈
        (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
          hlam hw hsum hfixed hcoprime).target := by
  have hbase :=
    sixNodeExplicitFactorCoordinates_mem_localFactorChart_target
      hlam hw hsum hfixed hcoprime
  have hbase' : sixNodeFixedBaseNormalCoordinates lam w 0 ∈
      (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime).target := by
    rw [sixNodeFixedBaseNormalCoordinates_zero_of_fixedSheet hlam hw hfixed]
    exact hbase
  exact ((sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime).open_target.eventually_mem hbase').filter_mono
      (continuous_sixNodeFixedBaseNormalCoordinates lam w).continuousAt

/-- On that neighbourhood, the constructed tangent has exactly the
prescribed `(H,K,U)` coordinates. -/
theorem eventually_sixNodeLocalNormalTangent_coordinates
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ u : Fin 2 → ℝ in nhds 0,
      sixNodeLocalFactorCoordinateMap lam w
          (sixNodeLocalNormalTangent_of_cleanFixedSheet
            hlam hw hsum hfixed hcoprime u) =
        sixNodeFixedBaseNormalCoordinates lam w u := by
  filter_upwards
    [eventually_sixNodeFixedBaseNormalCoordinates_mem_target
      hlam hw hsum hfixed hcoprime] with u hu
  exact sixNodeLocalFactorCoordinateInverse_right_inv
    hlam hw hsum hfixed hcoprime hu

end

end ProofProject
