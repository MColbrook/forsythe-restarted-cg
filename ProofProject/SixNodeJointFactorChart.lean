module

public import ProofProject.SixNodeMovingSheetUniformOverlap
public import Mathlib.Topology.Compactness.Compact

@[expose] public section


/-!
# A joint chart for a moving six-node fixed-sheet base

The pointwise factor charts produced by the inverse-function theorem contain
an avoidable parameter-dependent `Classical.choose`. Here the base weight is
kept as an variable and we apply the ordinary inverse-function theorem
to one map on the product of the base-weight space and the probability
tangent space. Its derivative is block triangular, with the clean factor
differential on the diagonal.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology BigOperators

/-- The elementary block-triangular linear equivalence
`(b,z) ↦ (b, A b + L z)`. -/
noncomputable def blockLowerContinuousLinearEquiv
    {E Z F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (L : Z ≃L[ℝ] F) :
    (E × Z) ≃L[ℝ] (E × F) :=
  ({
    toFun := fun p ↦ (p.1, A p.1 + L p.2)
    invFun := fun q ↦ (q.1, L.symm (q.2 - A q.1))
    left_inv := by
      intro p
      ext
      · rfl
      · simp
    right_inv := by
      intro q
      ext
      · rfl
      · simp
    map_add' := by
      intro p q
      ext
      · rfl
      · simp [add_assoc, add_left_comm, add_comm]
    map_smul' := by
      intro c p
      ext
      · rfl
      · simp [smul_add]
  } : (E × Z) ≃ₗ[ℝ] (E × F)).toContinuousLinearEquiv

@[simp]
theorem blockLowerContinuousLinearEquiv_apply
    {E Z F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (L : Z ≃L[ℝ] F) (p : E × Z) :
    blockLowerContinuousLinearEquiv A L p =
      (p.1, A p.1 + L p.2) := rfl

@[simp]
theorem blockLowerContinuousLinearEquiv_symm_apply
    {E Z F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (L : Z ≃L[ℝ] F) (q : E × F) :
    (blockLowerContinuousLinearEquiv A L).symm q =
      (q.1, L.symm (q.2 - A q.1)) := rfl

/-- One parameter-free map simultaneously records a base weight and the
factor coordinates of its tangent displacement. -/
def sixNodeJointFactorCoordinateMap
    (lam : Fin 6 → ℝ) :
    ((Fin 6 → ℝ) × SixNodeProbabilityTangent) →
      ((Fin 6 → ℝ) × SixNodeFactorCoordinateSpace) :=
  fun p ↦ (p.1, sixNodeExplicitFactorCoordinates lam
    (sixNodeTangentWeight p.1 p.2))

@[simp]
theorem sixNodeJointFactorCoordinateMap_base_zero
    (lam baseWeight : Fin 6 → ℝ) :
    sixNodeJointFactorCoordinateMap lam (baseWeight, 0) =
      (baseWeight, sixNodeExplicitFactorCoordinates lam baseWeight) := by
  simp [sixNodeJointFactorCoordinateMap]

/-- The derivative of `(base,z) ↦ base + z` in the ambient weight space. -/
def sixNodeJointWeightFDeriv :
    ((Fin 6 → ℝ) × SixNodeProbabilityTangent) →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) SixNodeProbabilityTangent +
    (LinearMap.ker sixNodeWeightSumLinear).subtypeL.comp
      (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ)
        SixNodeProbabilityTangent)

@[simp]
theorem sixNodeJointWeightFDeriv_apply
    (p : (Fin 6 → ℝ) × SixNodeProbabilityTangent) :
    sixNodeJointWeightFDeriv p = p.1 + p.2.1 := by
  rfl

/-- The exact block derivative of the joint map at the zero tangent over a
positive clean fixed-sheet base. -/
theorem hasFDerivAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight))) :
    HasFDerivAt (sixNodeJointFactorCoordinateMap lam)
      (blockLowerContinuousLinearEquiv
        (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight)
        (sixNodeActualFactorCoordinateContinuousLinearEquiv
          hlam hbasePos hbaseSum hbaseFixed hbaseCoprime) :
        ((Fin 6 → ℝ) × SixNodeProbabilityTangent) →L[ℝ]
          ((Fin 6 → ℝ) × SixNodeFactorCoordinateSpace))
      (baseWeight, 0) := by
  have heval : ∀ i, threeStepWeightEval lam baseWeight (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hbasePos hbaseFixed
  have hweight : HasFDerivAt
      (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
        sixNodeTangentWeight p.1 p.2)
      sixNodeJointWeightFDeriv (baseWeight, 0) := by
    change HasFDerivAt
      (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
        p.1 + p.2.1)
      sixNodeJointWeightFDeriv (baseWeight, 0)
    have hfst : HasFDerivAt
        (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦ p.1)
        (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ)
          SixNodeProbabilityTangent) (baseWeight, 0) :=
      (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ)
        SixNodeProbabilityTangent).hasFDerivAt
    have hsnd : HasFDerivAt
        (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦ p.2)
        (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ)
          SixNodeProbabilityTangent) (baseWeight, 0) :=
      (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ)
        SixNodeProbabilityTangent).hasFDerivAt
    have hsub :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.hasFDerivAt.comp
        (baseWeight, 0) hsnd
    exact hfst.add hsub
  have hcoord :=
    hasFDerivAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hbasePos heval
  have hcoord' : HasFDerivAt
      (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
        sixNodeExplicitFactorCoordinates lam
          (sixNodeTangentWeight p.1 p.2))
      ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight).comp
        sixNodeJointWeightFDeriv) (baseWeight, 0) := by
    have hcoordAt : HasFDerivAt
        (sixNodeExplicitFactorCoordinates lam)
        (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight)
        (sixNodeTangentWeight (baseWeight, 0).1 (baseWeight, 0).2) := by
      simpa [sixNodeTangentWeight] using hcoord
    change HasFDerivAt
      ((sixNodeExplicitFactorCoordinates lam) ∘
        (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
          sixNodeTangentWeight p.1 p.2))
      ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight).comp
        sixNodeJointWeightFDeriv) (baseWeight, 0)
    exact hcoordAt.comp (baseWeight, 0) hweight
  have hfirst : HasFDerivAt
      (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦ p.1)
      (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ)
        SixNodeProbabilityTangent) (baseWeight, 0) :=
    (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ)
      SixNodeProbabilityTangent).hasFDerivAt
  have hpair := hfirst.prodMk hcoord'
  rw [show (blockLowerContinuousLinearEquiv
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight)
      (sixNodeActualFactorCoordinateContinuousLinearEquiv
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime) :
      ((Fin 6 → ℝ) × SixNodeProbabilityTangent) →L[ℝ]
        ((Fin 6 → ℝ) × SixNodeFactorCoordinateSpace)) =
      (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ)
          SixNodeProbabilityTangent).prod
        ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight).comp
          sixNodeJointWeightFDeriv) by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · change
        fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight p.1 +
            (sixNodeActualFactorCoordinateContinuousLinearEquiv
              hlam hbasePos hbaseSum hbaseFixed hbaseCoprime) p.2 =
          fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight
            (p.1 + p.2.1)
      rw [map_add]
      rfl]
  change HasFDerivAt
    (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
      (p.1, sixNodeExplicitFactorCoordinates lam
        (sixNodeTangentWeight p.1 p.2)))
    ((ContinuousLinearMap.fst ℝ (Fin 6 → ℝ)
        SixNodeProbabilityTangent).prod
      ((fderiv ℝ (sixNodeExplicitFactorCoordinates lam) baseWeight).comp
        sixNodeJointWeightFDeriv)) (baseWeight, 0)
  exact hpair

/-- Smoothness of the joint map at the zero tangent over a positive clean
fixed-sheet base. -/
theorem contDiffAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight)) :
    ContDiffAt ℝ ⊤ (sixNodeJointFactorCoordinateMap lam)
      (baseWeight, 0) := by
  have heval : ∀ i, threeStepWeightEval lam baseWeight (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hbasePos hbaseFixed
  have hcoord :=
    contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hbasePos heval
  have hweight : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
        sixNodeTangentWeight p.1 p.2) (baseWeight, 0) := by
    change ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
        p.1 + p.2.1) (baseWeight, 0)
    have hsub : ContDiffAt ℝ ⊤
        (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
          (p.2.1 : Fin 6 → ℝ)) (baseWeight, 0) :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt.comp
        (baseWeight, 0) contDiffAt_snd
    exact contDiffAt_fst.add hsub
  have hcoordAt : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam)
      (sixNodeTangentWeight (baseWeight, 0).1 (baseWeight, 0).2) := by
    simpa [sixNodeTangentWeight] using hcoord
  have hsecond := hcoordAt.comp (baseWeight, 0) hweight
  change ContDiffAt ℝ ⊤
    (fun p : (Fin 6 → ℝ) × SixNodeProbabilityTangent ↦
      (p.1, sixNodeExplicitFactorCoordinates lam
        (sixNodeTangentWeight p.1 p.2))) (baseWeight, 0)
  exact contDiffAt_fst.prodMk hsecond

/-- A single ordinary inverse-function chart on the product of the moving
base-weight space and the probability tangent space. -/
noncomputable def sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight))) :
    OpenPartialHomeomorph
      ((Fin 6 → ℝ) × SixNodeProbabilityTangent)
      ((Fin 6 → ℝ) × SixNodeFactorCoordinateSpace) := by
  let hdiff :=
    contDiffAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
      hlam hbasePos hbaseFixed
  let hderiv :=
    hasFDerivAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
  exact hdiff.toOpenPartialHomeomorph
    (sixNodeJointFactorCoordinateMap lam) hderiv (by simp)

/-- The clean base paired with the zero tangent belongs to the source of the
joint chart. -/
theorem sixNodeJointFactorCoordinateHomeomorph_base_zero_mem_source
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight))) :
    (baseWeight, (0 : SixNodeProbabilityTangent)) ∈
      (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).source := by
  let hdiff :=
    contDiffAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
      hlam hbasePos hbaseFixed
  let hderiv :=
    hasFDerivAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

/-- The forward map of the joint partial homeomorphism is the explicit joint
factor-coordinate map everywhere. -/
theorem sixNodeJointFactorCoordinateHomeomorph_coe
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight))) :
    ((sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime) :
      ((Fin 6 → ℝ) × SixNodeProbabilityTangent) →
        ((Fin 6 → ℝ) × SixNodeFactorCoordinateSpace)) =
      sixNodeJointFactorCoordinateMap lam := by
  let hdiff :=
    contDiffAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
      hlam hbasePos hbaseFixed
  let hderiv :=
    hasFDerivAt_sixNodeJointFactorCoordinateMap_of_cleanFixedSheet
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
  exact hdiff.toOpenPartialHomeomorph_coe hderiv (by simp)

/-- Exact joint inverse identity on the source.  Unlike the pointwise moving
charts, this inverse was selected only once. -/
theorem sixNodeJointFactorCoordinateHomeomorph_left_inv
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight)))
    {p : (Fin 6 → ℝ) × SixNodeProbabilityTangent}
    (hp : p ∈ (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).source) :
    (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).symm
        (sixNodeJointFactorCoordinateMap lam p) = p := by
  rw [← sixNodeJointFactorCoordinateHomeomorph_coe
    hlam hbasePos hbaseSum hbaseFixed hbaseCoprime]
  exact (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).left_inv hp

/-- Any moving base/tangent pair tending to the clean zero section eventually
belongs to this one joint source. -/
theorem eventually_mem_sixNodeJointFactorCoordinateHomeomorph_source
    {X : Type*} [TopologicalSpace X] {l : Filter X}
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight)))
    {b : X → (Fin 6 → ℝ)} {z : X → SixNodeProbabilityTangent}
    (hb : Tendsto b l (nhds baseWeight)) (hz : Tendsto z l (nhds 0)) :
    ∀ᶠ x in l, (b x, z x) ∈
      (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).source := by
  let e := sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
  have hzero : (baseWeight, (0 : SixNodeProbabilityTangent)) ∈ e.source :=
    sixNodeJointFactorCoordinateHomeomorph_base_zero_mem_source
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
  exact (hb.prodMk_nhds hz).eventually (e.open_source.mem_nhds hzero)

/-- Reconstruct a weight using the single joint inverse. -/
noncomputable def sixNodeJointCoordinateWeight
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight)))
    (movingBase : Fin 6 → ℝ) (x : SixNodeFactorCoordinateSpace) :
    Fin 6 → ℝ :=
  let p := (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).symm (movingBase, x)
  sixNodeTangentWeight movingBase p.2

/-- On the source of the joint chart, its reconstruction is exactly the
given normalized weight having the displayed coordinates. -/
theorem sixNodeJointCoordinateWeight_eq_of_source
    {lam cleanBase movingBase v : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hcleanPos : ∀ i, 0 < cleanBase i)
    (hcleanSum : ∑ i : Fin 6, cleanBase i = 1)
    (hcleanFixed : sixNodeCanonicalCubic lam cleanBase *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam cleanBase) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam cleanBase))
    (hcleanCoprime : IsCoprime (sixNodeCanonicalCubic lam cleanBase)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam cleanBase)))
    (hvSum : ∑ i : Fin 6, v i = 1)
    (hmovingSum : ∑ i : Fin 6, movingBase i = 1)
    (x : SixNodeFactorCoordinateSpace)
    (hvCoordinates : sixNodeExplicitFactorCoordinates lam v = x)
    (hsource : (movingBase, sixNodeProbabilityTangentBetween
        v movingBase hvSum hmovingSum) ∈
      (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime).source) :
    sixNodeJointCoordinateWeight
      hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime movingBase x = v := by
  let z := sixNodeProbabilityTangentBetween
    v movingBase hvSum hmovingSum
  have hmap : sixNodeJointFactorCoordinateMap lam (movingBase, z) =
      (movingBase, x) := by
    apply Prod.ext
    · rfl
    · change sixNodeExplicitFactorCoordinates lam
          (sixNodeTangentWeight movingBase z) = x
      rw [sixNodeTangentWeight_probabilityTangentBetween
        v movingBase hvSum hmovingSum]
      exact hvCoordinates
  have hinv := sixNodeJointFactorCoordinateHomeomorph_left_inv
    hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime hsource
  rw [hmap] at hinv
  have hinv2 :
      ((sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime).symm
          (movingBase, x)).2 = z := by
    exact congrArg Prod.snd hinv
  change sixNodeTangentWeight movingBase
      ((sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime).symm
          (movingBase, x)).2 = v
  rw [hinv2]
  exact sixNodeTangentWeight_probabilityTangentBetween
    v movingBase hvSum hmovingSum

/-- The actual recentered base/tangent path constructed in the original
clean chart eventually lies of the single joint chart. -/
theorem eventually_sixNodeRecenteredPair_mem_jointFactorChart_source
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      (sixNodeActualCoordinateWeight
          hlam hw hsum hfixed hcoprime
            (sixNodeFactorCoordinateFixedBase x),
        sixNodeRecenteredBetweenTangent
          hlam hw hsum hfixed hcoprime x) ∈
      (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime).source := by
  exact eventually_mem_sixNodeJointFactorCoordinateHomeomorph_source
    hlam hw hsum hfixed hcoprime
      (tendsto_sixNodeActualCoordinateFixedBase_weight
        hlam hw hsum hfixed hcoprime)
      (tendsto_sixNodeRecenteredBetweenTangent
        hlam hw hsum hfixed hcoprime)

/-- Consequently the single joint inverse reconstructs the original-chart
weight at every sufficiently nearby coordinate, while its first input is
the moving fixed-sheet recentering.  No source graph for a family of chosen
fibrewise charts occurs in this statement. -/
theorem eventually_sixNodeJointCoordinateWeight_recenter_eq
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      sixNodeJointCoordinateWeight
          hlam hw hsum hfixed hcoprime
          (sixNodeActualCoordinateWeight
            hlam hw hsum hfixed hcoprime
              (sixNodeFactorCoordinateFixedBase x)) x =
        sixNodeActualCoordinateWeight
          hlam hw hsum hfixed hcoprime x := by
  have hsource :=
    eventually_sixNodeRecenteredPair_mem_jointFactorChart_source
      hlam hw hsum hfixed hcoprime
  have hcoordinates :=
    eventually_sixNodeActualCoordinate_recenter_data
      hlam hw hsum hfixed hcoprime
  filter_upwards [hsource, hcoordinates] with x hxsource hxdata
  dsimp only at hxdata ⊢
  exact sixNodeJointCoordinateWeight_eq_of_source
    hlam hw hsum hfixed hcoprime
      (sum_sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime x)
      (sum_sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeFactorCoordinateFixedBase x))
      x hxdata.1 hxsource

/-- Joint-chart version of the root-value recentering identity.  The moving
base need only be normalized; its clean-sheet hypotheses are unnecessary for
the reconstruction itself because the inverse theorem was applied once at
`cleanBase`. -/
theorem sixNodeJointCoordinateWeight_rootValue_recenter_eq_of_source
    {lam cleanBase movingBase v : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hcleanPos : ∀ i, 0 < cleanBase i)
    (hcleanSum : ∑ i : Fin 6, cleanBase i = 1)
    (hcleanFixed : sixNodeCanonicalCubic lam cleanBase *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam cleanBase) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam cleanBase))
    (hcleanCoprime : IsCoprime (sixNodeCanonicalCubic lam cleanBase)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam cleanBase)))
    (hvSum : ∑ i : Fin 6, v i = 1)
    (hmovingSum : ∑ i : Fin 6, movingBase i = 1)
    (x : SixNodeFactorCoordinateSpace)
    (hvCoordinates : sixNodeExplicitFactorCoordinates lam v = x)
    (hmovingCoordinates : sixNodeExplicitFactorCoordinates lam movingBase =
      sixNodeFactorCoordinateFixedBase x)
    {rho sigma : ℝ} (hrs : rho < sigma)
    (hsource : (movingBase, sixNodeProbabilityTangentBetween
        v movingBase hvSum hmovingSum) ∈
      (sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime).source) :
    let U := sixNodeFactorCoordinateNormal x
    sixNodeJointCoordinateWeight
      hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime movingBase
        (sixNodeRootValueNormalFibre lam movingBase rho sigma
          ![U.eval rho, U.eval sigma]) = v := by
  dsimp only
  rw [sixNodeRootValueNormalFibre_recenter_coordinates
    lam movingBase x hrs hmovingCoordinates]
  exact sixNodeJointCoordinateWeight_eq_of_source
    hlam hcleanPos hcleanSum hcleanFixed hcleanCoprime
      hvSum hmovingSum x hvCoordinates hsource

/-- The joint product chart centered at a bundled clean fixed-sheet weight. -/
noncomputable def sixNodeCleanFixedSheetJointFactorChart
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (b : SixNodeCleanFixedSheetWeight lam) :
    OpenPartialHomeomorph
      ((Fin 6 → ℝ) × SixNodeProbabilityTangent)
      ((Fin 6 → ℝ) × SixNodeFactorCoordinateSpace) :=
  sixNodeJointFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam b.property.1 b.property.2.1 b.property.2.2.1 b.property.2.2.2

/-- Every compact family of clean bases admits a common tangent radius with
the following stronger finite-cover property: for each base in the family,
one of finitely many ordinary joint charts contains that base paired with
the *entire* common tangent ball.  The chart center may depend on the base,
but not on the tangent in the ball. -/
theorem exists_uniform_sixNodeJointFactorChart_source_radius_of_compact
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {K : Set (SixNodeCleanFixedSheetWeight lam)} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b ∈ K, ∃ c ∈ K, ∀ z : SixNodeProbabilityTangent,
        ‖z‖ < ε →
          ((b : Fin 6 → ℝ), z) ∈
            (sixNodeCleanFixedSheetJointFactorChart hlam c).source := by
  classical
  have hbox : ∀ b : K, ∃ U : Set (Fin 6 → ℝ),
      ∃ V : Set SixNodeProbabilityTangent,
        IsOpen U ∧ (b.1.1 : Fin 6 → ℝ) ∈ U ∧
        IsOpen V ∧ (0 : SixNodeProbabilityTangent) ∈ V ∧
        U ×ˢ V ⊆ (sixNodeCleanFixedSheetJointFactorChart
          hlam b.1).source := by
    intro b
    let e := sixNodeCleanFixedSheetJointFactorChart hlam b.1
    have hzero : ((b.1.1 : Fin 6 → ℝ),
        (0 : SixNodeProbabilityTangent)) ∈ e.source :=
      sixNodeJointFactorCoordinateHomeomorph_base_zero_mem_source
        hlam b.1.property.1 b.1.property.2.1
          b.1.property.2.2.1 b.1.property.2.2.2
    exact mem_nhds_prod_iff'.mp (e.open_source.mem_nhds hzero)
  choose U V hUopen hbU hVopen hzeroV hUV using hbox
  let Kval : Set (Fin 6 → ℝ) :=
    ((↑) : SixNodeCleanFixedSheetWeight lam → (Fin 6 → ℝ)) '' K
  have hKval : IsCompact Kval := by
    exact hK.image continuous_subtype_val
  have hcover : Kval ⊆ ⋃ b : K, U b := by
    rintro y ⟨b, hb, rfl⟩
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hbU ⟨b, hb⟩⟩
  obtain ⟨t, ht⟩ := hKval.elim_finite_subcover U hUopen hcover
  let Vcommon : Set SixNodeProbabilityTangent := ⋂ c ∈ t, V c
  have hVcommon : Vcommon ∈ nhds (0 : SixNodeProbabilityTangent) := by
    dsimp only [Vcommon]
    rw [Filter.biInter_finset_mem]
    intro c hc
    exact (hVopen c).mem_nhds (hzeroV c)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hVcommon
  refine ⟨ε, hε, ?_⟩
  intro b hb
  have hbval : (b : Fin 6 → ℝ) ∈ Kval := ⟨b, hb, rfl⟩
  obtain ⟨c, hct, hbcU⟩ := mem_iUnion₂.mp (ht hbval)
  refine ⟨c.1, c.2, ?_⟩
  intro z hz
  have hzball : z ∈ Metric.ball (0 : SixNodeProbabilityTangent) ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hzcommon : z ∈ Vcommon := hball hzball
  have hzV : z ∈ V c := by
    have hcAll : z ∈ ⋂ (_ : c ∈ t), V c := by
      exact mem_iInter.mp (show z ∈ ⋂ c ∈ t, V c by
        simpa only [Vcommon] using hzcommon) c
    exact mem_iInter.mp hcAll hct
  exact hUV c ⟨hbcU, hzV⟩

/-- Compact-interior uniform injectivity of the moving factor-coordinate
fibres.  This is the quantitative overlap conclusion needed for uniqueness:
all bases in a compact clean family share one tangent ball on which the
explicit factor coordinates are injective. -/
theorem exists_uniform_sixNodeExplicitFactorTangentChart_injOn_of_compact
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {K : Set (SixNodeCleanFixedSheetWeight lam)} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ K,
      Set.InjOn (sixNodeExplicitFactorTangentChart lam (b : Fin 6 → ℝ))
        (Metric.ball (0 : SixNodeProbabilityTangent) ε) := by
  obtain ⟨ε, hε, hsource⟩ :=
    exists_uniform_sixNodeJointFactorChart_source_radius_of_compact hlam hK
  refine ⟨ε, hε, ?_⟩
  intro b hb
  obtain ⟨c, hcK, hc⟩ := hsource b hb
  intro z₁ hz₁ z₂ hz₂ heq
  have hz₁norm : ‖z₁‖ < ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz₁
  have hz₂norm : ‖z₂‖ < ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz₂
  have hz₁source := hc z₁ hz₁norm
  have hz₂source := hc z₂ hz₂norm
  let e := sixNodeCleanFixedSheetJointFactorChart hlam c
  have hforward : e ((b : Fin 6 → ℝ), z₁) =
      e ((b : Fin 6 → ℝ), z₂) := by
    change sixNodeJointFactorCoordinateMap lam
        ((b : Fin 6 → ℝ), z₁) =
      sixNodeJointFactorCoordinateMap lam
        ((b : Fin 6 → ℝ), z₂)
    apply Prod.ext
    · rfl
    · exact heq
  have hpairs := e.injOn hz₁source hz₂source hforward
  exact congrArg Prod.snd hpairs

/-- Equivalent compact-overlap form: on one common tangent ball, every
moving clean base is reconstructed exactly by one chart from the finite
joint cover. -/
theorem exists_uniform_sixNodeJointFactorChart_leftInverse_of_compact
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {K : Set (SixNodeCleanFixedSheetWeight lam)} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b ∈ K, ∃ c ∈ K, ∀ z : SixNodeProbabilityTangent,
        ‖z‖ < ε →
          (sixNodeCleanFixedSheetJointFactorChart hlam c).symm
              (sixNodeJointFactorCoordinateMap lam
                ((b : Fin 6 → ℝ), z)) =
            ((b : Fin 6 → ℝ), z) := by
  obtain ⟨ε, hε, hsource⟩ :=
    exists_uniform_sixNodeJointFactorChart_source_radius_of_compact hlam hK
  refine ⟨ε, hε, ?_⟩
  intro b hb
  obtain ⟨c, hcK, hc⟩ := hsource b hb
  refine ⟨c, hcK, ?_⟩
  intro z hz
  let e := sixNodeCleanFixedSheetJointFactorChart hlam c
  have hzsource : ((b : Fin 6 → ℝ), z) ∈ e.source := hc z hz
  change e.symm
      (sixNodeJointFactorCoordinateMap lam ((b : Fin 6 → ℝ), z)) =
    ((b : Fin 6 → ℝ), z)
  rw [← sixNodeJointFactorCoordinateHomeomorph_coe
    hlam c.property.1 c.property.2.1 c.property.2.2.1 c.property.2.2.2]
  exact e.left_inv hzsource

end

end ProofProject
