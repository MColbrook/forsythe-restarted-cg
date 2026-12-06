module

public import ProofProject.SixNodeActualCurvatureBilinear
public import ProofProject.SixNodeLocalFactorChart
public import ProofProject.TwoVariableTaylorBarrier

@[expose] public section


/-!
# Actual six-node normal return in root-value coordinates

This module changes the affine normal coordinate from its two polynomial
coefficients to its evaluations at the two labelled second-kind roots.  It
also records the smoothness and first derivative needed by the two-variable
Taylor barrier.  The remaining second-derivative input is exactly the pair
of curvature evaluations.
-/

namespace ProofProject

noncomputable section

/-- Inclusion of root-value coordinates into the pure-normal factor
coordinate directions. -/
noncomputable def sixNodeRootValueCoordinateDirection
    (rho sigma : ℝ) :
    (Fin 2 → ℝ) →L[ℝ] SixNodeFactorCoordinateSpace :=
  sixNodeFactorNormalCoordinateInclusion.comp
    (sixNodeRootValuesToAffineCoefficients rho sigma)

@[simp]
theorem sixNodeRootValueCoordinateDirection_apply
    (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    sixNodeRootValueCoordinateDirection rho sigma z =
      sixNodePureNormalCoordinateDirection
        (sixNodeAffineFromRootValues rho sigma z) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · rfl

/-- The fixed `(H,K)` normal fibre, now parametrized by the two root
evaluations of `U`. -/
noncomputable def sixNodeRootValueNormalFibre
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    SixNodeFactorCoordinateSpace :=
  sixNodeExplicitFactorCoordinates lam w +
    sixNodeRootValueCoordinateDirection rho sigma z

@[simp]
theorem sixNodeRootValueNormalFibre_zero
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) :
    sixNodeRootValueNormalFibre lam w rho sigma 0 =
      sixNodeExplicitFactorCoordinates lam w := by
  simp [sixNodeRootValueNormalFibre]

theorem hasFDerivAt_sixNodeRootValueNormalFibre
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) :
    HasFDerivAt (sixNodeRootValueNormalFibre lam w rho sigma)
      (sixNodeRootValueCoordinateDirection rho sigma) 0 := by
  have hconst : HasFDerivAt
      (fun _ : Fin 2 → ℝ ↦ sixNodeExplicitFactorCoordinates lam w)
      (0 : (Fin 2 → ℝ) →L[ℝ] SixNodeFactorCoordinateSpace) 0 :=
    hasFDerivAt_const _ _
  have hlinear : HasFDerivAt
      (sixNodeRootValueCoordinateDirection rho sigma)
      (sixNodeRootValueCoordinateDirection rho sigma) 0 :=
    (sixNodeRootValueCoordinateDirection rho sigma).hasFDerivAt
  have h := hconst.add hlinear
  have hfun :
      (fun z : Fin 2 → ℝ ↦ sixNodeExplicitFactorCoordinates lam w) +
          (sixNodeRootValueCoordinateDirection rho sigma :
            (Fin 2 → ℝ) → SixNodeFactorCoordinateSpace) =
        sixNodeRootValueNormalFibre lam w rho sigma := by
    funext z
    rfl
  rw [← hfun]
  simpa using h

/-- Evaluation of an affine coefficient vector at `t`. -/
def sixNodeAffineCoefficientEvalLinear
    (t : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun u := u 1 * t + u 0
  map_add' u v := by simp; ring
  map_smul' a u := by simp; ring

noncomputable def sixNodeAffineCoefficientEval
    (t : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (sixNodeAffineCoefficientEvalLinear t).toContinuousLinearMap

@[simp]
theorem sixNodeAffineCoefficientEval_apply
    (t : ℝ) (u : Fin 2 → ℝ) :
    sixNodeAffineCoefficientEval t u = u 1 * t + u 0 := rfl

/-- Coordinate evaluation as a continuous linear functional. -/
def sixNodeRootValueProjectionLinear
    (j : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun z := z j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def sixNodeRootValueProjection
    (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (sixNodeRootValueProjectionLinear j).toContinuousLinearMap

@[simp]
theorem sixNodeRootValueProjection_apply
    (j : Fin 2) (z : Fin 2 → ℝ) :
    sixNodeRootValueProjection j z = z j := rfl

/-- Returned lower-root normal on the fixed `(H,K)` fibre. -/
noncomputable def sixNodeActualLowerRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  z 0 + sixNodeAffineCoefficientEval rho
    (sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime
      (sixNodeRootValueNormalFibre lam w rho sigma z))

/-- Returned upper-root normal on the same fibre. -/
noncomputable def sixNodeActualUpperRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  z 1 + sixNodeAffineCoefficientEval sigma
    (sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime
      (sixNodeRootValueNormalFibre lam w rho sigma z))

@[simp]
theorem sixNodeActualLowerRootNormalReturn_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma 0 = 0 := by
  simp [sixNodeActualLowerRootNormalReturn]

@[simp]
theorem sixNodeActualUpperRootNormalReturn_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma 0 = 0 := by
  simp [sixNodeActualUpperRootNormalReturn]

theorem contDiffAt_sixNodeActualLowerRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  have hfibre : ContDiffAt ℝ ⊤
      (sixNodeRootValueNormalFibre lam w rho sigma) 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : Fin 2 → ℝ ↦ sixNodeExplicitFactorCoordinates lam w) 0 :=
      contDiffAt_const
    have hlinear : ContDiffAt ℝ ⊤
        (sixNodeRootValueCoordinateDirection rho sigma) 0 :=
      (sixNodeRootValueCoordinateDirection rho sigma).contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : Fin 2 → ℝ ↦ sixNodeExplicitFactorCoordinates lam w +
        sixNodeRootValueCoordinateDirection rho sigma z) 0
    exact hconst.add hlinear
  have hinc : ContDiffAt ℝ ⊤
      (fun z ↦ sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma z)) 0 := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeActualFactorNormalIncrement
          hlam hw hsum hfixed hcoprime)
        (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
      simpa using contDiffAt_sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime
    exact houter.comp 0 hfibre
  have heval := (sixNodeAffineCoefficientEval rho).contDiff.contDiffAt.comp 0 hinc
  have hproj : ContDiffAt ℝ ⊤
      (sixNodeRootValueProjection 0) (0 : Fin 2 → ℝ) :=
    (sixNodeRootValueProjection 0).contDiff.contDiffAt
  have hreturn := hproj.add heval
  have hfun :
      (sixNodeRootValueProjection 0 : (Fin 2 → ℝ) → ℝ) +
          (sixNodeAffineCoefficientEval rho : (Fin 2 → ℝ) → ℝ) ∘
            (fun z ↦ sixNodeActualFactorNormalIncrement
              hlam hw hsum hfixed hcoprime
                (sixNodeRootValueNormalFibre lam w rho sigma z)) =
        sixNodeActualLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma := by
    funext z
    rfl
  rw [← hfun]
  exact hreturn

theorem contDiffAt_sixNodeActualUpperRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  have hfibre : ContDiffAt ℝ ⊤
      (sixNodeRootValueNormalFibre lam w rho sigma) 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : Fin 2 → ℝ ↦ sixNodeExplicitFactorCoordinates lam w) 0 :=
      contDiffAt_const
    have hlinear : ContDiffAt ℝ ⊤
        (sixNodeRootValueCoordinateDirection rho sigma) 0 :=
      (sixNodeRootValueCoordinateDirection rho sigma).contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : Fin 2 → ℝ ↦ sixNodeExplicitFactorCoordinates lam w +
        sixNodeRootValueCoordinateDirection rho sigma z) 0
    exact hconst.add hlinear
  have hinc : ContDiffAt ℝ ⊤
      (fun z ↦ sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma z)) 0 := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeActualFactorNormalIncrement
          hlam hw hsum hfixed hcoprime)
        (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
      simpa using contDiffAt_sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime
    exact houter.comp 0 hfibre
  have heval := (sixNodeAffineCoefficientEval sigma).contDiff.contDiffAt.comp 0 hinc
  have hproj : ContDiffAt ℝ ⊤
      (sixNodeRootValueProjection 1) (0 : Fin 2 → ℝ) :=
    (sixNodeRootValueProjection 1).contDiff.contDiffAt
  have hreturn := hproj.add heval
  have hfun :
      (sixNodeRootValueProjection 1 : (Fin 2 → ℝ) → ℝ) +
          (sixNodeAffineCoefficientEval sigma : (Fin 2 → ℝ) → ℝ) ∘
            (fun z ↦ sixNodeActualFactorNormalIncrement
              hlam hw hsum hfixed hcoprime
                (sixNodeRootValueNormalFibre lam w rho sigma z)) =
        sixNodeActualUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma := by
    funext z
    rfl
  rw [← hfun]
  exact hreturn

/-- A zero first derivative of the factor-normal increment becomes the
identity first derivative in lower root-value coordinates. -/
theorem sixNodeActualLowerRootNormalReturn_fderiv_eq_projection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0) :
    fderiv ℝ
      (sixNodeActualLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 =
      sixNodeRootValueProjection 0 := by
  have hFdiff := (contDiffAt_sixNodeActualFactorNormalIncrement
    hlam hw hsum hfixed hcoprime).differentiableAt (by simp)
  have hF : HasFDerivAt
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (0 : SixNodeFactorCoordinateSpace →L[ℝ] (Fin 2 → ℝ))
      (sixNodeExplicitFactorCoordinates lam w) := by
    simpa [hfirst] using hFdiff.hasFDerivAt
  have hFbase : HasFDerivAt
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (0 : SixNodeFactorCoordinateSpace →L[ℝ] (Fin 2 → ℝ))
      (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
    simpa using hF
  have hcomp := hFbase.comp 0
    (hasFDerivAt_sixNodeRootValueNormalFibre lam w rho sigma)
  have hcompZero : HasFDerivAt
      (fun z ↦ sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma z))
      (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    simpa using hcomp
  have heval := (sixNodeAffineCoefficientEval rho).hasFDerivAt.comp 0 hcompZero
  have hproj : HasFDerivAt
      (sixNodeRootValueProjection 0)
      (sixNodeRootValueProjection 0) (0 : Fin 2 → ℝ) :=
    (sixNodeRootValueProjection 0).hasFDerivAt
  have hreturn := hproj.add heval
  have hfun :
      (sixNodeRootValueProjection 0 : (Fin 2 → ℝ) → ℝ) +
          (sixNodeAffineCoefficientEval rho : (Fin 2 → ℝ) → ℝ) ∘
            (fun z ↦ sixNodeActualFactorNormalIncrement
              hlam hw hsum hfixed hcoprime
                (sixNodeRootValueNormalFibre lam w rho sigma z)) =
        sixNodeActualLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma := by
    funext z
    rfl
  rw [← hfun]
  simpa using hreturn.fderiv

/-- The analogous upper-root first derivative. -/
theorem sixNodeActualUpperRootNormalReturn_fderiv_eq_projection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0) :
    fderiv ℝ
      (sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 =
      sixNodeRootValueProjection 1 := by
  have hFdiff := (contDiffAt_sixNodeActualFactorNormalIncrement
    hlam hw hsum hfixed hcoprime).differentiableAt (by simp)
  have hF : HasFDerivAt
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (0 : SixNodeFactorCoordinateSpace →L[ℝ] (Fin 2 → ℝ))
      (sixNodeExplicitFactorCoordinates lam w) := by
    simpa [hfirst] using hFdiff.hasFDerivAt
  have hFbase : HasFDerivAt
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (0 : SixNodeFactorCoordinateSpace →L[ℝ] (Fin 2 → ℝ))
      (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
    simpa using hF
  have hcomp := hFbase.comp 0
    (hasFDerivAt_sixNodeRootValueNormalFibre lam w rho sigma)
  have hcompZero : HasFDerivAt
      (fun z ↦ sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma z))
      (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    simpa using hcomp
  have heval := (sixNodeAffineCoefficientEval sigma).hasFDerivAt.comp 0 hcompZero
  have hproj : HasFDerivAt
      (sixNodeRootValueProjection 1)
      (sixNodeRootValueProjection 1) (0 : Fin 2 → ℝ) :=
    (sixNodeRootValueProjection 1).hasFDerivAt
  have hreturn := hproj.add heval
  have hfun :
      (sixNodeRootValueProjection 1 : (Fin 2 → ℝ) → ℝ) +
          (sixNodeAffineCoefficientEval sigma : (Fin 2 → ℝ) → ℝ) ∘
            (fun z ↦ sixNodeActualFactorNormalIncrement
              hlam hw hsum hfixed hcoprime
                (sixNodeRootValueNormalFibre lam w rho sigma z)) =
        sixNodeActualUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma := by
    funext z
    rfl
  rw [← hfun]
  simpa using hreturn.fderiv

end

end ProofProject
