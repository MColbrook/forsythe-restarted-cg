module

public import ProofProject.SixNodeBoundaryLocalFactorChart
public import ProofProject.SixNodeBoundaryRootIncrementFirstJet
public import ProofProject.QuadraticRemainder

@[expose] public section


/-!
# Taylor expansion of moving-root increments at the boundary
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

/-- The actual probability-hyperplane weight reconstructed from the
root-value normal fibre of a regular boundary fixed sheet. -/
noncomputable def sixNodeBoundaryActualNormalFibreWeight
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
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Fin 6 → ℝ :=
  sixNodeProbabilityAffineChart w
    (sixNodeBoundaryLocalFactorCoordinateInverse
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      (sixNodeRootValueNormalFibre lam w rho sigma z))

@[simp]
theorem sixNodeBoundaryActualNormalFibreWeight_zero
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
    (rho sigma : ℝ) :
    sixNodeBoundaryActualNormalFibreWeight
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma 0 = w := by
  simp [sixNodeBoundaryActualNormalFibreWeight]

/-- The differential of the boundary normal-fibre reconstruction is the
inverse factor-coordinate differential applied to the prescribed two root
values. -/
theorem hasFDerivAt_sixNodeBoundaryActualNormalFibreWeight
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
    (rho sigma : ℝ) :
    HasFDerivAt
      (sixNodeBoundaryActualNormalFibreWeight
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma)
      ((LinearMap.ker sixNodeWeightSumLinear).subtypeL.comp
        (((sixNodeBoundaryLocalFactorCoordinateLinearEquiv
          hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).symm :
            SixNodeFactorCoordinateSpace →L[ℝ] SixNodeProbabilityTangent).comp
          (sixNodeRootValueCoordinateDirection rho sigma))) 0 := by
  have hinv := hasFDerivAt_sixNodeBoundaryLocalFactorCoordinateInverse
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hfibre := hasFDerivAt_sixNodeRootValueNormalFibre
    lam w rho sigma
  have hinvAt : HasFDerivAt
      (sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime)
      ((sixNodeBoundaryLocalFactorCoordinateLinearEquiv
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime).symm :
          SixNodeFactorCoordinateSpace →L[ℝ] SixNodeProbabilityTangent)
      (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
    simpa using hinv
  have hinner := hinvAt.comp 0 hfibre
  have haff : HasFDerivAt (sixNodeProbabilityAffineChart w)
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL
      (sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma 0)) := by
    simpa using hasFDerivAt_sixNodeProbabilityAffineChart w
  exact haff.comp 0 hinner

/-- Smoothness of the reconstructed boundary normal fibre. -/
theorem contDiffAt_sixNodeBoundaryActualNormalFibreWeight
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
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeBoundaryActualNormalFibreWeight
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma) 0 := by
  have hinv := contDiffAt_sixNodeBoundaryLocalFactorCoordinateInverse
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  have hfibre := contDiffAt_sixNodeRootValueNormalFibre
    lam w rho sigma
  have hinvAt : ContDiffAt ℝ ⊤
      (sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime)
      (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
    simpa using hinv
  have hinner := hinvAt.comp 0 hfibre
  have haff : ContDiffAt ℝ ⊤ (sixNodeProbabilityAffineChart w)
      (sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma 0)) := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ w) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    have hzero : sixNodeBoundaryLocalFactorCoordinateInverse
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma 0) = 0 := by
      simp
    rw [hzero]
    change ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦ w + z.1) 0
    exact hconst.add hsub
  exact haff.comp 0 hinner

/-- Both current-to-return labelled-root increments are smooth at an
arbitrary regular separated fixed-sheet weight. -/
theorem contDiffAt_sixNodeWeightRootIncrements_of_regular
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
        (fun v : Fin 6 → ℝ ↦
          sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam v)) -
            sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w ∧
      ContDiffAt ℝ ⊤
        (fun v : Fin 6 → ℝ ↦
          sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam v)) -
            sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w := by
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hreturnSmooth : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam) w :=
    contDiffAt_threeStepWeightReturn lam
      hdet henergy hdetNext henergyNext
  have hcoeff : ContDiffAt ℝ ⊤
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j
  have hcoeffReturn : ContDiffAt ℝ ⊤
      (fun v ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) w := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeExplicitRecoveredQuadraticCoefficients lam)
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hcoeff
    exact houter.comp w hreturnSmooth
  have hb0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
      rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hb1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
      -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
          (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hb0, hb1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hlower : ContDiffAt ℝ ⊤ sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    contDiffAt_sixNodeLowerRootOfCoefficients hdisc
  have hupper : ContDiffAt ℝ ⊤ sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    contDiffAt_sixNodeUpperRootOfCoefficients hdisc
  have hlowerCurrent := hlower.comp w hcoeff
  have hupperCurrent := hupper.comp w hcoeff
  have hlowerReturn : ContDiffAt ℝ ⊤
      (fun v ↦ sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v))) w := by
    have houter : ContDiffAt ℝ ⊤ sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by
      rw [hreturn]
      exact hlower
    exact houter.comp w hcoeffReturn
  have hupperReturn : ContDiffAt ℝ ⊤
      (fun v ↦ sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v))) w := by
    have houter : ContDiffAt ℝ ⊤ sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by
      rw [hreturn]
      exact hupper
    exact houter.comp w hcoeffReturn
  exact ⟨hlowerReturn.sub hlowerCurrent,
    hupperReturn.sub hupperCurrent⟩

/-- The boundary reconstruction really assigns the requested affine-normal
values at the two separated roots to first order. -/
theorem fderiv_sixNodeBoundaryActualNormalFibreWeight_factorNormal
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
    {rho sigma : ℝ} (hrs : rho < sigma) (e : Fin 2 → ℝ) :
    sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w
        ((fderiv ℝ
          (sixNodeBoundaryActualNormalFibreWeight
            hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
            rho sigma) 0) e) =
      sixNodeAffineFromRootValues rho sigma e := by
  let E := sixNodeBoundaryLocalFactorCoordinateLinearEquiv
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  let R := sixNodeRootValueCoordinateDirection rho sigma
  let z : SixNodeProbabilityTangent := E.symm (R e)
  have hweight :
      (fderiv ℝ
        (sixNodeBoundaryActualNormalFibreWeight
          hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          rho sigma) 0) e = z.1 := by
    rw [(hasFDerivAt_sixNodeBoundaryActualNormalFibreWeight
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma).fderiv]
    rfl
  rw [hweight]
  have hE : E z = R e := E.apply_symm_apply (R e)
  have hE' : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z =
      R e := by
    rw [← sixNodeBoundaryLocalFactorCoordinateLinearEquiv_coe
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime]
    exact hE
  change (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 =
    R e at hE'
  rw [sixNodeExplicitFactorCoordinates_fderiv_apply_eq_of_regular
    hlam hdet henergy hdetNext henergyNext] at hE'
  have hcoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z.1 =
      (sixNodeAffineFromRootValues rho sigma e).coeff (j : ℕ) := by
    have hj := congrArg (fun c : SixNodeFactorCoordinateSpace ↦ c.2.2 j) hE'
    simpa [R, sixNodeRootValueCoordinateDirection_apply,
      sixNodePureNormalCoordinateDirection] using hj
  change sixNodeAffinePolynomialOfCoefficients
      (fun j : Fin 2 ↦
        (fderiv ℝ (fun v ↦
          (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z.1) =
    sixNodeAffineFromRootValues rho sigma e
  have hcoeffFun :
      (fun j : Fin 2 ↦
        (fderiv ℝ (fun v ↦
          (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z.1) =
      fun j : Fin 2 ↦
        (sixNodeAffineFromRootValues rho sigma e).coeff (j : ℕ) := by
    funext j
    exact hcoeff j
  rw [hcoeffFun]
  apply Polynomial.funext
  intro t
  rw [sixNodeAffinePolynomialOfCoefficients_eval]
  exact (affinePolynomial_eval_eq_coefficients
    (sixNodeAffineFromRootValues_natDegree_le_one rho sigma e) t).symm

/-- Lower labelled current-to-return root increment on the boundary
root-normal fibre. -/
noncomputable def sixNodeBoundaryActualLowerRootIncrement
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
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  let v := sixNodeBoundaryActualNormalFibreWeight
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma z
  sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) -
    sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam v)

/-- Upper labelled current-to-return root increment on the same fibre. -/
noncomputable def sixNodeBoundaryActualUpperRootIncrement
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
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  let v := sixNodeBoundaryActualNormalFibreWeight
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma z
  sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) -
    sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam v)

theorem contDiffAt_sixNodeBoundaryActualRootIncrements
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
        (sixNodeBoundaryActualLowerRootIncrement
          hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          rho sigma) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodeBoundaryActualUpperRootIncrement
          hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          rho sigma) 0 := by
  let W := sixNodeBoundaryActualNormalFibreWeight
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma
  let lower : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v)) -
      sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  let upper : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v)) -
      sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  have houter := contDiffAt_sixNodeWeightRootIncrements_of_regular
    hlam hdet henergy hdetNext henergyNext hfixed hK hrs
  have hW : ContDiffAt ℝ ⊤ W 0 :=
    contDiffAt_sixNodeBoundaryActualNormalFibreWeight
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma
  have hW0 : W 0 = w :=
    sixNodeBoundaryActualNormalFibreWeight_zero
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma
  constructor
  · change ContDiffAt ℝ ⊤ (lower ∘ W) 0
    have hout : ContDiffAt ℝ ⊤ lower (W 0) := by
      rw [hW0]
      exact houter.1
    exact hout.comp 0 hW
  · change ContDiffAt ℝ ⊤ (upper ∘ W) 0
    have hout : ContDiffAt ℝ ⊤ upper (W 0) := by
      rw [hW0]
      exact houter.2
    exact hout.comp 0 hW

/-- Exact diagonal first jet of the lower returned-root increment in the
boundary root-normal fibre. -/
theorem fderiv_sixNodeBoundaryActualLowerRootIncrement_apply_exact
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) (e : Fin 2 → ℝ) :
    (fderiv ℝ
      (sixNodeBoundaryActualLowerRootIncrement
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma) 0) e =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho * e 0) /
        (sigma - rho) := by
  let W := sixNodeBoundaryActualNormalFibreWeight
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma
  let lower : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v)) -
      sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  have hWdiff : DifferentiableAt ℝ W 0 :=
    (contDiffAt_sixNodeBoundaryActualNormalFibreWeight
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma).differentiableAt (by simp)
  have hlowerDiff : DifferentiableAt ℝ lower w :=
    (contDiffAt_sixNodeWeightRootIncrements_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed hK hrs).1
        |>.differentiableAt (by simp)
  have hW0 : W 0 = w :=
    sixNodeBoundaryActualNormalFibreWeight_zero
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma
  have houter : HasFDerivAt lower (fderiv ℝ lower w) (W 0) := by
    rw [hW0]
    exact hlowerDiff.hasFDerivAt
  have hcomp := houter.comp 0 hWdiff.hasFDerivAt
  have hnormal := fderiv_sixNodeBoundaryActualNormalFibreWeight_factorNormal
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime hrs e
  have hnormalEval := congrArg (fun U : Polynomial ℝ ↦ U.eval rho) hnormal
  rw [sixNodeAffineFromRootValues_eval_rho hrs.ne] at hnormalEval
  have hjet := fderiv_sixNodeWeightLowerRootIncrement_apply_exact_of_regular
    (z := (fderiv ℝ W 0) e) hlam hdet henergy hdetNext henergyNext
      hfixed hK hrs
  change (fderiv ℝ (lower ∘ W) 0) e = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hjet, hnormalEval]

/-- Reflected exact diagonal first jet for the upper returned root. -/
theorem fderiv_sixNodeBoundaryActualUpperRootIncrement_apply_exact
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) (e : Fin 2 → ℝ) :
    (fderiv ℝ
      (sixNodeBoundaryActualUpperRootIncrement
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma) 0) e =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma * e 1) /
        (rho - sigma) := by
  let W := sixNodeBoundaryActualNormalFibreWeight
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma
  let upper : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v)) -
      sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  have hWdiff : DifferentiableAt ℝ W 0 :=
    (contDiffAt_sixNodeBoundaryActualNormalFibreWeight
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma).differentiableAt (by simp)
  have hupperDiff : DifferentiableAt ℝ upper w :=
    (contDiffAt_sixNodeWeightRootIncrements_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed hK hrs).2
        |>.differentiableAt (by simp)
  have hW0 : W 0 = w :=
    sixNodeBoundaryActualNormalFibreWeight_zero
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma
  have houter : HasFDerivAt upper (fderiv ℝ upper w) (W 0) := by
    rw [hW0]
    exact hupperDiff.hasFDerivAt
  have hcomp := houter.comp 0 hWdiff.hasFDerivAt
  have hnormal := fderiv_sixNodeBoundaryActualNormalFibreWeight_factorNormal
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime hrs e
  have hnormalEval := congrArg (fun U : Polynomial ℝ ↦ U.eval sigma) hnormal
  rw [sixNodeAffineFromRootValues_eval_sigma hrs.ne] at hnormalEval
  have hjet := fderiv_sixNodeWeightUpperRootIncrement_apply_exact_of_regular
    (z := (fderiv ℝ W 0) e) hlam hdet henergy hdetNext henergyNext
      hfixed hK hrs
  change (fderiv ℝ (upper ∘ W) 0) e = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hjet, hnormalEval]

@[simp]
theorem sixNodeBoundaryActualLowerRootIncrement_zero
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
    (rho sigma : ℝ) :
    sixNodeBoundaryActualLowerRootIncrement
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma 0 = 0 := by
  unfold sixNodeBoundaryActualLowerRootIncrement
  rw [sixNodeBoundaryActualNormalFibreWeight_zero
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime]
  dsimp only
  rw [threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed]
  exact sub_self _

@[simp]
theorem sixNodeBoundaryActualUpperRootIncrement_zero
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
    (rho sigma : ℝ) :
    sixNodeBoundaryActualUpperRootIncrement
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma 0 = 0 := by
  unfold sixNodeBoundaryActualUpperRootIncrement
  rw [sixNodeBoundaryActualNormalFibreWeight_zero
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime]
  dsimp only
  rw [threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed]
  exact sub_self _

/-- Local quadratic Taylor remainder for the lower returned-root increment
at a regular boundary fixed sheet. -/
theorem exists_sixNodeBoundaryActualLowerRootIncrement_quadratic_remainder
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z : Fin 2 → ℝ,
      ‖z‖ < r →
        |sixNodeBoundaryActualLowerRootIncrement
              hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
              rho sigma z -
            (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
                (sixNodeNodalPolynomial lam).eval rho * z 0) /
              (sigma - rho))| ≤
          C * ‖z‖ ^ 2 := by
  let f := sixNodeBoundaryActualLowerRootIncrement
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeBoundaryActualRootIncrements
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        hK hrs).1.of_le (by norm_num)
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hf
  refine ⟨C, r, hC, hr, ?_⟩
  intro z hz
  have h := hbound z (by simpa using hz)
  have hfzero : f 0 = 0 := by
    exact sixNodeBoundaryActualLowerRootIncrement_zero
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma
  have hdf : fderiv ℝ f 0 z =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho * z 0) /
        (sigma - rho) := by
    simpa [f] using
      fderiv_sixNodeBoundaryActualLowerRootIncrement_apply_exact
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          hK hrs z
  rw [hfzero] at h
  simp only [sub_zero] at h
  rw [hdf, Real.norm_eq_abs] at h
  simpa [f] using h

/-- Reflected quadratic Taylor remainder for the upper returned root. -/
theorem exists_sixNodeBoundaryActualUpperRootIncrement_quadratic_remainder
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z : Fin 2 → ℝ,
      ‖z‖ < r →
        |sixNodeBoundaryActualUpperRootIncrement
              hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
              rho sigma z -
            (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
                (sixNodeNodalPolynomial lam).eval sigma * z 1) /
              (rho - sigma))| ≤
          C * ‖z‖ ^ 2 := by
  let f := sixNodeBoundaryActualUpperRootIncrement
    hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
      rho sigma
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeBoundaryActualRootIncrements
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        hK hrs).2.of_le (by norm_num)
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hf
  refine ⟨C, r, hC, hr, ?_⟩
  intro z hz
  have h := hbound z (by simpa using hz)
  have hfzero : f 0 = 0 := by
    exact sixNodeBoundaryActualUpperRootIncrement_zero
      hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
        rho sigma
  have hdf : fderiv ℝ f 0 z =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma * z 1) /
        (rho - sigma) := by
    simpa [f] using
      fderiv_sixNodeBoundaryActualUpperRootIncrement_apply_exact
        hlam hdet henergy hdetNext henergyNext hsum hfixed hcoprime
          hK hrs z
  rw [hfzero] at h
  simp only [sub_zero] at h
  rw [hdf, Real.norm_eq_abs] at h
  simpa [f] using h

end

end ProofProject
