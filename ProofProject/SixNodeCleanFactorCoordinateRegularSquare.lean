module

public import ProofProject.SixNodeCleanFactorCoordinateCornerJet
public import ProofProject.SixNodeSignedSourceReturnedNormalFixedExpansion
public import ProofProject.SixNodeSignedSourceReturnedNormalTransverseProductCoprime

@[expose] public section


/-!
# Clean full-factor-coordinate square expansion

On a positive coprime fixed sheet, the evaluations of the affine normal at
the two recovered-quadratic roots form a normalized rank-two pair in the
full `(H,K,U)` factor coordinate space. Combined with the checked corner
first jet, smooth pair division therefore produces an ordinary square
expansion of both returned moving normals.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

set_option maxHeartbeats 5000000

theorem sixNodeCleanFactorCoordinateCurrentLowerNormal_rootValueNormalFibre
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) (z : Fin 2 → ℝ) :
    sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeRootValueNormalFibre lam w rho sigma z) = z 0 := by
  have hcoeff0 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 0 =
        rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hcoeff1 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
        -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hquad :
      (sixNodeRootValueNormalFibre lam w rho sigma z).2.1 =
        sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    unfold sixNodeRootValueNormalFibre
    rw [sixNodeRootValueCoordinateDirection_apply]
    simp [sixNodeExplicitFactorCoordinates,
      sixNodePureNormalCoordinateDirection]
  have hroot : sixNodeLowerRootOfCoefficients
      (sixNodeRootValueNormalFibre lam w rho sigma z).2.1 = rho := by
    rw [hquad]
    exact sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 hrs
  unfold sixNodeCleanFactorCoordinateCurrentLowerNormal
  rw [hroot, sixNodeRootValueNormalFibre_normal hlam hw hfixed]
  exact sixNodeAffineCoefficientEval_rootValues_lower hrs.ne z

theorem sixNodeCleanFactorCoordinateCurrentUpperNormal_rootValueNormalFibre
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) (z : Fin 2 → ℝ) :
    sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeRootValueNormalFibre lam w rho sigma z) = z 1 := by
  have hcoeff0 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 0 =
        rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hcoeff1 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
        -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hquad :
      (sixNodeRootValueNormalFibre lam w rho sigma z).2.1 =
        sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    unfold sixNodeRootValueNormalFibre
    rw [sixNodeRootValueCoordinateDirection_apply]
    simp [sixNodeExplicitFactorCoordinates,
      sixNodePureNormalCoordinateDirection]
  have hroot : sixNodeUpperRootOfCoefficients
      (sixNodeRootValueNormalFibre lam w rho sigma z).2.1 = sigma := by
    rw [hquad]
    exact sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 hrs
  unfold sixNodeCleanFactorCoordinateCurrentUpperNormal
  rw [hroot, sixNodeRootValueNormalFibre_normal hlam hw hfixed]
  exact sixNodeAffineCoefficientEval_rootValues_upper hrs.ne z

theorem contDiffAt_sixNodeCleanFactorCoordinateCurrentLowerNormal
    {x : SixNodeFactorCoordinateSpace}
    (hdisc : sixNodeQuadraticDiscriminant x.2.1 ≠ 0) :
    ContDiffAt ℝ ⊤ sixNodeCleanFactorCoordinateCurrentLowerNormal x := by
  have hroot : ContDiffAt ℝ ⊤
      (fun q : SixNodeFactorCoordinateSpace ↦
        sixNodeLowerRootOfCoefficients q.2.1) x :=
    (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).comp x
      contDiffAt_id.snd.fst
  have hslope : ContDiffAt ℝ ⊤
      (fun q : SixNodeFactorCoordinateSpace ↦ q.2.2 1) x := by
    fun_prop
  have hintercept : ContDiffAt ℝ ⊤
      (fun q : SixNodeFactorCoordinateSpace ↦ q.2.2 0) x := by
    fun_prop
  change ContDiffAt ℝ ⊤
    (fun q : SixNodeFactorCoordinateSpace ↦
      q.2.2 1 * sixNodeLowerRootOfCoefficients q.2.1 + q.2.2 0) x
  exact (hslope.mul hroot).add hintercept

theorem contDiffAt_sixNodeCleanFactorCoordinateCurrentUpperNormal
    {x : SixNodeFactorCoordinateSpace}
    (hdisc : sixNodeQuadraticDiscriminant x.2.1 ≠ 0) :
    ContDiffAt ℝ ⊤ sixNodeCleanFactorCoordinateCurrentUpperNormal x := by
  have hroot : ContDiffAt ℝ ⊤
      (fun q : SixNodeFactorCoordinateSpace ↦
        sixNodeUpperRootOfCoefficients q.2.1) x :=
    (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).comp x
      contDiffAt_id.snd.fst
  have hslope : ContDiffAt ℝ ⊤
      (fun q : SixNodeFactorCoordinateSpace ↦ q.2.2 1) x := by
    fun_prop
  have hintercept : ContDiffAt ℝ ⊤
      (fun q : SixNodeFactorCoordinateSpace ↦ q.2.2 0) x := by
    fun_prop
  change ContDiffAt ℝ ⊤
    (fun q : SixNodeFactorCoordinateSpace ↦
      q.2.2 1 * sixNodeUpperRootOfCoefficients q.2.1 + q.2.2 0) x
  exact (hslope.mul hroot).add hintercept

/-- The complete differential of the lower current moving normal, applied
to a root-value normal direction, is the first root-value coordinate. -/
theorem sixNodeCleanFactorCoordinateCurrentLowerNormal_fderiv_rootValueDirection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) (z : Fin 2 → ℝ) :
    fderiv ℝ sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeExplicitFactorCoordinates lam w)
        (sixNodeRootValueCoordinateDirection rho sigma z) = z 0 := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let fibre := sixNodeRootValueNormalFibre lam w rho sigma
  let current := sixNodeCleanFactorCoordinateCurrentLowerNormal
  have ha0 : a.2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have ha1 : a.2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hcurrent : DifferentiableAt ℝ current a :=
    (contDiffAt_sixNodeCleanFactorCoordinateCurrentLowerNormal hdisc).differentiableAt
      (by simp)
  have hfibre := hasFDerivAt_sixNodeRootValueNormalFibre
    lam w rho sigma
  have hcurrent0 : DifferentiableAt ℝ current (fibre 0) := by
    simpa only [a, fibre, sixNodeRootValueNormalFibre_zero] using hcurrent
  have hcomp := hcurrent0.hasFDerivAt.comp 0 hfibre
  have hcompDeriv :
      fderiv ℝ (fun q ↦ current (fibre q)) 0 =
        (fderiv ℝ current a).comp
          (sixNodeRootValueCoordinateDirection rho sigma) := by
    simpa only [a, fibre, current,
      sixNodeRootValueNormalFibre_zero, Function.comp_def] using hcomp.fderiv
  have hfun : (fun q ↦ current (fibre q)) = fun q ↦ q 0 := by
    funext q
    exact sixNodeCleanFactorCoordinateCurrentLowerNormal_rootValueNormalFibre
      hlam hw hfixed hK hrs q
  rw [hfun] at hcompDeriv
  have happ := congrArg (fun L ↦ L z) hcompDeriv
  have heval : fderiv ℝ (fun q : Fin 2 → ℝ ↦ q 0) 0 =
      sixNodeRootValueProjection 0 := by
    exact (sixNodeRootValueProjection 0).hasFDerivAt.fderiv
  rw [heval] at happ
  simpa only [a, current, ContinuousLinearMap.comp_apply,
    sixNodeRootValueProjection_apply] using happ.symm

/-- Reflected normalized differential identity for the upper current
moving normal. -/
theorem sixNodeCleanFactorCoordinateCurrentUpperNormal_fderiv_rootValueDirection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) (z : Fin 2 → ℝ) :
    fderiv ℝ sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeExplicitFactorCoordinates lam w)
        (sixNodeRootValueCoordinateDirection rho sigma z) = z 1 := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let fibre := sixNodeRootValueNormalFibre lam w rho sigma
  let current := sixNodeCleanFactorCoordinateCurrentUpperNormal
  have ha0 : a.2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have ha1 : a.2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hcurrent : DifferentiableAt ℝ current a :=
    (contDiffAt_sixNodeCleanFactorCoordinateCurrentUpperNormal hdisc).differentiableAt
      (by simp)
  have hfibre := hasFDerivAt_sixNodeRootValueNormalFibre
    lam w rho sigma
  have hcurrent0 : DifferentiableAt ℝ current (fibre 0) := by
    simpa only [a, fibre, sixNodeRootValueNormalFibre_zero] using hcurrent
  have hcomp := hcurrent0.hasFDerivAt.comp 0 hfibre
  have hcompDeriv :
      fderiv ℝ (fun q ↦ current (fibre q)) 0 =
        (fderiv ℝ current a).comp
          (sixNodeRootValueCoordinateDirection rho sigma) := by
    simpa only [a, fibre, current,
      sixNodeRootValueNormalFibre_zero, Function.comp_def] using hcomp.fderiv
  have hfun : (fun q ↦ current (fibre q)) = fun q ↦ q 1 := by
    funext q
    exact sixNodeCleanFactorCoordinateCurrentUpperNormal_rootValueNormalFibre
      hlam hw hfixed hK hrs q
  rw [hfun] at hcompDeriv
  have happ := congrArg (fun L ↦ L z) hcompDeriv
  have heval : fderiv ℝ (fun q : Fin 2 → ℝ ↦ q 1) 0 =
      sixNodeRootValueProjection 1 := by
    exact (sixNodeRootValueProjection 1).hasFDerivAt.fderiv
  rw [heval] at happ
  simpa only [a, current, ContinuousLinearMap.comp_apply,
    sixNodeRootValueProjection_apply] using happ.symm

theorem sixNodeCleanFactorCoordinateReturnedLowerNormal_rootValueNormalFibre
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    sixNodeCleanFactorCoordinateReturnedLowerNormal
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma z) =
      sixNodeActualMovingLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma z := by
  rfl

theorem sixNodeCleanFactorCoordinateReturnedUpperNormal_rootValueNormalFibre
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    sixNodeCleanFactorCoordinateReturnedUpperNormal
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma z) =
      sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma z := by
  rfl

theorem contDiffAt_sixNodeCleanFactorCoordinateReturnedLowerNormal
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitFactorCoordinates lam w).2.1 ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeCleanFactorCoordinateReturnedLowerNormal
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let returned :=
    sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime
  have hreturned : ContDiffAt ℝ ⊤ returned a :=
    contDiffAt_sixNodeActualFactorCoordinateReturn
      hlam hw hsum hfixed hcoprime
  have hreturnedA : returned a = a := by
    simpa only [a, returned] using
      sixNodeActualFactorCoordinateReturn_base
        hlam hw hsum hfixed hcoprime
  have hrootOut : ContDiffAt ℝ ⊤ sixNodeLowerRootOfCoefficients
      (returned a).2.1 := by
    rw [hreturnedA]
    exact contDiffAt_sixNodeLowerRootOfCoefficients hdisc
  have hroot : ContDiffAt ℝ ⊤
      (fun x ↦ sixNodeLowerRootOfCoefficients (returned x).2.1) a :=
    by
      simpa only [Function.comp_def] using
        hrootOut.comp a hreturned.snd.fst
  have hU1 : ContDiffAt ℝ ⊤ (fun x ↦ (returned x).2.2 1) a :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 _).comp a hreturned.snd.snd
  have hU0 : ContDiffAt ℝ ⊤ (fun x ↦ (returned x).2.2 0) a :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 _).comp a hreturned.snd.snd
  change ContDiffAt ℝ ⊤
    (fun x ↦ (returned x).2.2 1 *
      sixNodeLowerRootOfCoefficients (returned x).2.1 +
        (returned x).2.2 0) a
  exact (hU1.mul hroot).add hU0

theorem contDiffAt_sixNodeCleanFactorCoordinateReturnedUpperNormal
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitFactorCoordinates lam w).2.1 ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeCleanFactorCoordinateReturnedUpperNormal
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let returned :=
    sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime
  have hreturned : ContDiffAt ℝ ⊤ returned a :=
    contDiffAt_sixNodeActualFactorCoordinateReturn
      hlam hw hsum hfixed hcoprime
  have hreturnedA : returned a = a := by
    simpa only [a, returned] using
      sixNodeActualFactorCoordinateReturn_base
        hlam hw hsum hfixed hcoprime
  have hrootOut : ContDiffAt ℝ ⊤ sixNodeUpperRootOfCoefficients
      (returned a).2.1 := by
    rw [hreturnedA]
    exact contDiffAt_sixNodeUpperRootOfCoefficients hdisc
  have hroot : ContDiffAt ℝ ⊤
      (fun x ↦ sixNodeUpperRootOfCoefficients (returned x).2.1) a :=
    by
      simpa only [Function.comp_def] using
        hrootOut.comp a hreturned.snd.fst
  have hU1 : ContDiffAt ℝ ⊤ (fun x ↦ (returned x).2.2 1) a :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 _).comp a hreturned.snd.snd
  have hU0 : ContDiffAt ℝ ⊤ (fun x ↦ (returned x).2.2 0) a :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 _).comp a hreturned.snd.snd
  change ContDiffAt ℝ ⊤
    (fun x ↦ (returned x).2.2 1 *
      sixNodeUpperRootOfCoefficients (returned x).2.1 +
        (returned x).2.2 0) a
  exact (hU1.mul hroot).add hU0

/-- At a positive coprime fixed sheet, the lower returned moving
normal dominates every fixed multiplier below one in a full factor-chart
germ. Tangential coordinates and the opposite normal are allowed to vary
independently. -/
theorem eventually_sixNodeCleanFactorCoordinateReturnedLowerNormal_fixedMultiplier
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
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
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      0 ≤ sixNodeCleanFactorCoordinateCurrentLowerNormal x →
        m * sixNodeCleanFactorCoordinateCurrentLowerNormal x ≤
          sixNodeCleanFactorCoordinateReturnedLowerNormal
            hord.injective hw hsum hfixed hcoprime x := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let lowerZ := sixNodeCleanFactorCoordinateCurrentLowerNormal
  let lowerReturned := sixNodeCleanFactorCoordinateReturnedLowerNormal
    hord.injective hw hsum hfixed hcoprime
  let upperS := sixNodeCleanFactorCoordinateCurrentUpperNormal
  let lowerF : SixNodeFactorCoordinateSpace → ℝ := fun x ↦
    lowerReturned x - lowerZ x
  let eLower : Fin 2 → ℝ := ![1, 0]
  let eUpper : Fin 2 → ℝ := ![0, 1]
  let vLower := sixNodeRootValueCoordinateDirection rho sigma eLower
  let vUpper := sixNodeRootValueCoordinateDirection rho sigma eUpper
  have hrs : rho < sigma :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)
  have ha0 : a.2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have ha1 : a.2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hlowerZ : ContDiffAt ℝ ⊤ lowerZ a :=
    contDiffAt_sixNodeCleanFactorCoordinateCurrentLowerNormal hdisc
  have hupperS : ContDiffAt ℝ ⊤ upperS a :=
    contDiffAt_sixNodeCleanFactorCoordinateCurrentUpperNormal hdisc
  have hlowerReturned : ContDiffAt ℝ ⊤ lowerReturned a :=
    contDiffAt_sixNodeCleanFactorCoordinateReturnedLowerNormal
      hord.injective hw hsum hfixed hcoprime hdisc
  have hlowerF : ContDiffAt ℝ ⊤ lowerF a :=
    hlowerReturned.sub hlowerZ
  have hnormalBase := sixNode_explicit_fixedSheet_base_coordinates
    hord.injective hw hfixed
  have hnormalCoeff : a.2.2 = 0 := by
    funext j
    simpa [a, sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hnormalBase.2.2]
  have hlowerZ0 : lowerZ a = 0 := by
    simp [lowerZ, sixNodeCleanFactorCoordinateCurrentLowerNormal,
      hnormalCoeff]
  have hupperS0 : upperS a = 0 := by
    simp [upperS, sixNodeCleanFactorCoordinateCurrentUpperNormal,
      hnormalCoeff]
  have hSS : fderiv ℝ upperS a vUpper = 1 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentUpperNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eUpper
    norm_num [upperS, a, vUpper, eUpper] at h
    exact h
  have hSZ : fderiv ℝ upperS a vLower = 0 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentUpperNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eLower
    norm_num [upperS, a, vLower, eLower] at h
    exact h
  have hZS : fderiv ℝ lowerZ a vUpper = 0 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentLowerNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eUpper
    norm_num [lowerZ, a, vUpper, eUpper] at h
    exact h
  have hZZ : fderiv ℝ lowerZ a vLower = 1 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentLowerNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eLower
    norm_num [lowerZ, a, vLower, eLower] at h
    exact h
  have hcorner :=
    eventually_sixNodeCleanFactorCoordinateMovingNormalIncrement_cornerJets
      hord.injective hw hsum hfixed hcoprime hK hrs
  have hlowerCorner : ∀ᶠ x in nhds a,
      upperS x = 0 → lowerZ x = 0 →
        lowerF x = 0 ∧
          fderiv ℝ lowerF x = 0 := by
    filter_upwards [hcorner] with x hx
    intro hs hz
    have h := hx hz hs
    constructor
    · simpa only [lowerF, lowerReturned, lowerZ, upperS] using h.1.1
    · simpa only [lowerF, lowerReturned, lowerZ, upperS] using h.1.2.fderiv
  obtain ⟨lowerQuad, lowerCross, lowerB,
      hlowerQuad, hlowerCross, hlowerB, hlowerSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 0) (normalS := upperS) (normalZ := lowerZ) (f := lowerF)
      (hupperS.of_le (by norm_num)) (hlowerZ.of_le (by norm_num))
      hupperS0 hlowerZ0 hSS hSZ hZS hZZ
      (hlowerF.of_le (by norm_num)) hlowerCorner
  let fibre : (Fin 2 → ℝ) → SixNodeFactorCoordinateSpace :=
    sixNodeRootValueNormalFibre lam w rho sigma
  let line : ℝ → Fin 2 → ℝ := fun s ↦ s • eUpper
  let lowerBLine : ℝ → ℝ := fun s ↦ lowerB (fibre (line s))
  have hline : ContDiffAt ℝ ⊤ line 0 := by
    dsimp only [line]
    fun_prop
  have hfibre : ContDiffAt ℝ ⊤ fibre 0 :=
    contDiffAt_sixNodeRootValueNormalFibre lam w rho sigma
  have hfibreLine : ContDiffAt ℝ ⊤ (fun s ↦ fibre (line s)) 0 := by
    have hfibreAt : ContDiffAt ℝ ⊤ fibre (line 0) := by
      simpa [line] using hfibre
    have h := hfibreAt.comp 0 hline
    simpa only [Function.comp_def] using h
  have hfibreLine0 : fibre (line 0) = a := by
    simp [fibre, line, a]
  have ht : Tendsto (fun s ↦ fibre (line s)) (nhds 0) (nhds a) := by
    simpa only [hfibreLine0] using hfibreLine.continuousAt.tendsto
  have hlowerBLine : ContinuousAt lowerBLine 0 := by
    have hvalue : lowerBLine 0 = lowerB a := by
      simp only [lowerBLine, hfibreLine0]
    rw [show ContinuousAt lowerBLine 0 =
        Tendsto lowerBLine (nhds 0) (nhds (lowerBLine 0)) by rfl]
    rw [hvalue]
    exact hlowerB.continuousAt.tendsto.comp ht
  have hlowerFactor : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeActualMovingLowerRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma
            (s • (![0, 1] : Fin 2 → ℝ)) =
        lowerBLine s * s ^ 2 * (1 : ℝ) := by
    have hsquareLine := ht.eventually hlowerSquare
    filter_upwards [hsquareLine] with s hs
    have hz :=
      sixNodeCleanFactorCoordinateCurrentLowerNormal_rootValueNormalFibre
        hord.injective hw hfixed hK hrs (line s)
    have hsn :=
      sixNodeCleanFactorCoordinateCurrentUpperNormal_rootValueNormalFibre
        hord.injective hw hfixed hK hrs (line s)
    have hreturned :=
      sixNodeCleanFactorCoordinateReturnedLowerNormal_rootValueNormalFibre
        hord.injective hw hsum hfixed hcoprime rho sigma (line s)
    have hz' : lowerZ (fibre (line s)) = line s 0 := by
      simpa only [lowerZ, fibre] using hz
    have hsn' : upperS (fibre (line s)) = line s 1 := by
      simpa only [upperS, fibre] using hsn
    have hreturned' : lowerReturned (fibre (line s)) =
        sixNodeActualMovingLowerRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma (line s) := by
      simpa only [lowerReturned, fibre] using hreturned
    dsimp only [lowerF] at hs
    rw [hz', hsn'] at hs
    norm_num [line, eUpper] at hs
    calc
      sixNodeActualMovingLowerRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma
            (s • (![0, 1] : Fin 2 → ℝ)) =
          lowerReturned (fibre (line s)) := by
            symm
            simpa only [line, eUpper] using hreturned'
      _ = lowerB (fibre (line s)) * s ^ 2 := by
        have hlineS : line s = ![0, s] := by
          funext i
          fin_cases i <;> simp [line, eUpper]
        rw [hlineS]
        simpa only [mul_comm] using hs
      _ = lowerBLine s * s ^ 2 * (1 : ℝ) := by
        simp only [lowerBLine, mul_one]
  have hlowerCurvature := lower_pureNormal_squareCoefficient_eq_curvature
    hord.injective hw hsum hfixed hcoprime hK hrs
      hlowerBLine continuousAt_const hlowerFactor
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  have hC : 0 < C :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hrho hsigma
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hsum hfixed hcoprime)
      P Q D C rho sigma :=
    hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  obtain ⟨hGammaLower, _hGammaUpper⟩ :=
    sixNodeCanonicalFixedSheet_rootCurvatures_pos
      hord hw hfixed hrho hsigma
  have hlowerB0 : 0 < lowerB a := by
    have heval : 0 <
        (sixNodeActualRootCurvatureB
          hord.injective hw hsum hfixed hcoprime
            (sixNodeAffineFromRootValues rho sigma ![0, 1])
            (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval rho := by
      rw [sixNodeActualRootCurvatureB_secondBasis_eval_rho
        hord.injective hw hsum hfixed hcoprime hrs.ne hcurv]
      exact mul_pos
        (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne.symm)))
          hGammaLower
    have hline0 : lowerBLine 0 = lowerB a := by
      simp [lowerBLine, fibre, line, a]
    rw [hline0] at hlowerCurvature
    norm_num at hlowerCurvature
    linarith
  have hjet : ∀ᶠ x in nhds a,
      lowerReturned x = lowerZ x * (fun _ ↦ (1 : ℝ)) x +
          lowerZ x ^ 2 * lowerQuad x +
          lowerZ x * upperS x * lowerCross x +
          upperS x ^ 2 * lowerB x := by
    filter_upwards [hlowerSquare] with x hx
    dsimp only [lowerF] at hx
    linarith
  exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
    hlowerZ.continuousAt hlowerZ0 hupperS.continuousAt hupperS0
      continuousAt_const rfl hlowerQuad.continuousAt
        hlowerCross.continuousAt hlowerB.continuousAt hlowerB0 hm hjet

/-- Reflected full-factor-chart fixed-multiplier estimate for the upper returned moving normal. -/
theorem eventually_sixNodeCleanFactorCoordinateReturnedUpperNormal_fixedMultiplier
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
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
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      0 ≤ sixNodeCleanFactorCoordinateCurrentUpperNormal x →
        m * sixNodeCleanFactorCoordinateCurrentUpperNormal x ≤
          sixNodeCleanFactorCoordinateReturnedUpperNormal
            hord.injective hw hsum hfixed hcoprime x := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let upperZ := sixNodeCleanFactorCoordinateCurrentUpperNormal
  let upperReturned := sixNodeCleanFactorCoordinateReturnedUpperNormal
    hord.injective hw hsum hfixed hcoprime
  let lowerS := sixNodeCleanFactorCoordinateCurrentLowerNormal
  let upperF : SixNodeFactorCoordinateSpace → ℝ := fun x ↦
    upperReturned x - upperZ x
  let eLower : Fin 2 → ℝ := ![1, 0]
  let eUpper : Fin 2 → ℝ := ![0, 1]
  let vLower := sixNodeRootValueCoordinateDirection rho sigma eLower
  let vUpper := sixNodeRootValueCoordinateDirection rho sigma eUpper
  have hrs : rho < sigma :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)
  have ha0 : a.2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have ha1 : a.2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hupperZ : ContDiffAt ℝ ⊤ upperZ a :=
    contDiffAt_sixNodeCleanFactorCoordinateCurrentUpperNormal hdisc
  have hlowerS : ContDiffAt ℝ ⊤ lowerS a :=
    contDiffAt_sixNodeCleanFactorCoordinateCurrentLowerNormal hdisc
  have hupperReturned : ContDiffAt ℝ ⊤ upperReturned a :=
    contDiffAt_sixNodeCleanFactorCoordinateReturnedUpperNormal
      hord.injective hw hsum hfixed hcoprime hdisc
  have hupperF : ContDiffAt ℝ ⊤ upperF a :=
    hupperReturned.sub hupperZ
  have hnormalBase := sixNode_explicit_fixedSheet_base_coordinates
    hord.injective hw hfixed
  have hnormalCoeff : a.2.2 = 0 := by
    funext j
    simpa [a, sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hnormalBase.2.2]
  have hupperZ0 : upperZ a = 0 := by
    simp [upperZ, sixNodeCleanFactorCoordinateCurrentUpperNormal,
      hnormalCoeff]
  have hlowerS0 : lowerS a = 0 := by
    simp [lowerS, sixNodeCleanFactorCoordinateCurrentLowerNormal,
      hnormalCoeff]
  have hSS : fderiv ℝ lowerS a vLower = 1 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentLowerNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eLower
    norm_num [lowerS, a, vLower, eLower] at h
    exact h
  have hSZ : fderiv ℝ lowerS a vUpper = 0 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentLowerNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eUpper
    norm_num [lowerS, a, vUpper, eUpper] at h
    exact h
  have hZS : fderiv ℝ upperZ a vLower = 0 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentUpperNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eLower
    norm_num [upperZ, a, vLower, eLower] at h
    exact h
  have hZZ : fderiv ℝ upperZ a vUpper = 1 := by
    have h :=
      sixNodeCleanFactorCoordinateCurrentUpperNormal_fderiv_rootValueDirection
        hord.injective hw hfixed hK hrs eUpper
    norm_num [upperZ, a, vUpper, eUpper] at h
    exact h
  have hcorner :=
    eventually_sixNodeCleanFactorCoordinateMovingNormalIncrement_cornerJets
      hord.injective hw hsum hfixed hcoprime hK hrs
  have hupperCorner : ∀ᶠ x in nhds a,
      lowerS x = 0 → upperZ x = 0 →
        upperF x = 0 ∧ fderiv ℝ upperF x = 0 := by
    filter_upwards [hcorner] with x hx
    intro hs hz
    have h := hx hs hz
    constructor
    · simpa only [upperF, upperReturned, upperZ, lowerS] using h.2.1
    · simpa only [upperF, upperReturned, upperZ, lowerS] using h.2.2.fderiv
  obtain ⟨upperQuad, upperCross, upperB,
      hupperQuad, hupperCross, hupperB, hupperSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 0) (normalS := lowerS) (normalZ := upperZ) (f := upperF)
      (hlowerS.of_le (by norm_num)) (hupperZ.of_le (by norm_num))
      hlowerS0 hupperZ0 hSS hSZ hZS hZZ
      (hupperF.of_le (by norm_num)) hupperCorner
  let fibre : (Fin 2 → ℝ) → SixNodeFactorCoordinateSpace :=
    sixNodeRootValueNormalFibre lam w rho sigma
  let line : ℝ → Fin 2 → ℝ := fun s ↦ s • eLower
  let upperBLine : ℝ → ℝ := fun s ↦ upperB (fibre (line s))
  have hline : ContDiffAt ℝ ⊤ line 0 := by
    dsimp only [line]
    fun_prop
  have hfibre : ContDiffAt ℝ ⊤ fibre 0 :=
    contDiffAt_sixNodeRootValueNormalFibre lam w rho sigma
  have hfibreLine : ContDiffAt ℝ ⊤ (fun s ↦ fibre (line s)) 0 := by
    have hfibreAt : ContDiffAt ℝ ⊤ fibre (line 0) := by
      simpa [line] using hfibre
    have h := hfibreAt.comp 0 hline
    simpa only [Function.comp_def] using h
  have hfibreLine0 : fibre (line 0) = a := by
    simp [fibre, line, a]
  have ht : Tendsto (fun s ↦ fibre (line s)) (nhds 0) (nhds a) := by
    simpa only [hfibreLine0] using hfibreLine.continuousAt.tendsto
  have hupperBLine : ContinuousAt upperBLine 0 := by
    have hvalue : upperBLine 0 = upperB a := by
      simp only [upperBLine, hfibreLine0]
    rw [show ContinuousAt upperBLine 0 =
        Tendsto upperBLine (nhds 0) (nhds (upperBLine 0)) by rfl]
    rw [hvalue]
    exact hupperB.continuousAt.tendsto.comp ht
  have hupperFactor : ∀ᶠ s in nhds (0 : ℝ),
      sixNodeActualMovingUpperRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma
            (s • (![1, 0] : Fin 2 → ℝ)) =
        upperBLine s * s ^ 2 * (1 : ℝ) := by
    have hsquareLine := ht.eventually hupperSquare
    filter_upwards [hsquareLine] with s hs
    have hsNorm :=
      sixNodeCleanFactorCoordinateCurrentLowerNormal_rootValueNormalFibre
        hord.injective hw hfixed hK hrs (line s)
    have hz :=
      sixNodeCleanFactorCoordinateCurrentUpperNormal_rootValueNormalFibre
        hord.injective hw hfixed hK hrs (line s)
    have hreturned :=
      sixNodeCleanFactorCoordinateReturnedUpperNormal_rootValueNormalFibre
        hord.injective hw hsum hfixed hcoprime rho sigma (line s)
    have hsNorm' : lowerS (fibre (line s)) = line s 0 := by
      simpa only [lowerS, fibre] using hsNorm
    have hz' : upperZ (fibre (line s)) = line s 1 := by
      simpa only [upperZ, fibre] using hz
    have hreturned' : upperReturned (fibre (line s)) =
        sixNodeActualMovingUpperRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma (line s) := by
      simpa only [upperReturned, fibre] using hreturned
    dsimp only [upperF] at hs
    rw [hsNorm', hz'] at hs
    norm_num [line, eLower] at hs
    calc
      sixNodeActualMovingUpperRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma
            (s • (![1, 0] : Fin 2 → ℝ)) =
          upperReturned (fibre (line s)) := by
            symm
            simpa only [line, eLower] using hreturned'
      _ = upperB (fibre (line s)) * s ^ 2 := by
        have hlineS : line s = ![s, 0] := by
          funext i
          fin_cases i <;> simp [line, eLower]
        rw [hlineS]
        simpa only [mul_comm] using hs
      _ = upperBLine s * s ^ 2 * (1 : ℝ) := by
        simp only [upperBLine, mul_one]
  have hupperCurvature := upper_pureNormal_squareCoefficient_eq_curvature
    hord.injective hw hsum hfixed hcoprime hK hrs
      hupperBLine continuousAt_const hupperFactor
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  have hC : 0 < C :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hrho hsigma
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hsum hfixed hcoprime)
      P Q D C rho sigma :=
    hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  obtain ⟨_hGammaLower, hGammaUpper⟩ :=
    sixNodeCanonicalFixedSheet_rootCurvatures_pos
      hord hw hfixed hrho hsigma
  have hupperB0 : 0 < upperB a := by
    have heval : 0 <
        (sixNodeActualRootCurvatureB
          hord.injective hw hsum hfixed hcoprime
            (sixNodeAffineFromRootValues rho sigma ![1, 0])
            (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma := by
      rw [sixNodeActualRootCurvatureB_firstBasis_eval_sigma
        hord.injective hw hsum hfixed hcoprime hrs.ne hcurv]
      exact mul_pos
        (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne)))
          hGammaUpper
    have hline0 : upperBLine 0 = upperB a := by
      simp [upperBLine, fibre, line, a]
    rw [hline0] at hupperCurvature
    norm_num at hupperCurvature
    linarith
  have hjet : ∀ᶠ x in nhds a,
      upperReturned x = upperZ x * (fun _ ↦ (1 : ℝ)) x +
          upperZ x ^ 2 * upperQuad x +
          upperZ x * lowerS x * upperCross x +
          lowerS x ^ 2 * upperB x := by
    filter_upwards [hupperSquare] with x hx
    dsimp only [upperF] at hx
    linarith
  exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
    hupperZ.continuousAt hupperZ0 hlowerS.continuousAt hlowerS0
      continuousAt_const rfl hupperQuad.continuousAt
        hupperCross.continuousAt hupperB.continuousAt hupperB0 hm hjet

/-- Simultaneous clean full-factor-chart fixed-multiplier germ. -/
theorem eventually_sixNodeCleanFactorCoordinateReturnedNormals_fixedMultiplier
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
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
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    {m : ℝ} (hm : m < 1) :
    (∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      0 ≤ sixNodeCleanFactorCoordinateCurrentLowerNormal x →
        m * sixNodeCleanFactorCoordinateCurrentLowerNormal x ≤
          sixNodeCleanFactorCoordinateReturnedLowerNormal
            hord.injective hw hsum hfixed hcoprime x) ∧
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      0 ≤ sixNodeCleanFactorCoordinateCurrentUpperNormal x →
        m * sixNodeCleanFactorCoordinateCurrentUpperNormal x ≤
          sixNodeCleanFactorCoordinateReturnedUpperNormal
            hord.injective hw hsum hfixed hcoprime x :=
  ⟨eventually_sixNodeCleanFactorCoordinateReturnedLowerNormal_fixedMultiplier
      hord hw hsum hfixed hcoprime hK hrho hsigma hm,
    eventually_sixNodeCleanFactorCoordinateReturnedUpperNormal_fixedMultiplier
      hord hw hsum hfixed hcoprime hK hrho hsigma hm⟩

end

end ProofProject
