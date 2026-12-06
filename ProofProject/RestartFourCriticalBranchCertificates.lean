module

public import ProofProject.CheckedMultivariateBound
public import ProofProject.RestartFourCriticalBranch

@[expose] public section


/-!
# Kernel-checked numerical input for the restart-four critical branch

The root functions themselves have already been reduced to the narrow
rational inverse collars certified in `RestartFourRootCollarCertificates`.
The lemmas below use only those collars and the specified `(q,a)` rectangle.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourPArithmeticValue (z : ℝ) : ℝ :=
  (z - (-3812196375334383 / 1000000000000000 : ℝ)) *
  (z - (-3408184613601878 / 10000000000000000 : ℝ)) *
  (z - (15054785540322202 / 10000000000000000 : ℝ)) *
  (z - (2190808973956946 / 1000000000000000 : ℝ))

def restartFourQArithmeticValue (q z : ℝ) : ℝ :=
  (z - q) *
  (z - (-23304189906225 / 10000000000000 : ℝ)) *
  (z - (6733921795528344 / 10000000000000000 : ℝ)) *
  (z - (4323444838404325 / 1000000000000000 : ℝ))

def restartFourDirectNormalArithmetic (q a x : ℝ) : ℝ :=
  4 * restartFourPArithmeticValue x / (x - a) *
    (restartFourPArithmeticValue x / restartFourPArithmeticValue a -
      restartFourQArithmeticValue q x / restartFourQArithmeticValue q a)

def restartFourNormalCrossArithmetic (q a x : ℝ) : ℝ :=
  restartFourPArithmeticValue x * restartFourQArithmeticValue q a -
    restartFourQArithmeticValue q x * restartFourPArithmeticValue a

def restartFourDeltaArithmetic
    (r0 r1 r2 r3 r4 r5 z : ℝ) : ℝ :=
  (z - r0) * (z - r1) * (z - r2) *
  (z - r3) * (z - r4) * (z - r5)

def restartFourDeltaQuotientArithmetic
    (q h0 h1 z : ℝ) : ℝ :=
  (restartFourPArithmeticValue z * restartFourQArithmeticValue q z -
      restartFourC) /
    ((z - h0) * (z - h1))

def restartFourVCArithmetic (x : ℝ) : ℝ :=
  4 * (restartFourPArithmeticValue x ^ 2 + restartFourC)

def restartFourNumeratorArithmetic
    (q a r0 r1 r2 r3 r4 r5 x z : ℝ) : ℝ :=
  let da := restartFourDeltaArithmetic r0 r1 r2 r3 r4 r5 a
  let dx := restartFourDeltaArithmetic r0 r1 r2 r3 r4 r5 x
  let dz := restartFourDeltaArithmetic r0 r1 r2 r3 r4 r5 z
  let pa := restartFourPArithmeticValue a
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  let qa := restartFourQArithmeticValue q a
  let qx := restartFourQArithmeticValue q x
  let qz := restartFourQArithmeticValue q z
  let kp := restartFourReducedKernel da pa dx px dz pz a x z
  let kq := restartFourReducedKernel da qa dx qx dz qz a x z
  (-4 * px * kp) * qz + pz * (4 * px * kq) -
    restartFourVCArithmetic x -
    restartFourDirectNormalArithmetic q a x * ((dz - da) / (z - a))

def restartFourTangentRateArithmetic
    (q a r0 r1 r2 r3 r4 r5 x y : ℝ) : ℝ :=
  let d0 := restartFourDeltaArithmetic r0 r1 r2 r3 r4 r5 0
  let d1 := restartFourDeltaArithmetic r0 r1 r2 r3 r4 r5 1
  let dy := restartFourDeltaArithmetic r0 r1 r2 r3 r4 r5 y
  let v0 := restartFourNumeratorArithmetic
    q a r0 r1 r2 r3 r4 r5 x 0 / d0
  let v1 := restartFourNumeratorArithmetic
    q a r0 r1 r2 r3 r4 r5 x 1 / d1
  (-2 / restartFourC) *
    (dy * ((v1 - v0) * y + v0) + 2 * restartFourVCArithmetic x)

def restartFourDirectionalRateArithmetic
    (q a r0 r1 r2 r3 r4 r5 x0 x1 y : ℝ) : ℝ :=
  restartFourDirectNormalArithmetic q a x1 *
      restartFourTangentRateArithmetic
        q a r0 r1 r2 r3 r4 r5 x0 y -
    restartFourDirectNormalArithmetic q a x0 *
      restartFourTangentRateArithmetic
        q a r0 r1 r2 r3 r4 r5 x1 y

def restartFourResidualArithmetic
    (q a r0 r1 r2 r3 r4 r5 x0 x1 : ℝ) : ℝ :=
  restartFourDirectionalRateArithmetic
      q a r0 r1 r2 r3 r4 r5 x0 x1 x0 -
    restartFourDirectionalRateArithmetic
      q a r0 r1 r2 r3 r4 r5 x0 x1 x1

def restartFourNumeratorFromDeltaArithmetic
    (q a x z da dx dz : ℝ) : ℝ :=
  let pa := restartFourPArithmeticValue a
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  let qa := restartFourQArithmeticValue q a
  let qx := restartFourQArithmeticValue q x
  let qz := restartFourQArithmeticValue q z
  let kp := restartFourReducedKernel da pa dx px dz pz a x z
  let kq := restartFourReducedKernel da qa dx qx dz qz a x z
  (-4 * px * kp) * qz + pz * (4 * px * kq) -
    restartFourVCArithmetic x -
    restartFourDirectNormalArithmetic q a x * ((dz - da) / (z - a))

def restartFourTangentRateQuotientArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dx := restartFourDeltaQuotientArithmetic q h0 h1 x
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  let dy := restartFourDeltaQuotientArithmetic q h0 h1 y
  let v0 := restartFourNumeratorFromDeltaArithmetic
    q a x 0 da dx d0 / d0
  let v1 := restartFourNumeratorFromDeltaArithmetic
    q a x 1 da dx d1 / d1
  (-2 / restartFourC) *
    (dy * ((v1 - v0) * y + v0) + 2 * restartFourVCArithmetic x)

def restartFourDirectionalRateQuotientArithmetic
    (q a h0 h1 x0 x1 y : ℝ) : ℝ :=
  restartFourDirectNormalArithmetic q a x1 *
      restartFourTangentRateQuotientArithmetic q a h0 h1 x0 y -
    restartFourDirectNormalArithmetic q a x0 *
      restartFourTangentRateQuotientArithmetic q a h0 h1 x1 y

def restartFourResidualQuotientArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  restartFourDirectionalRateQuotientArithmetic q a h0 h1 x0 x1 x0 -
    restartFourDirectionalRateQuotientArithmetic q a h0 h1 x0 x1 x1

def restartFourDirectNormalPlusArithmetic (q a x : ℝ) : ℝ :=
  4 / (x - a) *
    (restartFourPArithmeticValue x ^ 2 /
        restartFourPArithmeticValue a +
      restartFourC / restartFourQArithmeticValue q a)

def restartFourDeltaPlusArithmetic (h0 h1 x : ℝ) : ℝ :=
  (-2 * restartFourC) / ((x - h0) * (x - h1))

def restartFourPScaledKernelArithmetic
    (a x z da dx dz : ℝ) : ℝ :=
  let pa := restartFourPArithmeticValue a
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  let bz := restartFourReducedBase da pa dz pz a z
  let bx := restartFourReducedBase da pa dx px a x
  (-4 : ℝ) * px *
    ((bz * px - bx * pz) / (x - z) - pz * px / restartFourC)

def restartFourQScaledKernelPlusArithmetic
    (q a x z da dx dz : ℝ) : ℝ :=
  let px := restartFourPArithmeticValue x
  let qa := restartFourQArithmeticValue q a
  let qz := restartFourQArithmeticValue q z
  let bz := restartFourReducedBase da qa dz qz a z
  let pxBx := (-restartFourC * da / qa - px * dx) /
    (restartFourC * (x - a))
  4 * ((-restartFourC * bz - pxBx * qz) / (x - z) + qz)

def restartFourNumeratorPlusArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaQuotientArithmetic q h0 h1 z
  restartFourPScaledKernelArithmetic a x z da dx dz *
      restartFourQArithmeticValue q z +
    restartFourPArithmeticValue z *
      restartFourQScaledKernelPlusArithmetic q a x z da dx dz -
    restartFourVCArithmetic x -
    restartFourDirectNormalPlusArithmetic q a x * ((dz - da) / (z - a))

def restartFourTangentRatePlusArithmetic
    (q a h0 h1 x y dy : ℝ) : ℝ :=
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  let v0 := restartFourNumeratorPlusArithmetic q a h0 h1 x 0 / d0
  let v1 := restartFourNumeratorPlusArithmetic q a h0 h1 x 1 / d1
  (-2 / restartFourC) *
    (dy * ((v1 - v0) * y + v0) + 2 * restartFourVCArithmetic x)

def restartFourDirectionalRatePlusArithmetic
    (q a h0 h1 x0 x1 y dy : ℝ) : ℝ :=
  restartFourDirectNormalPlusArithmetic q a x1 *
      restartFourTangentRatePlusArithmetic q a h0 h1 x0 y dy -
    restartFourDirectNormalPlusArithmetic q a x0 *
      restartFourTangentRatePlusArithmetic q a h0 h1 x1 y dy

def restartFourResidualPlusArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  restartFourDirectionalRatePlusArithmetic q a h0 h1 x0 x1 x0
      (restartFourDeltaPlusArithmetic h0 h1 x0) -
    restartFourDirectionalRatePlusArithmetic q a h0 h1 x0 x1 x1
      (restartFourDeltaPlusArithmetic h0 h1 x1)

/-!
The residual uses each endpoint tangent twice.  Expanding it naively therefore
duplicates both endpoint numerators, and also carries a constant `2 * VC`
term which cancels exactly.  The reduced expression below shares the four
distinct endpoint numerators and performs that cancellation before
any interval evaluation.
-/

def restartFourEndpointLinearArithmetic (v0 v1 y : ℝ) : ℝ :=
  (v1 - v0) * y + v0

def restartFourResidualReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  let dx0 := restartFourDeltaPlusArithmetic h0 h1 x0
  let dx1 := restartFourDeltaPlusArithmetic h0 h1 x1
  let v00 := restartFourNumeratorPlusArithmetic q a h0 h1 x0 0 / d0
  let v01 := restartFourNumeratorPlusArithmetic q a h0 h1 x0 1 / d1
  let v10 := restartFourNumeratorPlusArithmetic q a h0 h1 x1 0 / d0
  let v11 := restartFourNumeratorPlusArithmetic q a h0 h1 x1 1 / d1
  let n0 := restartFourDirectNormalPlusArithmetic q a x0
  let n1 := restartFourDirectNormalPlusArithmetic q a x1
  (-2 / restartFourC) *
    (n1 *
        (dx0 * restartFourEndpointLinearArithmetic v00 v01 x0 -
          dx1 * restartFourEndpointLinearArithmetic v00 v01 x1) -
      n0 *
        (dx0 * restartFourEndpointLinearArithmetic v10 v11 x0 -
          dx1 * restartFourEndpointLinearArithmetic v10 v11 x1))

def restartFourResidualFromCellsArithmetic
    (q a h0 h1 x0 x1 n00 n01 n10 n11 : ℝ) : ℝ :=
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  let dx0 := restartFourDeltaPlusArithmetic h0 h1 x0
  let dx1 := restartFourDeltaPlusArithmetic h0 h1 x1
  let v00 := n00 / d0
  let v01 := n01 / d1
  let v10 := n10 / d0
  let v11 := n11 / d1
  let normal0 := restartFourDirectNormalPlusArithmetic q a x0
  let normal1 := restartFourDirectNormalPlusArithmetic q a x1
  (-2 / restartFourC) *
    (normal1 *
        (dx0 * restartFourEndpointLinearArithmetic v00 v01 x0 -
          dx1 * restartFourEndpointLinearArithmetic v00 v01 x1) -
      normal0 *
        (dx0 * restartFourEndpointLinearArithmetic v10 v11 x0 -
          dx1 * restartFourEndpointLinearArithmetic v10 v11 x1))

lemma restartFourResidualPlus_eq_reducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourResidualPlusArithmetic q a h0 h1 x0 x1 =
      restartFourResidualReducedArithmetic q a h0 h1 x0 x1 := by
  simp only [restartFourResidualPlusArithmetic,
    restartFourDirectionalRatePlusArithmetic,
    restartFourTangentRatePlusArithmetic,
    restartFourResidualReducedArithmetic,
    restartFourEndpointLinearArithmetic]
  ring

lemma restartFourResidualReduced_eq_fromCellsArithmetic
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourResidualReducedArithmetic q a h0 h1 x0 x1 =
      restartFourResidualFromCellsArithmetic q a h0 h1 x0 x1
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 1)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 1) := by
  rfl

lemma restartFourDirectNormal_eq_arithmetic
    (q a : ℝ) (g : Fin 2) :
    restartFourDirectNormal q a g =
      restartFourDirectNormalArithmetic q a (restartFourExternalScalar q g) := by
  simp [restartFourDirectNormal, restartFourDirectNormalArithmetic,
    restartFourPArithmeticValue, restartFourQArithmeticValue,
    restartFourPScalar, restartFourQScalar, restartFourPRoot,
    restartFourQFixedRoot, Fin.prod_univ_succ]
  ring

lemma restartFourDeltaScalar_eq_arithmetic (q z : ℝ) :
    restartFourDeltaScalar q z =
      restartFourDeltaArithmetic
        (restartFourMinusRootBranch q 0)
        (restartFourMinusRootBranch q 1)
        (restartFourMinusRootBranch q 3)
        (restartFourMinusRootBranch q 4)
        (restartFourMinusRootBranch q 6)
        (restartFourMinusRootBranch q 7) z := by
  simp [restartFourDeltaScalar, restartFourDeltaArithmetic,
    restartFourCoreIndex, Fin.prod_univ_succ]
  ring

lemma restartFourPScalar_eq_arithmetic (z : ℝ) :
    restartFourPScalar z = restartFourPArithmeticValue z := by
  simp [restartFourPScalar, restartFourPArithmeticValue,
    restartFourPRoot, Fin.prod_univ_succ]
  ring

lemma restartFourQScalar_eq_arithmetic (q z : ℝ) :
    restartFourQScalar q z = restartFourQArithmeticValue q z := by
  simp [restartFourQScalar, restartFourQArithmeticValue,
    restartFourQFixedRoot, Fin.prod_univ_succ]
  ring

lemma restartFourDeltaScalar_eq_quotientArithmetic
    {q z : ℝ} (hq : q ∈ restartFourQInterval)
    (hden : (z - restartFourMinusRootBranch q 2) *
        (z - restartFourMinusRootBranch q 5) ≠ 0) :
    restartFourDeltaScalar q z =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) z := by
  have hfac := restartFourDataOf_Fminus_eq_H_mul_Delta
    (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) 0 0 hq
  have hfac' : restartFourFminus q =
      restartFourH restartFourRootSkeleton q *
        restartFourDelta restartFourRootSkeleton q := by
    simpa [restartFourRootSkeleton] using hfac
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval z) hfac'
  simp only [Polynomial.eval_mul] at heval
  rw [← restartFourDeltaScalar_eq_eval] at heval
  have hF : (restartFourFminus q).eval z =
      restartFourPArithmeticValue z * restartFourQArithmeticValue q z -
        restartFourC := by
    simp only [restartFourFminus, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [← restartFourPScalar_eq_eval, ← restartFourQScalar_eq_eval,
      restartFourPScalar_eq_arithmetic, restartFourQScalar_eq_arithmetic]
  have hH : (restartFourH restartFourRootSkeleton q).eval z =
      (z - restartFourMinusRootBranch q 2) *
        (z - restartFourMinusRootBranch q 5) := by
    simp [restartFourH, restartFourRootSkeleton, restartFourDataOf,
      restartFourRemovedRoot, restartFourRemovedIndex, Fin.prod_univ_succ]
  rw [hF, hH] at heval
  unfold restartFourDeltaQuotientArithmetic
  rw [eq_div_iff hden]
  calc
    restartFourDeltaScalar q z *
          ((z - restartFourMinusRootBranch q 2) *
            (z - restartFourMinusRootBranch q 5)) =
        ((z - restartFourMinusRootBranch q 2) *
            (z - restartFourMinusRootBranch q 5)) *
          restartFourDeltaScalar q z := by ring
    _ = restartFourPArithmeticValue z * restartFourQArithmeticValue q z -
          restartFourC := heval.symm

lemma restartFourDirectVC_eq_arithmetic (q : ℝ) (g : Fin 2) :
    restartFourDirectVC q g =
      restartFourVCArithmetic (restartFourExternalScalar q g) := by
  simp [restartFourDirectVC, restartFourVCArithmetic,
    restartFourPArithmeticValue, restartFourPScalar,
    restartFourPRoot, Fin.prod_univ_succ]
  ring

lemma restartFourDirectNumeratorValue_eq_arithmetic
    (q a : ℝ) (g : Fin 2) (z : ℝ) :
    restartFourDirectNumeratorValue q a g z =
      restartFourNumeratorArithmetic q a
        (restartFourMinusRootBranch q 0)
        (restartFourMinusRootBranch q 1)
        (restartFourMinusRootBranch q 3)
        (restartFourMinusRootBranch q 4)
        (restartFourMinusRootBranch q 6)
        (restartFourMinusRootBranch q 7)
        (restartFourExternalScalar q g) z := by
  simp only [restartFourDirectNumeratorValue,
    restartFourNumeratorArithmetic, restartFourDeltaScalar_eq_arithmetic,
    restartFourPScalar_eq_arithmetic, restartFourQScalar_eq_arithmetic,
    restartFourDirectVC_eq_arithmetic,
    restartFourDirectNormal_eq_arithmetic]

lemma restartFourDirectTangentRate_eq_arithmetic
    (q a : ℝ) (h g : Fin 2) :
    restartFourDirectTangentRate q a h g =
      restartFourTangentRateArithmetic q a
        (restartFourMinusRootBranch q 0)
        (restartFourMinusRootBranch q 1)
        (restartFourMinusRootBranch q 3)
        (restartFourMinusRootBranch q 4)
        (restartFourMinusRootBranch q 6)
        (restartFourMinusRootBranch q 7)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) := by
  simp [restartFourDirectTangentRate, restartFourTangentRateArithmetic,
    restartFourDirectTangentVector,
    restartFourDirectNumeratorValue_eq_arithmetic,
    restartFourDeltaScalar_eq_arithmetic,
    restartFourDirectVC_eq_arithmetic]

lemma restartFourCriticalDirectionalRate_eq_arithmetic
    (q a : ℝ) (h : Fin 2) :
    restartFourCriticalDirectionalRate q a h =
      restartFourDirectionalRateArithmetic q a
        (restartFourMinusRootBranch q 0)
        (restartFourMinusRootBranch q 1)
        (restartFourMinusRootBranch q 3)
        (restartFourMinusRootBranch q 4)
        (restartFourMinusRootBranch q 6)
        (restartFourMinusRootBranch q 7)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q h) := by
  simp [restartFourCriticalDirectionalRate,
    restartFourCriticalDirection, restartFourDirectionalRateArithmetic,
    restartFourDirectTangentRate_eq_arithmetic,
    restartFourDirectNormal_eq_arithmetic, Fin.sum_univ_two]
  ring

lemma restartFourCriticalResidual_eq_arithmetic (q a : ℝ) :
    restartFourCriticalResidual q a =
      restartFourResidualArithmetic q a
        (restartFourMinusRootBranch q 0)
        (restartFourMinusRootBranch q 1)
        (restartFourMinusRootBranch q 3)
        (restartFourMinusRootBranch q 4)
        (restartFourMinusRootBranch q 6)
        (restartFourMinusRootBranch q 7)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  simp [restartFourCriticalResidual,
    restartFourCriticalDirectionalRate_eq_arithmetic,
    restartFourResidualArithmetic]

private def restartFourAffine (lo hi t : ℝ) : ℝ :=
  lo + (hi - lo) * t

private lemma restartFourAffine_normalize
    {lo hi y : ℝ} (hlohi : lo < hi) (hy : y ∈ Icc lo hi) :
    let t := (y - lo) / (hi - lo)
    t ∈ Icc (0 : ℝ) 1 ∧ restartFourAffine lo hi t = y := by
  dsimp only
  constructor
  · constructor
    · exact div_nonneg (sub_nonneg.mpr hy.1)
        (sub_nonneg.mpr hlohi.le)
    · rw [div_le_one (sub_pos.mpr hlohi)]
      linarith [hy.2]
  · unfold restartFourAffine
    field_simp [sub_ne_zero.mpr hlohi.ne']
    ring

private theorem restartFourCritical_normalZeroNeg_raw
    : ∀ uq ∈ Icc (0 : ℝ) 1,
      ∀ ua ∈ Icc (0 : ℝ) 1,
      ∀ ux ∈ Icc (0 : ℝ) 1,
      restartFourNormalCrossArithmetic
          (restartFourAffine
            (-1851888497035 / 1000000000000 : ℝ)
            (-1851888497033 / 1000000000000 : ℝ) uq)
          (restartFourAffine
            (2952193 / 10000000 : ℝ)
            (29521955 / 100000000 : ℝ) ua)
          (restartFourAffine
            (-5005911073587099 / 2147483648000000 : ℝ)
            (-2502955536793543 / 1073741824000000 : ℝ) ux) ≤
        (-400 : ℚ) := by
  simp only [restartFourNormalCrossArithmetic, restartFourPArithmeticValue,
    restartFourQArithmeticValue, restartFourAffine]
  checked_multivariate_bound (trust := kernel)

private theorem restartFourCritical_normalOnePos_raw
    : ∀ uq ∈ Icc (0 : ℝ) 1,
      ∀ ua ∈ Icc (0 : ℝ) 1,
      ∀ ux ∈ Icc (0 : ℝ) 1,
      (300 : ℚ) ≤ restartFourNormalCrossArithmetic
          (restartFourAffine
            (-1851888497035 / 1000000000000 : ℝ)
            (-1851888497033 / 1000000000000 : ℝ) uq)
          (restartFourAffine
            (2952193 / 10000000 : ℝ)
            (29521955 / 100000000 : ℝ) ua)
          (restartFourAffine
            (4705817969910359 / 2147483648000000 : ℝ)
            (117645449247759 / 53687091200000 : ℝ) ux) := by
  simp only [restartFourNormalCrossArithmetic, restartFourPArithmeticValue,
    restartFourQArithmeticValue, restartFourAffine]
  checked_multivariate_bound (trust := kernel)

macro "restart_four_numerator_certificate" : tactic =>
  `(tactic| simp only [restartFourNumeratorPlusArithmetic,
      restartFourPScaledKernelArithmetic,
      restartFourQScaledKernelPlusArithmetic,
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaQuotientArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourVCArithmetic,
      restartFourPArithmeticValue,
      restartFourQArithmeticValue,
      restartFourReducedBase,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

private theorem restartFourCritical_lower_numerator00_lower_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (2952193 / 10000000 : ℝ) h0 h1 x 0 ∈ Icc
      (-229452000849 / 100000 : ℝ)
      (-229452000841 / 100000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_lower_numerator01_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (2952193 / 10000000 : ℝ) h0 h1 x 1 ∈ Icc
      (515233326627 / 100000 : ℝ)
      (515233326630 / 100000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_lower_numerator10_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (2952193 / 10000000 : ℝ) h0 h1 x 0 ∈ Icc
      (-15824416834 / 100000000 : ℝ)
      (-15824416832 / 100000000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_lower_numerator11_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (2952193 / 10000000 : ℝ) h0 h1 x 1 ∈ Icc
      (7513790249 / 100000000 : ℝ)
      (7513790250 / 100000000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_upper_numerator00_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (29521955 / 100000000 : ℝ) h0 h1 x 0 ∈ Icc
      (-229452048320 / 100000 : ℝ)
      (-229452048310 / 100000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_upper_numerator01_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (29521955 / 100000000 : ℝ) h0 h1 x 1 ∈ Icc
      (515233432773 / 100000 : ℝ)
      (515233432776 / 100000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_upper_numerator10_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (29521955 / 100000000 : ℝ) h0 h1 x 0 ∈ Icc
      (-15824414926 / 100000000 : ℝ)
      (-15824414924 / 100000000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_upper_numerator11_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusArithmetic q
        (29521955 / 100000000 : ℝ) h0 h1 x 1 ∈ Icc
      (7513789190 / 100000000 : ℝ)
      (7513789192 / 100000000 : ℝ) := by
  restart_four_numerator_certificate

private theorem restartFourCritical_residualLower_fromCells_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ n00 ∈ Icc
      (-229452000849 / 100000 : ℝ)
      (-229452000841 / 100000 : ℝ),
    ∀ n01 ∈ Icc
      (515233326627 / 100000 : ℝ)
      (515233326630 / 100000 : ℝ),
    ∀ n10 ∈ Icc
      (-15824416834 / 100000000 : ℝ)
      (-15824416832 / 100000000 : ℝ),
    ∀ n11 ∈ Icc
      (7513790249 / 100000000 : ℝ)
      (7513790250 / 100000000 : ℝ),
    (1 / 100 : ℚ) ≤
      restartFourResidualFromCellsArithmetic q
        (2952193 / 10000000 : ℝ) h0 h1 x0 x1 n00 n01 n10 n11 := by
  simp only [restartFourResidualFromCellsArithmetic,
    restartFourEndpointLinearArithmetic,
    restartFourDeltaQuotientArithmetic,
    restartFourDeltaPlusArithmetic,
    restartFourDirectNormalPlusArithmetic,
    restartFourPArithmeticValue,
    restartFourQArithmeticValue,
    restartFourC]
  checked_multivariate_bound (trust := kernel)

private theorem restartFourCritical_residualUpper_fromCells_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ n00 ∈ Icc
      (-229452048320 / 100000 : ℝ)
      (-229452048310 / 100000 : ℝ),
    ∀ n01 ∈ Icc
      (515233432773 / 100000 : ℝ)
      (515233432776 / 100000 : ℝ),
    ∀ n10 ∈ Icc
      (-15824414926 / 100000000 : ℝ)
      (-15824414924 / 100000000 : ℝ),
    ∀ n11 ∈ Icc
      (7513789190 / 100000000 : ℝ)
      (7513789192 / 100000000 : ℝ),
    restartFourResidualFromCellsArithmetic q
        (29521955 / 100000000 : ℝ) h0 h1 x0 x1 n00 n01 n10 n11 ≤
      (-1 / 100 : ℚ) := by
  simp only [restartFourResidualFromCellsArithmetic,
    restartFourEndpointLinearArithmetic,
    restartFourDeltaQuotientArithmetic,
    restartFourDeltaPlusArithmetic,
    restartFourDirectNormalPlusArithmetic,
    restartFourPArithmeticValue,
    restartFourQArithmeticValue,
    restartFourC]
  checked_multivariate_bound (trust := kernel)

theorem restartFourCritical_residualLower_plus_certified
    {q h0 h1 x0 x1 : ℝ}
    (hq : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    (1 / 100 : ℚ) ≤ restartFourResidualPlusArithmetic q
      (2952193 / 10000000 : ℝ) h0 h1 x0 x1 := by
  rw [restartFourResidualPlus_eq_reducedArithmetic,
    restartFourResidualReduced_eq_fromCellsArithmetic]
  exact restartFourCritical_residualLower_fromCells_raw
    q hq h0 hh0 h1 hh1 x0 hx0 x1 hx1
    _ (restartFourCritical_lower_numerator00_lower_raw q hq h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_lower_numerator01_raw q hq h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_lower_numerator10_raw q hq h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_lower_numerator11_raw q hq h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCritical_residualUpper_plus_certified
    {q h0 h1 x0 x1 : ℝ}
    (hq : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourResidualPlusArithmetic q
      (29521955 / 100000000 : ℝ) h0 h1 x0 x1 ≤ (-1 / 100 : ℚ) := by
  rw [restartFourResidualPlus_eq_reducedArithmetic,
    restartFourResidualReduced_eq_fromCellsArithmetic]
  exact restartFourCritical_residualUpper_fromCells_raw
    q hq h0 hh0 h1 hh1 x0 hx0 x1 hx1
    _ (restartFourCritical_upper_numerator00_raw q hq h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_upper_numerator01_raw q hq h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_upper_numerator10_raw q hq h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_upper_numerator11_raw q hq h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCritical_normalZeroNeg_certified
    (q : ℝ) (hq : q ∈ restartFourQInterval)
    (a : ℝ) (ha : a ∈ restartFourAlphaInterval) :
    restartFourDirectNormal q a 0 < 0 := by
  have hx := (restartFourPlusRootBranch_spec hq
    (restartFourExternalIndex 0)).1
  rw [restartFourDirectNormal_eq_arithmetic]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hx' : restartFourExternalScalar q 0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ) := by
    have hx' := hx
    simp [restartFourPlusRootCollar,
      restartFourExternalIndex, Matrix.cons_val_zero,
      restartFourPlusRootLower, restartFourPlusRootUpper,
      Matrix.cons_val_one] at hx'
    simpa [restartFourExternalScalar, restartFourExternalIndex] using
      ⟨hx'.1.le, hx'.2.le⟩
  let x := restartFourExternalScalar q 0
  let uq := (q - (-1851888497035 / 1000000000000 : ℝ)) /
    ((-1851888497033 / 1000000000000 : ℝ) -
      (-1851888497035 / 1000000000000 : ℝ))
  let ua := (a - (2952193 / 10000000 : ℝ)) /
    ((29521955 / 100000000 : ℝ) - (2952193 / 10000000 : ℝ))
  let ux := (x - (-5005911073587099 / 2147483648000000 : ℝ)) /
    ((-2502955536793543 / 1073741824000000 : ℝ) -
      (-5005911073587099 / 2147483648000000 : ℝ))
  have huq := restartFourAffine_normalize (y := q) (by norm_num) hq'
  have hua := restartFourAffine_normalize (y := a) (by norm_num) ha'
  have hux := restartFourAffine_normalize (y := x) (by norm_num) hx'
  have hcrossLe : restartFourNormalCrossArithmetic q a x ≤ (-400 : ℚ) := by
    have hraw := restartFourCritical_normalZeroNeg_raw
      uq (by simpa [uq] using huq.1)
      ua (by simpa [ua] using hua.1)
      ux (by simpa [ux] using hux.1)
    rw [show restartFourAffine
          (-1851888497035 / 1000000000000 : ℝ)
          (-1851888497033 / 1000000000000 : ℝ) uq = q by
            simpa [uq] using huq.2,
      show restartFourAffine
          (2952193 / 10000000 : ℝ)
          (29521955 / 100000000 : ℝ) ua = a by
            simpa [ua] using hua.2,
      show restartFourAffine
          (-5005911073587099 / 2147483648000000 : ℝ)
          (-2502955536793543 / 1073741824000000 : ℝ) ux = x by
            simpa [ux] using hux.2] at hraw
    exact hraw
  have hcross : restartFourNormalCrossArithmetic q a x < 0 := by
    norm_num at hcrossLe ⊢
    linarith
  have hPa : 0 < restartFourPArithmeticValue a := by
    unfold restartFourPArithmeticValue
    have h0 : 0 < a - (-3812196375334383 / 1000000000000000 : ℝ) := by
      norm_num at ha' ⊢
      linarith
    have h1 : 0 < a - (-3408184613601878 / 10000000000000000 : ℝ) := by
      norm_num at ha' ⊢
      linarith
    have h2 : a - (15054785540322202 / 10000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    have h3 : a - (2190808973956946 / 1000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) h3
  have hQa : 0 < restartFourQArithmeticValue q a := by
    unfold restartFourQArithmeticValue
    have h0 : 0 < a - q := by
      norm_num at hq' ha' ⊢
      linarith
    have h1 : 0 < a - (-23304189906225 / 10000000000000 : ℝ) := by
      norm_num at ha' ⊢
      linarith
    have h2 : a - (6733921795528344 / 10000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    have h3 : a - (4323444838404325 / 1000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) h3
  have hPx : restartFourPArithmeticValue x < 0 := by
    unfold restartFourPArithmeticValue
    have h0 : 0 < x - (-3812196375334383 / 1000000000000000 : ℝ) := by
      norm_num at hx' ⊢
      linarith
    have h1 : x - (-3408184613601878 / 10000000000000000 : ℝ) < 0 := by
      norm_num at hx' ⊢
      linarith
    have h2 : x - (15054785540322202 / 10000000000000000 : ℝ) < 0 := by
      norm_num at hx' ⊢
      linarith
    have h3 : x - (2190808973956946 / 1000000000000000 : ℝ) < 0 := by
      norm_num at hx' ⊢
      linarith
    exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) h2) h3
  have hxa : x - a < 0 := by
    norm_num at hx' ha' ⊢
    linarith
  have hdiff :
      restartFourPArithmeticValue x / restartFourPArithmeticValue a -
          restartFourQArithmeticValue q x / restartFourQArithmeticValue q a =
        restartFourNormalCrossArithmetic q a x /
          (restartFourPArithmeticValue a * restartFourQArithmeticValue q a) := by
    unfold restartFourNormalCrossArithmetic
    field_simp [ne_of_gt hPa, ne_of_gt hQa]
  change restartFourDirectNormalArithmetic q a x < 0
  rw [restartFourDirectNormalArithmetic, hdiff]
  exact mul_neg_of_pos_of_neg
    (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hPx) hxa)
    (div_neg_of_neg_of_pos hcross (mul_pos hPa hQa))

theorem restartFourCritical_normalOnePos_certified
    (q : ℝ) (hq : q ∈ restartFourQInterval)
    (a : ℝ) (ha : a ∈ restartFourAlphaInterval) :
    0 < restartFourDirectNormal q a 1 := by
  have hx := (restartFourPlusRootBranch_spec hq
    (restartFourExternalIndex 1)).1
  rw [restartFourDirectNormal_eq_arithmetic]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hx' : restartFourExternalScalar q 1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ) := by
    have hx' := hx
    simp [restartFourPlusRootCollar,
      restartFourExternalIndex, Matrix.cons_val_zero,
      restartFourPlusRootLower, restartFourPlusRootUpper,
      Matrix.cons_val_one] at hx'
    simpa [restartFourExternalScalar, restartFourExternalIndex] using
      ⟨hx'.1.le, hx'.2.le⟩
  let x := restartFourExternalScalar q 1
  let uq := (q - (-1851888497035 / 1000000000000 : ℝ)) /
    ((-1851888497033 / 1000000000000 : ℝ) -
      (-1851888497035 / 1000000000000 : ℝ))
  let ua := (a - (2952193 / 10000000 : ℝ)) /
    ((29521955 / 100000000 : ℝ) - (2952193 / 10000000 : ℝ))
  let ux := (x - (4705817969910359 / 2147483648000000 : ℝ)) /
    ((117645449247759 / 53687091200000 : ℝ) -
      (4705817969910359 / 2147483648000000 : ℝ))
  have huq := restartFourAffine_normalize (y := q) (by norm_num) hq'
  have hua := restartFourAffine_normalize (y := a) (by norm_num) ha'
  have hux := restartFourAffine_normalize (y := x) (by norm_num) hx'
  have hcrossGe : (300 : ℚ) ≤ restartFourNormalCrossArithmetic q a x := by
    have hraw := restartFourCritical_normalOnePos_raw
      uq (by simpa [uq] using huq.1)
      ua (by simpa [ua] using hua.1)
      ux (by simpa [ux] using hux.1)
    rw [show restartFourAffine
          (-1851888497035 / 1000000000000 : ℝ)
          (-1851888497033 / 1000000000000 : ℝ) uq = q by
            simpa [uq] using huq.2,
      show restartFourAffine
          (2952193 / 10000000 : ℝ)
          (29521955 / 100000000 : ℝ) ua = a by
            simpa [ua] using hua.2,
      show restartFourAffine
          (4705817969910359 / 2147483648000000 : ℝ)
          (117645449247759 / 53687091200000 : ℝ) ux = x by
            simpa [ux] using hux.2] at hraw
    exact hraw
  have hcross : 0 < restartFourNormalCrossArithmetic q a x := by
    norm_num at hcrossGe ⊢
    linarith
  have hPa : 0 < restartFourPArithmeticValue a := by
    unfold restartFourPArithmeticValue
    have h0 : 0 < a - (-3812196375334383 / 1000000000000000 : ℝ) := by
      norm_num at ha' ⊢
      linarith
    have h1 : 0 < a - (-3408184613601878 / 10000000000000000 : ℝ) := by
      norm_num at ha' ⊢
      linarith
    have h2 : a - (15054785540322202 / 10000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    have h3 : a - (2190808973956946 / 1000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) h3
  have hQa : 0 < restartFourQArithmeticValue q a := by
    unfold restartFourQArithmeticValue
    have h0 : 0 < a - q := by
      norm_num at hq' ha' ⊢
      linarith
    have h1 : 0 < a - (-23304189906225 / 10000000000000 : ℝ) := by
      norm_num at ha' ⊢
      linarith
    have h2 : a - (6733921795528344 / 10000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    have h3 : a - (4323444838404325 / 1000000000000000 : ℝ) < 0 := by
      norm_num at ha' ⊢
      linarith
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) h3
  have hPx : 0 < restartFourPArithmeticValue x := by
    unfold restartFourPArithmeticValue
    have h0 : 0 < x - (-3812196375334383 / 1000000000000000 : ℝ) := by
      norm_num at hx' ⊢
      linarith
    have h1 : 0 < x - (-3408184613601878 / 10000000000000000 : ℝ) := by
      norm_num at hx' ⊢
      linarith
    have h2 : 0 < x - (15054785540322202 / 10000000000000000 : ℝ) := by
      norm_num at hx' ⊢
      linarith
    have h3 : 0 < x - (2190808973956946 / 1000000000000000 : ℝ) := by
      norm_num at hx' ⊢
      linarith
    exact mul_pos (mul_pos (mul_pos h0 h1) h2) h3
  have hxa : 0 < x - a := by
    norm_num at hx' ha' ⊢
    linarith
  have hdiff :
      restartFourPArithmeticValue x / restartFourPArithmeticValue a -
          restartFourQArithmeticValue q x / restartFourQArithmeticValue q a =
        restartFourNormalCrossArithmetic q a x /
          (restartFourPArithmeticValue a * restartFourQArithmeticValue q a) := by
    unfold restartFourNormalCrossArithmetic
    field_simp [ne_of_gt hPa, ne_of_gt hQa]
  change 0 < restartFourDirectNormalArithmetic q a x
  rw [restartFourDirectNormalArithmetic, hdiff]
  exact mul_pos
    (div_pos (mul_pos (by norm_num) hPx) hxa)
    (div_pos hcross (mul_pos hPa hQa))

end

end ProofProject
