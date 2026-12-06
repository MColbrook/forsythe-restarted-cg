module

public import ProofProject.SixNodeActualCurvatureResponseBridge

@[expose] public section


/-!
# Explicit separated roots of a monic quadratic

The two free coefficients of the recovered six-node quadratic are part of
the local factor coordinates.  On the positive-discriminant region its two
labelled roots are therefore given by the ordinary quadratic formula.  This
module packages that formula and its smoothness, so later return-map
arguments can distinguish evaluation at the old root from evaluation at the
moved root.
-/

namespace ProofProject

noncomputable section

/-- Discriminant of the monic quadratic `X² + k 1 * X + k 0`. -/
def sixNodeQuadraticDiscriminant (k : Fin 2 → ℝ) : ℝ :=
  k 1 ^ 2 - 4 * k 0

/-- The smaller quadratic-formula root. -/
def sixNodeLowerRootOfCoefficients (k : Fin 2 → ℝ) : ℝ :=
  (-k 1 - Real.sqrt (sixNodeQuadraticDiscriminant k)) / 2

/-- The larger quadratic-formula root. -/
def sixNodeUpperRootOfCoefficients (k : Fin 2 → ℝ) : ℝ :=
  (-k 1 + Real.sqrt (sixNodeQuadraticDiscriminant k)) / 2

@[simp]
theorem sixNode_factoredMonicQuadratic_coeff_zero (rho sigma : ℝ) :
    ((Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)).coeff 0 = rho * sigma := by
  simp

@[simp]
theorem sixNode_factoredMonicQuadratic_coeff_one (rho sigma : ℝ) :
    ((Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)).coeff 1 = -(rho + sigma) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]
  ring

@[simp]
theorem sixNodeLowerRoot_add_upperRoot (k : Fin 2 → ℝ) :
    sixNodeLowerRootOfCoefficients k +
        sixNodeUpperRootOfCoefficients k = -k 1 := by
  simp [sixNodeLowerRootOfCoefficients, sixNodeUpperRootOfCoefficients]
  ring

@[simp]
theorem sixNodeUpperRoot_sub_lowerRoot (k : Fin 2 → ℝ) :
    sixNodeUpperRootOfCoefficients k -
        sixNodeLowerRootOfCoefficients k =
      Real.sqrt (sixNodeQuadraticDiscriminant k) := by
  simp [sixNodeLowerRootOfCoefficients, sixNodeUpperRootOfCoefficients]
  ring

/-- On the nonnegative-discriminant region the lower formula is a root. -/
theorem sixNodeLowerRootOfCoefficients_equation
    {k : Fin 2 → ℝ} (hdisc : 0 ≤ sixNodeQuadraticDiscriminant k) :
    sixNodeLowerRootOfCoefficients k ^ 2 +
        k 1 * sixNodeLowerRootOfCoefficients k + k 0 = 0 := by
  have hsqrt : Real.sqrt (sixNodeQuadraticDiscriminant k) ^ 2 =
      sixNodeQuadraticDiscriminant k := Real.sq_sqrt hdisc
  unfold sixNodeLowerRootOfCoefficients
  dsimp [sixNodeQuadraticDiscriminant] at hsqrt ⊢
  nlinarith

/-- On the nonnegative-discriminant region the upper formula is a root. -/
theorem sixNodeUpperRootOfCoefficients_equation
    {k : Fin 2 → ℝ} (hdisc : 0 ≤ sixNodeQuadraticDiscriminant k) :
    sixNodeUpperRootOfCoefficients k ^ 2 +
        k 1 * sixNodeUpperRootOfCoefficients k + k 0 = 0 := by
  have hsqrt : Real.sqrt (sixNodeQuadraticDiscriminant k) ^ 2 =
      sixNodeQuadraticDiscriminant k := Real.sq_sqrt hdisc
  unfold sixNodeUpperRootOfCoefficients
  dsimp [sixNodeQuadraticDiscriminant] at hsqrt ⊢
  nlinarith

/-- The formula recovers the labelled lower root from the two coefficients
of `(X-rho)(X-sigma)`. -/
theorem sixNodeLowerRootOfCoefficients_eq
    {k : Fin 2 → ℝ} {rho sigma : ℝ}
    (hk0 : k 0 = rho * sigma)
    (hk1 : k 1 = -(rho + sigma))
    (hrs : rho < sigma) :
    sixNodeLowerRootOfCoefficients k = rho := by
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hdisc : sixNodeQuadraticDiscriminant k = (sigma - rho) ^ 2 := by
    simp [sixNodeQuadraticDiscriminant, hk0, hk1]
    ring
  rw [sixNodeLowerRootOfCoefficients, hdisc, Real.sqrt_sq_eq_abs,
    abs_of_pos hgap, hk1]
  ring

/-- The formula recovers the labelled upper root from the same data. -/
theorem sixNodeUpperRootOfCoefficients_eq
    {k : Fin 2 → ℝ} {rho sigma : ℝ}
    (hk0 : k 0 = rho * sigma)
    (hk1 : k 1 = -(rho + sigma))
    (hrs : rho < sigma) :
    sixNodeUpperRootOfCoefficients k = sigma := by
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hdisc : sixNodeQuadraticDiscriminant k = (sigma - rho) ^ 2 := by
    simp [sixNodeQuadraticDiscriminant, hk0, hk1]
    ring
  rw [sixNodeUpperRootOfCoefficients, hdisc, Real.sqrt_sq_eq_abs,
    abs_of_pos hgap, hk1]
  ring

/-- The explicit lower root is smooth wherever the discriminant is
nonzero.  Later applications use a strictly positive discriminant. -/
theorem contDiffAt_sixNodeLowerRootOfCoefficients
    {k : Fin 2 → ℝ} (hdisc : sixNodeQuadraticDiscriminant k ≠ 0) :
    ContDiffAt ℝ ⊤ sixNodeLowerRootOfCoefficients k := by
  have h0 : ContDiffAt ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) k :=
    contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 k
  have h1 : ContDiffAt ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 1) k :=
    contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 k
  have h4 : ContDiffAt ℝ ⊤ (fun _ : Fin 2 → ℝ ↦ (4 : ℝ)) k :=
    contDiffAt_const
  have hd : ContDiffAt ℝ ⊤ sixNodeQuadraticDiscriminant k := by
    unfold sixNodeQuadraticDiscriminant
    exact (h1.pow 2).sub (h4.mul h0)
  unfold sixNodeLowerRootOfCoefficients
  exact (h1.neg.sub (hd.sqrt hdisc)).div_const (2 : ℝ)

/-- The explicit upper root is smooth on the same region. -/
theorem contDiffAt_sixNodeUpperRootOfCoefficients
    {k : Fin 2 → ℝ} (hdisc : sixNodeQuadraticDiscriminant k ≠ 0) :
    ContDiffAt ℝ ⊤ sixNodeUpperRootOfCoefficients k := by
  have h0 : ContDiffAt ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) k :=
    contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 k
  have h1 : ContDiffAt ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 1) k :=
    contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 k
  have h4 : ContDiffAt ℝ ⊤ (fun _ : Fin 2 → ℝ ↦ (4 : ℝ)) k :=
    contDiffAt_const
  have hd : ContDiffAt ℝ ⊤ sixNodeQuadraticDiscriminant k := by
    unfold sixNodeQuadraticDiscriminant
    exact (h1.pow 2).sub (h4.mul h0)
  unfold sixNodeUpperRootOfCoefficients
  exact (h1.neg.add (hd.sqrt hdisc)).div_const (2 : ℝ)

/-! ## First motion of the separated roots -/

/-- Directional derivative of the lower labelled root.  The numerator is
the evaluation at `rho` of the affine first variation of the monic
quadratic. -/
theorem hasDerivAt_sixNodeLowerRootOfCoefficients_line
    {k dk : Fin 2 → ℝ} {rho sigma : ℝ}
    (hk0 : k 0 = rho * sigma)
    (hk1 : k 1 = -(rho + sigma))
    (hrs : rho < sigma) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeLowerRootOfCoefficients (k + s • dk))
      ((dk 1 * rho + dk 0) / (sigma - rho)) 0 := by
  let f0 : ℝ → ℝ := fun s ↦ k 0 + s * dk 0
  let f1 : ℝ → ℝ := fun s ↦ k 1 + s * dk 1
  let d : ℝ → ℝ := f1 ^ 2 - fun s ↦ 4 * f0 s
  change HasDerivAt
    (fun s : ℝ ↦ (-f1 s - Real.sqrt (d s)) / 2)
    ((dk 1 * rho + dk 0) / (sigma - rho)) 0
  have h0 : HasDerivAt f0 (dk 0) 0 := by
    simpa only [f0, id_eq, one_mul] using
      ((hasDerivAt_id (𝕜 := ℝ) (x := 0)).mul_const (dk 0)).const_add (k 0)
  have h1 : HasDerivAt f1 (dk 1) 0 := by
    simpa only [f1, id_eq, one_mul] using
      ((hasDerivAt_id (𝕜 := ℝ) (x := 0)).mul_const (dk 1)).const_add (k 1)
  have hd : HasDerivAt
      d
      (2 * k 1 * dk 1 - 4 * dk 0) 0 := by
    simpa only [d, f0, f1, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, one_mul, id_eq, zero_mul, add_zero] using
      (h1.pow 2).sub (h0.const_mul (4 : ℝ))
  have hdisc : d 0 = (sigma - rho) ^ 2 := by
    simp [d, f0, f1, hk0, hk1]
    ring
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hdiscNe : d 0 ≠ 0 := by
    rw [hdisc]
    positivity
  have hsqrt := hd.sqrt hdiscNe
  have hraw := (h1.neg.sub hsqrt).div_const (2 : ℝ)
  have hderiv :
      (-dk 1 -
          (2 * k 1 * dk 1 - 4 * dk 0) /
            (2 * Real.sqrt (d 0))) / 2 =
        (dk 1 * rho + dk 0) / (sigma - rho) := by
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_pos hgap]
    rw [hk1]
    field_simp [ne_of_gt hgap, sub_ne_zero.mpr hrs.ne,
      sub_ne_zero.mpr hrs.ne.symm]
    ring
  rw [← hderiv]
  exact hraw

/-- In particular, a first variation vanishing at the lower root produces
no first-order motion of that root. -/
theorem hasDerivAt_sixNodeLowerRootOfCoefficients_line_eq_zero
    {k dk : Fin 2 → ℝ} {rho sigma : ℝ}
    (hk0 : k 0 = rho * sigma)
    (hk1 : k 1 = -(rho + sigma))
    (hrs : rho < sigma)
    (hvanish : dk 1 * rho + dk 0 = 0) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeLowerRootOfCoefficients (k + s • dk))
      0 0 := by
  simpa [hvanish] using
    (hasDerivAt_sixNodeLowerRootOfCoefficients_line
      (dk := dk) hk0 hk1 hrs)

/-- Directional derivative of the upper labelled root. -/
theorem hasDerivAt_sixNodeUpperRootOfCoefficients_line
    {k dk : Fin 2 → ℝ} {rho sigma : ℝ}
    (hk0 : k 0 = rho * sigma)
    (hk1 : k 1 = -(rho + sigma))
    (hrs : rho < sigma) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeUpperRootOfCoefficients (k + s • dk))
      ((dk 1 * sigma + dk 0) / (rho - sigma)) 0 := by
  let f0 : ℝ → ℝ := fun s ↦ k 0 + s * dk 0
  let f1 : ℝ → ℝ := fun s ↦ k 1 + s * dk 1
  let d : ℝ → ℝ := f1 ^ 2 - fun s ↦ 4 * f0 s
  change HasDerivAt
    (fun s : ℝ ↦ (-f1 s + Real.sqrt (d s)) / 2)
    ((dk 1 * sigma + dk 0) / (rho - sigma)) 0
  have h0 : HasDerivAt f0 (dk 0) 0 := by
    simpa only [f0, id_eq, one_mul] using
      ((hasDerivAt_id (𝕜 := ℝ) (x := 0)).mul_const (dk 0)).const_add (k 0)
  have h1 : HasDerivAt f1 (dk 1) 0 := by
    simpa only [f1, id_eq, one_mul] using
      ((hasDerivAt_id (𝕜 := ℝ) (x := 0)).mul_const (dk 1)).const_add (k 1)
  have hd : HasDerivAt d
      (2 * k 1 * dk 1 - 4 * dk 0) 0 := by
    simpa only [d, f0, f1, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, one_mul, id_eq, zero_mul, add_zero] using
      (h1.pow 2).sub (h0.const_mul (4 : ℝ))
  have hdisc : d 0 = (sigma - rho) ^ 2 := by
    simp [d, f0, f1, hk0, hk1]
    ring
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hdiscNe : d 0 ≠ 0 := by
    rw [hdisc]
    positivity
  have hsqrt := hd.sqrt hdiscNe
  have hraw := (h1.neg.add hsqrt).div_const (2 : ℝ)
  have hderiv :
      (-dk 1 +
          (2 * k 1 * dk 1 - 4 * dk 0) /
            (2 * Real.sqrt (d 0))) / 2 =
        (dk 1 * sigma + dk 0) / (rho - sigma) := by
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_pos hgap]
    rw [hk1]
    field_simp [ne_of_gt hgap, sub_ne_zero.mpr hrs.ne,
      sub_ne_zero.mpr hrs.ne.symm]
    ring
  rw [← hderiv]
  exact hraw

/-- A first variation vanishing at the upper root produces no first-order
motion of that root. -/
theorem hasDerivAt_sixNodeUpperRootOfCoefficients_line_eq_zero
    {k dk : Fin 2 → ℝ} {rho sigma : ℝ}
    (hk0 : k 0 = rho * sigma)
    (hk1 : k 1 = -(rho + sigma))
    (hrs : rho < sigma)
    (hvanish : dk 1 * sigma + dk 0 = 0) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeUpperRootOfCoefficients (k + s • dk))
      0 0 := by
  simpa [hvanish] using
    (hasDerivAt_sixNodeUpperRootOfCoefficients_line
      (dk := dk) hk0 hk1 hrs)

/-- Chain-rule form of the lower-root derivative for an arbitrary
coefficient curve. -/
theorem HasDerivAt.sixNodeLowerRootOfCoefficients
    {c : ℝ → (Fin 2 → ℝ)} {dc : Fin 2 → ℝ} {x rho sigma : ℝ}
    (hc : HasDerivAt c dc x)
    (hk0 : c x 0 = rho * sigma)
    (hk1 : c x 1 = -(rho + sigma))
    (hrs : rho < sigma) :
    HasDerivAt (fun s ↦ sixNodeLowerRootOfCoefficients (c s))
      ((dc 1 * rho + dc 0) / (sigma - rho)) x := by
  have hdisc : sixNodeQuadraticDiscriminant (c x) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (c x) =
        (sigma - rho) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hrootDiff : DifferentiableAt ℝ
      ProofProject.sixNodeLowerRootOfCoefficients (c x) :=
    (contDiffAt_sixNodeLowerRootOfCoefficients (k := c x) hdisc).differentiableAt
      (by simp)
  have hcomp := hrootDiff.hasFDerivAt.comp_hasDerivAt x hc
  have hrootDiff' : DifferentiableAt ℝ
      ProofProject.sixNodeLowerRootOfCoefficients
      (sixNodeCoordinateLine (c x) dc 0) := by
    simpa [sixNodeCoordinateLine] using hrootDiff
  have hlineChainRaw := hrootDiff'.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_sixNodeCoordinateLine (c x) dc)
  have hlineChain : HasDerivAt
      (fun s : ℝ ↦ ProofProject.sixNodeLowerRootOfCoefficients (c x + s • dc))
      ((fderiv ℝ ProofProject.sixNodeLowerRootOfCoefficients (c x)) dc) 0 := by
    simpa [Function.comp_def, sixNodeCoordinateLine] using hlineChainRaw
  have hlineExact := hasDerivAt_sixNodeLowerRootOfCoefficients_line
    (k := c x) (dk := dc) hk0 hk1 hrs
  have hderiv :
      (fderiv ℝ ProofProject.sixNodeLowerRootOfCoefficients (c x)) dc =
      (dc 1 * rho + dc 0) / (sigma - rho) :=
    hlineChain.unique hlineExact
  simpa [Function.comp_def, hderiv] using hcomp

/-- Chain-rule form of the upper-root derivative for an arbitrary
coefficient curve. -/
theorem HasDerivAt.sixNodeUpperRootOfCoefficients
    {c : ℝ → (Fin 2 → ℝ)} {dc : Fin 2 → ℝ} {x rho sigma : ℝ}
    (hc : HasDerivAt c dc x)
    (hk0 : c x 0 = rho * sigma)
    (hk1 : c x 1 = -(rho + sigma))
    (hrs : rho < sigma) :
    HasDerivAt (fun s ↦ sixNodeUpperRootOfCoefficients (c s))
      ((dc 1 * sigma + dc 0) / (rho - sigma)) x := by
  have hdisc : sixNodeQuadraticDiscriminant (c x) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (c x) =
        (sigma - rho) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hrootDiff : DifferentiableAt ℝ
      ProofProject.sixNodeUpperRootOfCoefficients (c x) :=
    (contDiffAt_sixNodeUpperRootOfCoefficients (k := c x) hdisc).differentiableAt
      (by simp)
  have hcomp := hrootDiff.hasFDerivAt.comp_hasDerivAt x hc
  have hrootDiff' : DifferentiableAt ℝ
      ProofProject.sixNodeUpperRootOfCoefficients
      (sixNodeCoordinateLine (c x) dc 0) := by
    simpa [sixNodeCoordinateLine] using hrootDiff
  have hlineChainRaw := hrootDiff'.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_sixNodeCoordinateLine (c x) dc)
  have hlineChain : HasDerivAt
      (fun s : ℝ ↦ ProofProject.sixNodeUpperRootOfCoefficients (c x + s • dc))
      ((fderiv ℝ ProofProject.sixNodeUpperRootOfCoefficients (c x)) dc) 0 := by
    simpa [Function.comp_def, sixNodeCoordinateLine] using hlineChainRaw
  have hlineExact := hasDerivAt_sixNodeUpperRootOfCoefficients_line
    (k := c x) (dk := dc) hk0 hk1 hrs
  have hderiv :
      (fderiv ℝ ProofProject.sixNodeUpperRootOfCoefficients (c x)) dc =
      (dc 1 * sigma + dc 0) / (rho - sigma) :=
    hlineChain.unique hlineExact
  simpa [Function.comp_def, hderiv] using hcomp

end

end ProofProject
