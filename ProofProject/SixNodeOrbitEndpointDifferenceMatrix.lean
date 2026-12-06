module

public import ProofProject.SixNodeOrbitExactChordPairVariance
public import ProofProject.SixNodeEndpointDifferenceCoercivity

@[expose] public section


/-!
# Orbit quotient differences as the endpoint matrix rows

This module identifies the two affine-remainder quotient differences in the
actual orbit pair-variance estimates with the two rows of the regularized
endpoint matrix.  The identities are exact at every finite orbit phase; the
strict root rectangles discharge all denominators.  A final squared identity
removes the harmless row orientations and widths.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

/-- Squared weighted image for a matrix whose off-diagonal entries carry
the opposite gap factors.  This is the square-root-free form of conjugating
by `diag(sqrt d₁, sqrt d₂)`. -/
def twoByTwoGapWeightedImageSq
    (d₁ d₂ a b c d x y : ℝ) : ℝ :=
  d₁ * (a * x + d₂ * b * y) ^ 2 +
    d₂ * (d₁ * c * x + d * y) ^ 2

/-- Frobenius square of the gap-conjugated matrix, written without square
roots. -/
def twoByTwoGapWeightedFrobeniusSq
    (d₁ d₂ a b c d : ℝ) : ℝ :=
  a ^ 2 + d₁ * d₂ * b ^ 2 + d₁ * d₂ * c ^ 2 + d ^ 2

/-- Exact weighted Lagrange identity.  It is polynomial in both gap factors
and therefore remains valid when either or both gaps vanish. -/
theorem twoByTwo_gapWeighted_frobenius_image_decomposition
    (d₁ d₂ a b c d x y : ℝ) :
    twoByTwoGapWeightedFrobeniusSq d₁ d₂ a b c d *
        twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y =
      (a * d - d₁ * d₂ * b * c) ^ 2 *
          (d₁ * x ^ 2 + d₂ * y ^ 2) +
        d₁ *
          (a * (a * x + d₂ * b * y) +
            d₂ * c * (d₁ * c * x + d * y)) ^ 2 +
        d₂ *
          (d₁ * b * (a * x + d₂ * b * y) +
            d * (d₁ * c * x + d * y)) ^ 2 := by
  unfold twoByTwoGapWeightedFrobeniusSq twoByTwoGapWeightedImageSq
  ring

/-- Determinant/Frobenius coercivity in the gap-weighted norm.  No division
by a gap occurs, so the result includes all boundary faces and corners. -/
theorem twoByTwo_gapWeighted_det_coercive
    {d₁ d₂ a b c d x y : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hF : 0 < twoByTwoGapWeightedFrobeniusSq d₁ d₂ a b c d) :
    (a * d - d₁ * d₂ * b * c) ^ 2 /
          twoByTwoGapWeightedFrobeniusSq d₁ d₂ a b c d *
        (d₁ * x ^ 2 + d₂ * y ^ 2) ≤
      twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y := by
  have hdet :
      (a * d - d₁ * d₂ * b * c) ^ 2 *
          (d₁ * x ^ 2 + d₂ * y ^ 2) ≤
        twoByTwoGapWeightedFrobeniusSq d₁ d₂ a b c d *
          twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y := by
    rw [twoByTwo_gapWeighted_frobenius_image_decomposition]
    have hfirst : 0 ≤ d₁ *
        (a * (a * x + d₂ * b * y) +
          d₂ * c * (d₁ * c * x + d * y)) ^ 2 :=
      mul_nonneg hd₁ (sq_nonneg _)
    have hsecond : 0 ≤ d₂ *
        (d₁ * b * (a * x + d₂ * b * y) +
          d * (d₁ * c * x + d * y)) ^ 2 :=
      mul_nonneg hd₂ (sq_nonneg _)
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hF]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hdet

/-- Compactness-ready weighted coercivity: only an absolute determinant
lower bound and a conjugated-Frobenius upper bound remain to be supplied. -/
theorem twoByTwo_gapWeighted_coercive_of_det_frobenius_bounds
    {d₁ d₂ a b c d x y mu M : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hmu : 0 ≤ mu)
    (hdet : mu ≤ |a * d - d₁ * d₂ * b * c|)
    (hF : twoByTwoGapWeightedFrobeniusSq d₁ d₂ a b c d ≤ M)
    (hM : 0 < M) :
    mu ^ 2 / M * (d₁ * x ^ 2 + d₂ * y ^ 2) ≤
      twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y := by
  have hmuSq : mu ^ 2 ≤ (a * d - d₁ * d₂ * b * c) ^ 2 := by
    rw [← sq_abs (a * d - d₁ * d₂ * b * c)]
    exact pow_le_pow_left₀ hmu hdet 2
  have hnorm : 0 ≤ d₁ * x ^ 2 + d₂ * y ^ 2 :=
    add_nonneg (mul_nonneg hd₁ (sq_nonneg x))
      (mul_nonneg hd₂ (sq_nonneg y))
  have himage : 0 ≤ twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y := by
    unfold twoByTwoGapWeightedImageSq
    exact add_nonneg (mul_nonneg hd₁ (sq_nonneg _))
      (mul_nonneg hd₂ (sq_nonneg _))
  have hdetBasic :
      (a * d - d₁ * d₂ * b * c) ^ 2 *
          (d₁ * x ^ 2 + d₂ * y ^ 2) ≤
        twoByTwoGapWeightedFrobeniusSq d₁ d₂ a b c d *
          twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y := by
    rw [twoByTwo_gapWeighted_frobenius_image_decomposition]
    have hfirst : 0 ≤ d₁ *
        (a * (a * x + d₂ * b * y) +
          d₂ * c * (d₁ * c * x + d * y)) ^ 2 :=
      mul_nonneg hd₁ (sq_nonneg _)
    have hsecond : 0 ≤ d₂ *
        (d₁ * b * (a * x + d₂ * b * y) +
          d * (d₁ * c * x + d * y)) ^ 2 :=
      mul_nonneg hd₂ (sq_nonneg _)
    linarith
  have hleft := mul_le_mul_of_nonneg_right hmuSq hnorm
  have hright := mul_le_mul_of_nonneg_right hF himage
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  calc
    mu ^ 2 * (d₁ * x ^ 2 + d₂ * y ^ 2) ≤
        (a * d - d₁ * d₂ * b * c) ^ 2 *
          (d₁ * x ^ 2 + d₂ * y ^ 2) := hleft
    _ ≤ twoByTwoGapWeightedFrobeniusSq d₁ d₂ a b c d *
        twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y := hdetBasic
    _ ≤ M * twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y := hright
    _ = twoByTwoGapWeightedImageSq d₁ d₂ a b c d x y * M := by ring

/-- Core lower-to-upper coupling before multiplication by the upper gap. -/
def sixNodeEndpointLowerCoreCoupling
    (lam : Fin 6 → ℝ) (_rho sigma : ℝ) : ℝ :=
  sixNodeUpperNodalGapQuotient lam sigma /
    ((sigma - lam 1) * (sigma - lam 2))

/-- Core upper-to-lower coupling before multiplication by the lower gap. -/
def sixNodeEndpointUpperCoreCoupling
    (lam : Fin 6 → ℝ) (rho _sigma : ℝ) : ℝ :=
  sixNodeLowerNodalGapQuotient lam rho /
    ((lam 3 - rho) * (lam 4 - rho))

/-- Gap-weighted squared norm of the two endpoint-matrix rows. -/
def sixNodeEndpointGapWeightedDifferenceImageSq
    (lam : Fin 6 → ℝ) (rho sigma zRho zSigma : ℝ) : ℝ :=
  twoByTwoGapWeightedImageSq
    (sixNodeLowerRootGapWeight lam rho)
    (sixNodeUpperRootGapWeight lam sigma)
    (sixNodeLowerNodalGapQuotient lam rho)
    (sixNodeEndpointLowerCoreCoupling lam rho sigma)
    (sixNodeEndpointUpperCoreCoupling lam rho sigma)
    (sixNodeUpperNodalGapQuotient lam sigma)
    zRho zSigma

/-- Frobenius square of the gap-conjugated endpoint matrix. -/
def sixNodeEndpointGapWeightedDifferenceFrobeniusSq
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  twoByTwoGapWeightedFrobeniusSq
    (sixNodeLowerRootGapWeight lam rho)
    (sixNodeUpperRootGapWeight lam sigma)
    (sixNodeLowerNodalGapQuotient lam rho)
    (sixNodeEndpointLowerCoreCoupling lam rho sigma)
    (sixNodeEndpointUpperCoreCoupling lam rho sigma)
    (sixNodeUpperNodalGapQuotient lam sigma)

theorem sixNodeEndpointLowerCoupling_eq_gap_mul_core
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) :
    sixNodeEndpointLowerCoupling lam rho sigma =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeEndpointLowerCoreCoupling lam rho sigma := by
  unfold sixNodeEndpointLowerCoupling sixNodeEndpointLowerCoreCoupling
  ring

theorem sixNodeEndpointUpperCoupling_eq_gap_mul_core
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) :
    sixNodeEndpointUpperCoupling lam rho sigma =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeEndpointUpperCoreCoupling lam rho sigma := by
  unfold sixNodeEndpointUpperCoupling sixNodeEndpointUpperCoreCoupling
  ring

/-- The structured weighted image is exactly the root-gap-weighted sum of
the two defined endpoint row squares. -/
theorem sixNodeEndpointGapWeightedDifferenceImageSq_eq
    (lam : Fin 6 → ℝ) (rho sigma zRho zSigma : ℝ) :
    sixNodeEndpointGapWeightedDifferenceImageSq lam rho sigma zRho zSigma =
      sixNodeLowerRootGapWeight lam rho *
          (sixNodeLowerNodalGapQuotient lam rho * zRho +
            sixNodeEndpointLowerCoupling lam rho sigma * zSigma) ^ 2 +
        sixNodeUpperRootGapWeight lam sigma *
          (sixNodeEndpointUpperCoupling lam rho sigma * zRho +
            sixNodeUpperNodalGapQuotient lam sigma * zSigma) ^ 2 := by
  rw [sixNodeEndpointLowerCoupling_eq_gap_mul_core,
    sixNodeEndpointUpperCoupling_eq_gap_mul_core]
  rfl

/-- The determinant of the gap-conjugated matrix is the same positive
cross-ratio determinant as the unweighted endpoint matrix. -/
theorem sixNodeEndpointGapWeightedDifferenceMatrix_det
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    sixNodeLowerNodalGapQuotient lam rho *
          sixNodeUpperNodalGapQuotient lam sigma -
        sixNodeLowerRootGapWeight lam rho *
          sixNodeUpperRootGapWeight lam sigma *
          sixNodeEndpointLowerCoreCoupling lam rho sigma *
          sixNodeEndpointUpperCoreCoupling lam rho sigma =
      sixNodeLowerNodalGapQuotient lam rho *
        sixNodeUpperNodalGapQuotient lam sigma *
          (1 - sixNodeEndpointCrossRatio lam rho sigma) := by
  rw [← sixNodeEndpointDifferenceMatrix_det hord hrho hsigma,
    sixNodeEndpointLowerCoupling_eq_gap_mul_core,
    sixNodeEndpointUpperCoupling_eq_gap_mul_core]
  ring

/-- Pointwise gap-weighted coercivity on the complete closed root
rectangle.  At a corner the vanished gap simply removes the corresponding
coordinate from both sides; the determinant remains strictly positive. -/
theorem sixNodeEndpointGapWeightedDifferenceMatrix_coercive
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma zRho zSigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    ((sixNodeLowerNodalGapQuotient lam rho *
          sixNodeUpperNodalGapQuotient lam sigma *
          (1 - sixNodeEndpointCrossRatio lam rho sigma)) ^ 2 /
        sixNodeEndpointGapWeightedDifferenceFrobeniusSq lam rho sigma) *
      (sixNodeLowerRootGapWeight lam rho * zRho ^ 2 +
        sixNodeUpperRootGapWeight lam sigma * zSigma ^ 2) ≤
      sixNodeEndpointGapWeightedDifferenceImageSq
        lam rho sigma zRho zSigma := by
  rw [← sixNodeEndpointGapWeightedDifferenceMatrix_det hord hrho hsigma]
  apply twoByTwo_gapWeighted_det_coercive
  · exact sixNodeLowerRootGapWeight_nonneg hrho
  · exact sixNodeUpperRootGapWeight_nonneg hsigma
  · unfold twoByTwoGapWeightedFrobeniusSq
    have hL := sixNodeLowerNodalGapQuotient_pos hord hrho
    have hdprod : 0 ≤ sixNodeLowerRootGapWeight lam rho *
        sixNodeUpperRootGapWeight lam sigma :=
      mul_nonneg (sixNodeLowerRootGapWeight_nonneg hrho)
        (sixNodeUpperRootGapWeight_nonneg hsigma)
    have hb : 0 ≤ sixNodeLowerRootGapWeight lam rho *
        sixNodeUpperRootGapWeight lam sigma *
          sixNodeEndpointLowerCoreCoupling lam rho sigma ^ 2 :=
      mul_nonneg hdprod (sq_nonneg _)
    have hc : 0 ≤ sixNodeLowerRootGapWeight lam rho *
        sixNodeUpperRootGapWeight lam sigma *
          sixNodeEndpointUpperCoreCoupling lam rho sigma ^ 2 :=
      mul_nonneg hdprod (sq_nonneg _)
    nlinarith [sq_pos_of_pos hL,
      sq_nonneg (sixNodeUpperNodalGapQuotient lam sigma)]

/-- Uniform-bound interface for the gap-weighted endpoint matrix.  On any
compact clean base family, continuity supplies `mu > 0` and `M > 0`; this
statement then gives the required uniform weighted coercivity, including
the closed-rectangle corners. -/
theorem sixNodeEndpointGapWeightedDifferenceMatrix_coercive_of_bounds
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma zRho zSigma mu M : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hmu : 0 ≤ mu)
    (hdet : mu ≤
      sixNodeLowerNodalGapQuotient lam rho *
        sixNodeUpperNodalGapQuotient lam sigma *
          (1 - sixNodeEndpointCrossRatio lam rho sigma))
    (hF : sixNodeEndpointGapWeightedDifferenceFrobeniusSq
      lam rho sigma ≤ M)
    (hM : 0 < M) :
    mu ^ 2 / M *
        (sixNodeLowerRootGapWeight lam rho * zRho ^ 2 +
          sixNodeUpperRootGapWeight lam sigma * zSigma ^ 2) ≤
      sixNodeEndpointGapWeightedDifferenceImageSq
        lam rho sigma zRho zSigma := by
  apply twoByTwo_gapWeighted_coercive_of_det_frobenius_bounds
    (sixNodeLowerRootGapWeight_nonneg hrho)
    (sixNodeUpperRootGapWeight_nonneg hsigma) hmu
  · rw [sixNodeEndpointGapWeightedDifferenceMatrix_det hord hrho hsigma]
    rw [abs_of_pos]
    · exact hdet
    · exact mul_pos
        (mul_pos (sixNodeLowerNodalGapQuotient_pos hord hrho)
          (sixNodeUpperNodalGapQuotient_pos hord hsigma))
        (sub_pos.mpr (sixNodeEndpointCrossRatio_lt_one hord hrho hsigma))
  · exact hF
  · exact hM

namespace SixNodeOrbitNormalSequenceData

/-- At the lower labelled root, the phase-zero affine remainder is the
lower root gap times its regular nodal quotient and incoming normal. -/
theorem phaseZeroChordRemainder_eval_lowerRoot
    {lam : Fin 6 → ℝ} {weight : ℕ → Fin 6 → ℝ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    (sixNodeFactorRemainder (data.phase0 n).secondKind
        (sixNodeNodalPolynomial lam * data.normal0 n)).eval (rho n) =
      sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeLowerNodalGapQuotient lam (rho n) *
          data.lowerIncomingNormal n := by
  have heval := sixNodeFactorRemainder_eval_of_root
    (F := sixNodeNodalPolynomial lam * data.normal0 n)
    (data.root0 n).1.1
  rw [heval, eval_mul,
    sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient]
  rfl

/-- The analogous exact evaluation at the upper labelled root. -/
theorem phaseZeroChordRemainder_eval_upperRoot
    {lam : Fin 6 → ℝ} {weight : ℕ → Fin 6 → ℝ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    (sixNodeFactorRemainder (data.phase0 n).secondKind
        (sixNodeNodalPolynomial lam * data.normal0 n)).eval (sigma n) =
      sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeUpperNodalGapQuotient lam (sigma n) *
          data.upperIncomingNormal n := by
  have heval := sixNodeFactorRemainder_eval_of_root
    (F := sixNodeNodalPolynomial lam * data.normal0 n)
    (data.root0 n).1.2.1
  rw [heval, eval_mul,
    sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient]
  rfl

/-- Exact lower paired-node quotient difference.  Its positive row factor
is `(lam 2-lam 1)/(sigma-rho)`. -/
theorem phaseZero_lowerEndpoint_quotientDifference_eq_matrixRow
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.phaseZeroChordQuotient n 1 - data.phaseZeroChordQuotient n 2 =
      (lam 2 - lam 1) / (sigma n - rho n) *
        (sixNodeLowerNodalGapQuotient lam (rho n) *
            data.lowerIncomingNormal n +
          sixNodeEndpointLowerCoupling lam (rho n) (sigma n) *
            data.upperIncomingNormal n) := by
  let R := sixNodeFactorRemainder (data.phase0 n).secondKind
    (sixNodeNodalPolynomial lam * data.normal0 n)
  have hfactor : (data.phase0 n).secondKind =
      (X - C (rho n)) * (X - C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      (data.phase0 n).secondKind_monic (data.root0 n).1
  have hR : R.natDegree ≤ 1 :=
    sixNodeFactorRemainder_natDegree_le_one
      (F := sixNodeNodalPolynomial lam * data.normal0 n)
      (data.phase0 n).secondKind_monic
  have hrho := (data.root0 n).2.1
  have hsigma := (data.root0 n).2.2
  have hrs : rho n ≠ sigma n := (data.root0 n).1.2.2
  have h1r : lam 1 ≠ rho n := ne_of_lt hrho.1
  have h2r : lam 2 ≠ rho n := ne_of_gt hrho.2
  have h1s : lam 1 ≠ sigma n := by
    exact ne_of_lt ((hord.2.1.trans hord.2.2.1).trans hsigma.1)
  have h2s : lam 2 ≠ sigma n := by
    exact ne_of_lt (hord.2.2.1.trans hsigma.1)
  have hdiff := affinePolynomial_div_quadratic_eval_sub_of_eq_split
    (R := R) hR hfactor hrs h1r h1s h2r h2s
  change data.phaseZeroChordQuotient n 1 -
      data.phaseZeroChordQuotient n 2 = _
  calc
    data.phaseZeroChordQuotient n 1 -
          data.phaseZeroChordQuotient n 2 =
        (lam 2 - lam 1) / (rho n - sigma n) *
          (R.eval (rho n) /
              ((lam 1 - rho n) * (lam 2 - rho n)) -
            R.eval (sigma n) /
              ((lam 1 - sigma n) * (lam 2 - sigma n))) := by
      simpa [phaseZeroChordQuotient, R] using hdiff
    _ = _ := by
      rw [show R.eval (rho n) =
            sixNodeLowerRootGapWeight lam (rho n) *
              sixNodeLowerNodalGapQuotient lam (rho n) *
                data.lowerIncomingNormal n by
          simpa [R] using data.phaseZeroChordRemainder_eval_lowerRoot n,
        show R.eval (sigma n) =
            sixNodeUpperRootGapWeight lam (sigma n) *
              sixNodeUpperNodalGapQuotient lam (sigma n) *
                data.upperIncomingNormal n by
          simpa [R] using data.phaseZeroChordRemainder_eval_upperRoot n]
      unfold sixNodeEndpointLowerCoupling
        sixNodeLowerRootGapWeight sixNodeUpperRootGapWeight
      field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm,
        sub_ne_zero.mpr h1r, sub_ne_zero.mpr h2r,
        sub_ne_zero.mpr h1s, sub_ne_zero.mpr h2s]
      ring

/-- Exact upper paired-node quotient difference.  Its orientation is
opposite to the lower row, hence the displayed minus sign. -/
theorem phaseZero_upperEndpoint_quotientDifference_eq_matrixRow
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    data.phaseZeroChordQuotient n 3 - data.phaseZeroChordQuotient n 4 =
      -((lam 4 - lam 3) / (sigma n - rho n)) *
        (sixNodeEndpointUpperCoupling lam (rho n) (sigma n) *
            data.lowerIncomingNormal n +
          sixNodeUpperNodalGapQuotient lam (sigma n) *
            data.upperIncomingNormal n) := by
  let R := sixNodeFactorRemainder (data.phase0 n).secondKind
    (sixNodeNodalPolynomial lam * data.normal0 n)
  have hfactor : (data.phase0 n).secondKind =
      (X - C (rho n)) * (X - C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      (data.phase0 n).secondKind_monic (data.root0 n).1
  have hR : R.natDegree ≤ 1 :=
    sixNodeFactorRemainder_natDegree_le_one
      (F := sixNodeNodalPolynomial lam * data.normal0 n)
      (data.phase0 n).secondKind_monic
  have hrho := (data.root0 n).2.1
  have hsigma := (data.root0 n).2.2
  have hrs : rho n ≠ sigma n := (data.root0 n).1.2.2
  have h3r : lam 3 ≠ rho n := by
    exact ne_of_gt (hrho.2.trans hord.2.2.1)
  have h4r : lam 4 ≠ rho n := by
    exact ne_of_gt (hrho.2.trans (hord.2.2.1.trans hord.2.2.2.1))
  have h3s : lam 3 ≠ sigma n := ne_of_lt hsigma.1
  have h4s : lam 4 ≠ sigma n := ne_of_gt hsigma.2
  have hdiff := affinePolynomial_div_quadratic_eval_sub_of_eq_split
    (R := R) hR hfactor hrs h3r h3s h4r h4s
  change data.phaseZeroChordQuotient n 3 -
      data.phaseZeroChordQuotient n 4 = _
  calc
    data.phaseZeroChordQuotient n 3 -
          data.phaseZeroChordQuotient n 4 =
        (lam 4 - lam 3) / (rho n - sigma n) *
          (R.eval (rho n) /
              ((lam 3 - rho n) * (lam 4 - rho n)) -
            R.eval (sigma n) /
              ((lam 3 - sigma n) * (lam 4 - sigma n))) := by
      simpa [phaseZeroChordQuotient, R] using hdiff
    _ = _ := by
      rw [show R.eval (rho n) =
            sixNodeLowerRootGapWeight lam (rho n) *
              sixNodeLowerNodalGapQuotient lam (rho n) *
                data.lowerIncomingNormal n by
          simpa [R] using data.phaseZeroChordRemainder_eval_lowerRoot n,
        show R.eval (sigma n) =
            sixNodeUpperRootGapWeight lam (sigma n) *
              sixNodeUpperNodalGapQuotient lam (sigma n) *
                data.upperIncomingNormal n by
          simpa [R] using data.phaseZeroChordRemainder_eval_upperRoot n]
      unfold sixNodeEndpointUpperCoupling
        sixNodeLowerRootGapWeight sixNodeUpperRootGapWeight
      field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm,
        sub_ne_zero.mpr h3r, sub_ne_zero.mpr h4r,
        sub_ne_zero.mpr h3s, sub_ne_zero.mpr h4s]
      ring

/-- After dividing out the two explicit positive row factors, the sum of
the two squared quotient differences is exactly the endpoint-matrix image
square.  The sign of the upper row disappears on squaring. -/
theorem phaseZero_endpoint_quotientDifferences_scaled_sq
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) :
    (((sigma n - rho n) / (lam 2 - lam 1)) *
          (data.phaseZeroChordQuotient n 1 -
            data.phaseZeroChordQuotient n 2)) ^ 2 +
        (((sigma n - rho n) / (lam 4 - lam 3)) *
          (data.phaseZeroChordQuotient n 3 -
            data.phaseZeroChordQuotient n 4)) ^ 2 =
      sixNodeEndpointDifferenceImageSq lam (rho n) (sigma n)
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) := by
  rw [data.phaseZero_lowerEndpoint_quotientDifference_eq_matrixRow hord n,
    data.phaseZero_upperEndpoint_quotientDifference_eq_matrixRow hord n]
  have hrs : sigma n - rho n ≠ 0 :=
    sub_ne_zero.mpr (data.root0 n).1.2.2.symm
  have h12 : lam 2 - lam 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt hord.2.1)
  have h34 : lam 4 - lam 3 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt hord.2.2.2.1)
  unfold sixNodeEndpointDifferenceImageSq twoByTwoImageSq
  field_simp [hrs, h12, h34]

/-- Compactness-ready unscaled form.  Any common lower bound `rowMin` for
the two explicit positive row factors transfers endpoint-matrix coercivity
to the actual pair of quotient differences. -/
theorem phaseZero_endpoint_quotientDifferences_sq_lower_of_rowFactor
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) {rowMin : ℝ}
    (hrowMin : 0 ≤ rowMin)
    (hlower : rowMin ≤
      (lam 2 - lam 1) / (sigma n - rho n))
    (hupper : rowMin ≤
      (lam 4 - lam 3) / (sigma n - rho n)) :
    rowMin ^ 2 *
        sixNodeEndpointDifferenceImageSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
      (data.phaseZeroChordQuotient n 1 -
          data.phaseZeroChordQuotient n 2) ^ 2 +
        (data.phaseZeroChordQuotient n 3 -
          data.phaseZeroChordQuotient n 4) ^ 2 := by
  rw [data.phaseZero_lowerEndpoint_quotientDifference_eq_matrixRow hord n,
    data.phaseZero_upperEndpoint_quotientDifference_eq_matrixRow hord n]
  let rowLower :=
    sixNodeLowerNodalGapQuotient lam (rho n) *
        data.lowerIncomingNormal n +
      sixNodeEndpointLowerCoupling lam (rho n) (sigma n) *
        data.upperIncomingNormal n
  let rowUpper :=
    sixNodeEndpointUpperCoupling lam (rho n) (sigma n) *
        data.lowerIncomingNormal n +
      sixNodeUpperNodalGapQuotient lam (sigma n) *
        data.upperIncomingNormal n
  have hlowerSq : rowMin ^ 2 ≤
      ((lam 2 - lam 1) / (sigma n - rho n)) ^ 2 :=
    pow_le_pow_left₀ hrowMin hlower 2
  have hupperSq : rowMin ^ 2 ≤
      ((lam 4 - lam 3) / (sigma n - rho n)) ^ 2 :=
    pow_le_pow_left₀ hrowMin hupper 2
  have hL := mul_le_mul_of_nonneg_right hlowerSq (sq_nonneg rowLower)
  have hU := mul_le_mul_of_nonneg_right hupperSq (sq_nonneg rowUpper)
  change rowMin ^ 2 * (rowLower ^ 2 + rowUpper ^ 2) ≤
    (((lam 2 - lam 1) / (sigma n - rho n)) * rowLower) ^ 2 +
      (-((lam 4 - lam 3) / (sigma n - rho n)) * rowUpper) ^ 2
  calc
    rowMin ^ 2 * (rowLower ^ 2 + rowUpper ^ 2) =
        rowMin ^ 2 * rowLower ^ 2 + rowMin ^ 2 * rowUpper ^ 2 := by ring
    _ ≤ ((lam 2 - lam 1) / (sigma n - rho n)) ^ 2 * rowLower ^ 2 +
        ((lam 4 - lam 3) / (sigma n - rho n)) ^ 2 * rowUpper ^ 2 :=
      add_le_add hL hU
    _ = _ := by ring

/-- Weighted version of the preceding transfer.  It can be instantiated
with the two root-gap factors (and, after taking a common lower bound, with
the two harmonic endpoint-variance coefficients). -/
theorem phaseZero_endpoint_quotientDifferences_weighted_sq_lower_of_rowFactor
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) {rowMin p q : ℝ}
    (hrowMin : 0 ≤ rowMin)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hlower : rowMin ≤
      (lam 2 - lam 1) / (sigma n - rho n))
    (hupper : rowMin ≤
      (lam 4 - lam 3) / (sigma n - rho n)) :
    rowMin ^ 2 *
        (p *
            (sixNodeLowerNodalGapQuotient lam (rho n) *
                data.lowerIncomingNormal n +
              sixNodeEndpointLowerCoupling lam (rho n) (sigma n) *
                data.upperIncomingNormal n) ^ 2 +
          q *
            (sixNodeEndpointUpperCoupling lam (rho n) (sigma n) *
                data.lowerIncomingNormal n +
              sixNodeUpperNodalGapQuotient lam (sigma n) *
                data.upperIncomingNormal n) ^ 2) ≤
      p * (data.phaseZeroChordQuotient n 1 -
          data.phaseZeroChordQuotient n 2) ^ 2 +
        q * (data.phaseZeroChordQuotient n 3 -
          data.phaseZeroChordQuotient n 4) ^ 2 := by
  rw [data.phaseZero_lowerEndpoint_quotientDifference_eq_matrixRow hord n,
    data.phaseZero_upperEndpoint_quotientDifference_eq_matrixRow hord n]
  let rowLower :=
    sixNodeLowerNodalGapQuotient lam (rho n) *
        data.lowerIncomingNormal n +
      sixNodeEndpointLowerCoupling lam (rho n) (sigma n) *
        data.upperIncomingNormal n
  let rowUpper :=
    sixNodeEndpointUpperCoupling lam (rho n) (sigma n) *
        data.lowerIncomingNormal n +
      sixNodeUpperNodalGapQuotient lam (sigma n) *
        data.upperIncomingNormal n
  have hlowerSq : rowMin ^ 2 ≤
      ((lam 2 - lam 1) / (sigma n - rho n)) ^ 2 :=
    pow_le_pow_left₀ hrowMin hlower 2
  have hupperSq : rowMin ^ 2 ≤
      ((lam 4 - lam 3) / (sigma n - rho n)) ^ 2 :=
    pow_le_pow_left₀ hrowMin hupper 2
  have hLbase :=
    mul_le_mul_of_nonneg_right hlowerSq (sq_nonneg rowLower)
  have hUbase :=
    mul_le_mul_of_nonneg_right hupperSq (sq_nonneg rowUpper)
  have hL := mul_le_mul_of_nonneg_left hLbase hp
  have hU := mul_le_mul_of_nonneg_left hUbase hq
  change rowMin ^ 2 *
      (p * rowLower ^ 2 + q * rowUpper ^ 2) ≤
    p * (((lam 2 - lam 1) / (sigma n - rho n)) * rowLower) ^ 2 +
      q * (-((lam 4 - lam 3) / (sigma n - rho n)) * rowUpper) ^ 2
  calc
    rowMin ^ 2 * (p * rowLower ^ 2 + q * rowUpper ^ 2) =
        p * (rowMin ^ 2 * rowLower ^ 2) +
          q * (rowMin ^ 2 * rowUpper ^ 2) := by ring
    _ ≤ p *
          (((lam 2 - lam 1) / (sigma n - rho n)) ^ 2 * rowLower ^ 2) +
        q *
          (((lam 4 - lam 3) / (sigma n - rho n)) ^ 2 * rowUpper ^ 2) :=
      add_le_add hL hU
    _ = _ := by ring

/-- Root-gap specialization of the weighted row transfer.  This is the
exact interface between the two endpoint pair-variance estimates and the
gap-weighted matrix coercivity theorem. -/
theorem phaseZero_endpoint_quotientDifferences_gapWeighted_sq_lower_of_rowFactor
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) {rowMin : ℝ}
    (hrowMin : 0 ≤ rowMin)
    (hlower : rowMin ≤
      (lam 2 - lam 1) / (sigma n - rho n))
    (hupper : rowMin ≤
      (lam 4 - lam 3) / (sigma n - rho n)) :
    rowMin ^ 2 *
        sixNodeEndpointGapWeightedDifferenceImageSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
      sixNodeLowerRootGapWeight lam (rho n) *
          (data.phaseZeroChordQuotient n 1 -
            data.phaseZeroChordQuotient n 2) ^ 2 +
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.phaseZeroChordQuotient n 3 -
            data.phaseZeroChordQuotient n 4) ^ 2 := by
  rw [sixNodeEndpointGapWeightedDifferenceImageSq_eq]
  apply data.phaseZero_endpoint_quotientDifferences_weighted_sq_lower_of_rowFactor
    hord n hrowMin
  · exact sixNodeLowerRootGapWeight_nonneg
      ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  · exact sixNodeUpperRootGapWeight_nonneg
      ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  · exact hlower
  · exact hupper

/-- Fully composed exact-algebra estimate.  Given compact lower bounds for
the two row factors and the weighted determinant, and an upper Frobenius
bound, the actual paired quotient differences control the weighted incoming
root normals with the displayed uniform constant. -/
theorem phaseZero_endpoint_quotientDifferences_gapWeighted_coercive_of_bounds
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) {rowMin mu M : ℝ}
    (hrowMin : 0 ≤ rowMin)
    (hlower : rowMin ≤
      (lam 2 - lam 1) / (sigma n - rho n))
    (hupper : rowMin ≤
      (lam 4 - lam 3) / (sigma n - rho n))
    (hmu : 0 ≤ mu)
    (hdet : mu ≤
      sixNodeLowerNodalGapQuotient lam (rho n) *
        sixNodeUpperNodalGapQuotient lam (sigma n) *
          (1 - sixNodeEndpointCrossRatio lam (rho n) (sigma n)))
    (hF : sixNodeEndpointGapWeightedDifferenceFrobeniusSq
      lam (rho n) (sigma n) ≤ M)
    (hM : 0 < M) :
    (rowMin ^ 2 * mu ^ 2 / M) *
        (sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2 +
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2) ≤
      sixNodeLowerRootGapWeight lam (rho n) *
          (data.phaseZeroChordQuotient n 1 -
            data.phaseZeroChordQuotient n 2) ^ 2 +
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.phaseZeroChordQuotient n 3 -
            data.phaseZeroChordQuotient n 4) ^ 2 := by
  have hrho : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hmatrix := sixNodeEndpointGapWeightedDifferenceMatrix_coercive_of_bounds
    hord hrho hsigma hmu hdet hF hM
    (zRho := data.lowerIncomingNormal n)
    (zSigma := data.upperIncomingNormal n)
  have hmatrixScaled := mul_le_mul_of_nonneg_left hmatrix (sq_nonneg rowMin)
  have hrows :=
    data.phaseZero_endpoint_quotientDifferences_gapWeighted_sq_lower_of_rowFactor
      hord n hrowMin hlower hupper
  calc
    (rowMin ^ 2 * mu ^ 2 / M) *
          (sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2) =
        rowMin ^ 2 *
          (mu ^ 2 / M *
            (sixNodeLowerRootGapWeight lam (rho n) *
                data.lowerIncomingNormal n ^ 2 +
              sixNodeUpperRootGapWeight lam (sigma n) *
                data.upperIncomingNormal n ^ 2)) := by ring
    _ ≤ rowMin ^ 2 *
        sixNodeEndpointGapWeightedDifferenceImageSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) :=
      hmatrixScaled
    _ ≤ _ := hrows

end SixNodeOrbitNormalSequenceData

end

end ProofProject
