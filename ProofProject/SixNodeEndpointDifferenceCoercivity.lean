module

public import ProofProject.SixNodeExactChordEndpointAlgebra
public import ProofProject.SixNodeOrbitCombinedRootNormalForm

@[expose] public section


/-!
# Exact coercivity of the endpoint-normalized paired-node matrix

The lower and upper paired-node differences of an affine remainder divided
by a split quadratic give a two-by-two matrix after the vanishing root-gap
factors are cancelled. This module gives its exact determinant. The only
interaction between the two root coordinates is a cross ratio which lies in
`[0,1)` on the whole closed, separated root rectangle.

The final estimates are stated both pointwise and with abstract lower/upper
bounds. Thus a later compactness argument only has to supply a positive
lower bound for the displayed determinant and a finite upper bound for the
displayed Frobenius square; it does not have to redo any matrix algebra.
-/

namespace ProofProject

noncomputable section

open Set

/-- Squared Euclidean norm of the image of `(x,y)` under the displayed
two-by-two matrix. -/
def twoByTwoImageSq
    (a b c d x y : ℝ) : ℝ :=
  (a * x + b * y) ^ 2 + (c * x + d * y) ^ 2

/-- Frobenius norm squared of a real two-by-two matrix. -/
def twoByTwoFrobeniusSq (a b c d : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- Lagrange's identity in the exact form needed for determinant coercivity.
The two final squares are the squared norm of `Aᵀ A (x,y)`. -/
theorem twoByTwo_frobenius_image_decomposition
    (a b c d x y : ℝ) :
    twoByTwoFrobeniusSq a b c d * twoByTwoImageSq a b c d x y =
      (a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2) +
        (a * (a * x + b * y) + c * (c * x + d * y)) ^ 2 +
        (b * (a * x + b * y) + d * (c * x + d * y)) ^ 2 := by
  unfold twoByTwoFrobeniusSq twoByTwoImageSq
  ring

/-- Exact determinant/Frobenius lower bound for every real two-by-two
matrix.  No sign or diagonal-dominance hypothesis is needed. -/
theorem twoByTwo_det_coercive
    {a b c d x y : ℝ}
    (hF : 0 < twoByTwoFrobeniusSq a b c d) :
    (a * d - b * c) ^ 2 / twoByTwoFrobeniusSq a b c d *
        (x ^ 2 + y ^ 2) ≤
      twoByTwoImageSq a b c d x y := by
  have hdet :
      (a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2) ≤
        twoByTwoFrobeniusSq a b c d *
          twoByTwoImageSq a b c d x y := by
    rw [twoByTwo_frobenius_image_decomposition]
    nlinarith [sq_nonneg
      (a * (a * x + b * y) + c * (c * x + d * y)),
      sq_nonneg (b * (a * x + b * y) + d * (c * x + d * y))]
  rw [div_mul_eq_mul_div, div_le_iff₀ hF]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hdet

/-- Compactness-ready form of determinant coercivity.  It is enough to
supply a lower bound for the absolute determinant and an upper bound for the
Frobenius square. -/
theorem twoByTwo_coercive_of_det_frobenius_bounds
    {a b c d x y mu M : ℝ}
    (hmu : 0 ≤ mu)
    (hdet : mu ≤ |a * d - b * c|)
    (hF : twoByTwoFrobeniusSq a b c d ≤ M)
    (hM : 0 < M) :
    mu ^ 2 / M * (x ^ 2 + y ^ 2) ≤
      twoByTwoImageSq a b c d x y := by
  have hmuSq : mu ^ 2 ≤ (a * d - b * c) ^ 2 := by
    rw [← sq_abs (a * d - b * c)]
    exact pow_le_pow_left₀ hmu hdet 2
  have hnorm : 0 ≤ x ^ 2 + y ^ 2 :=
    add_nonneg (sq_nonneg x) (sq_nonneg y)
  have himage : 0 ≤ twoByTwoImageSq a b c d x y := by
    unfold twoByTwoImageSq
    positivity
  have hdetBasic :
      (a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2) ≤
        twoByTwoFrobeniusSq a b c d *
          twoByTwoImageSq a b c d x y := by
    rw [twoByTwo_frobenius_image_decomposition]
    nlinarith [sq_nonneg
      (a * (a * x + b * y) + c * (c * x + d * y)),
      sq_nonneg (b * (a * x + b * y) + d * (c * x + d * y))]
  have hleft := mul_le_mul_of_nonneg_right hmuSq hnorm
  have hright := mul_le_mul_of_nonneg_right hF himage
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  calc
    mu ^ 2 * (x ^ 2 + y ^ 2) ≤
        (a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2) := hleft
    _ ≤ twoByTwoFrobeniusSq a b c d *
        twoByTwoImageSq a b c d x y := hdetBasic
    _ ≤ M * twoByTwoImageSq a b c d x y := hright
    _ = twoByTwoImageSq a b c d x y * M := by ring

/-- The cross ratio controlling the two off-diagonal endpoint couplings.
All four denominator factors are strictly positive on the closed separated
root rectangle. -/
def sixNodeEndpointCrossRatio
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  (sixNodeLowerRootGapWeight lam rho *
      sixNodeUpperRootGapWeight lam sigma) /
    (((sigma - lam 1) * (sigma - lam 2)) *
      ((lam 3 - rho) * (lam 4 - rho)))

/-- Lower-row coupling after cancelling the lower root-gap factor. -/
def sixNodeEndpointLowerCoupling
    (lam : Fin 6 → ℝ) (_rho sigma : ℝ) : ℝ :=
  sixNodeUpperRootGapWeight lam sigma *
      sixNodeUpperNodalGapQuotient lam sigma /
    ((sigma - lam 1) * (sigma - lam 2))

/-- Upper-row coupling after cancelling the upper root-gap factor. -/
def sixNodeEndpointUpperCoupling
    (lam : Fin 6 → ℝ) (rho _sigma : ℝ) : ℝ :=
  sixNodeLowerRootGapWeight lam rho *
      sixNodeLowerNodalGapQuotient lam rho /
    ((lam 3 - rho) * (lam 4 - rho))

/-- The squared norm of the endpoint-normalized paired-node difference
matrix applied to the two root values. -/
def sixNodeEndpointDifferenceImageSq
    (lam : Fin 6 → ℝ) (rho sigma zRho zSigma : ℝ) : ℝ :=
  twoByTwoImageSq
    (sixNodeLowerNodalGapQuotient lam rho)
    (sixNodeEndpointLowerCoupling lam rho sigma)
    (sixNodeEndpointUpperCoupling lam rho sigma)
    (sixNodeUpperNodalGapQuotient lam sigma)
    zRho zSigma

/-- Frobenius square of the endpoint-normalized paired-node matrix. -/
def sixNodeEndpointDifferenceFrobeniusSq
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  twoByTwoFrobeniusSq
    (sixNodeLowerNodalGapQuotient lam rho)
    (sixNodeEndpointLowerCoupling lam rho sigma)
    (sixNodeEndpointUpperCoupling lam rho sigma)
    (sixNodeUpperNodalGapQuotient lam sigma)

/-- The denominator in the endpoint cross ratio is strictly positive on
the entire closed root rectangle. -/
theorem sixNodeEndpointCrossRatio_denominator_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < ((sigma - lam 1) * (sigma - lam 2)) *
      ((lam 3 - rho) * (lam 4 - rho)) := by
  rcases hord with ⟨_h01, h12, h23, h34, _h45⟩
  have hsig1 : 0 < sigma - lam 1 :=
    sub_pos.mpr ((h12.trans h23).trans_le hsigma.1)
  have hsig2 : 0 < sigma - lam 2 :=
    sub_pos.mpr (h23.trans_le hsigma.1)
  have h3rho : 0 < lam 3 - rho :=
    sub_pos.mpr (hrho.2.trans_lt h23)
  have h4rho : 0 < lam 4 - rho :=
    sub_pos.mpr (hrho.2.trans_lt (h23.trans h34))
  positivity

/-- The endpoint cross ratio is nonnegative on the closed root rectangle. -/
theorem sixNodeEndpointCrossRatio_nonneg
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 ≤ sixNodeEndpointCrossRatio lam rho sigma := by
  unfold sixNodeEndpointCrossRatio
  exact div_nonneg
    (mul_nonneg (sixNodeLowerRootGapWeight_nonneg hrho)
      (sixNodeUpperRootGapWeight_nonneg hsigma))
    (sixNodeEndpointCrossRatio_denominator_pos hord hrho hsigma).le

/-- Separation of the two spectral gaps forces the endpoint cross ratio to
be strictly less than one, even when either root is on an endpoint face. -/
theorem sixNodeEndpointCrossRatio_lt_one
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    sixNodeEndpointCrossRatio lam rho sigma < 1 := by
  have hden := sixNodeEndpointCrossRatio_denominator_pos
    (lam := lam) hord hrho hsigma
  rcases hord with ⟨_h01, h12, h23, h34, _h45⟩
  have hrs : rho < sigma :=
    hrho.2.trans_lt (h23.trans_le hsigma.1)
  have hx0 : 0 ≤ rho - lam 1 := sub_nonneg.mpr hrho.1
  have hy0 : 0 ≤ lam 2 - rho := sub_nonneg.mpr hrho.2
  have hu0 : 0 ≤ sigma - lam 3 := sub_nonneg.mpr hsigma.1
  have hv0 : 0 ≤ lam 4 - sigma := sub_nonneg.mpr hsigma.2
  have hA1 : 0 < sigma - lam 1 :=
    sub_pos.mpr ((h12.trans h23).trans_le hsigma.1)
  have hA2 : 0 < sigma - lam 2 :=
    sub_pos.mpr (h23.trans_le hsigma.1)
  have hB1 : 0 < lam 3 - rho :=
    sub_pos.mpr (hrho.2.trans_lt h23)
  have hB2 : 0 < lam 4 - rho :=
    sub_pos.mpr (hrho.2.trans_lt (h23.trans h34))
  have hxlt : rho - lam 1 < sigma - lam 1 := by linarith
  have hylt : lam 2 - rho < lam 3 - rho := by linarith
  have hult : sigma - lam 3 < sigma - lam 2 := by linarith
  have hvlt : lam 4 - sigma < lam 4 - rho := by linarith
  have hxy :
      (rho - lam 1) * (lam 2 - rho) <
        (sigma - lam 1) * (lam 3 - rho) := by
    calc
      (rho - lam 1) * (lam 2 - rho) ≤
          (sigma - lam 1) * (lam 2 - rho) :=
        mul_le_mul_of_nonneg_right hxlt.le hy0
      _ < (sigma - lam 1) * (lam 3 - rho) :=
        mul_lt_mul_of_pos_left hylt hA1
  have huv :
      (sigma - lam 3) * (lam 4 - sigma) <
        (sigma - lam 2) * (lam 4 - rho) := by
    calc
      (sigma - lam 3) * (lam 4 - sigma) ≤
          (sigma - lam 2) * (lam 4 - sigma) :=
        mul_le_mul_of_nonneg_right hult.le hv0
      _ < (sigma - lam 2) * (lam 4 - rho) :=
        mul_lt_mul_of_pos_left hvlt hA2
  have hxy0 : 0 ≤ (rho - lam 1) * (lam 2 - rho) :=
    mul_nonneg hx0 hy0
  have huv0 : 0 ≤ (sigma - lam 3) * (lam 4 - sigma) :=
    mul_nonneg hu0 hv0
  have htop1 : 0 < (sigma - lam 1) * (lam 3 - rho) :=
    mul_pos hA1 hB1
  have hprod :
      ((rho - lam 1) * (lam 2 - rho)) *
          ((sigma - lam 3) * (lam 4 - sigma)) <
        ((sigma - lam 1) * (lam 3 - rho)) *
          ((sigma - lam 2) * (lam 4 - rho)) := by
    calc
      ((rho - lam 1) * (lam 2 - rho)) *
          ((sigma - lam 3) * (lam 4 - sigma)) ≤
        ((sigma - lam 1) * (lam 3 - rho)) *
          ((sigma - lam 3) * (lam 4 - sigma)) :=
        mul_le_mul_of_nonneg_right hxy.le huv0
      _ < ((sigma - lam 1) * (lam 3 - rho)) *
          ((sigma - lam 2) * (lam 4 - rho)) :=
        mul_lt_mul_of_pos_left huv htop1
  unfold sixNodeEndpointCrossRatio
  rw [div_lt_one hden]
  unfold sixNodeLowerRootGapWeight sixNodeUpperRootGapWeight
  nlinarith [hprod]

/-- Exact determinant of the endpoint-normalized paired-node matrix. -/
theorem sixNodeEndpointDifferenceMatrix_det
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    sixNodeLowerNodalGapQuotient lam rho *
          sixNodeUpperNodalGapQuotient lam sigma -
        sixNodeEndpointLowerCoupling lam rho sigma *
          sixNodeEndpointUpperCoupling lam rho sigma =
      sixNodeLowerNodalGapQuotient lam rho *
        sixNodeUpperNodalGapQuotient lam sigma *
          (1 - sixNodeEndpointCrossRatio lam rho sigma) := by
  have hden := sixNodeEndpointCrossRatio_denominator_pos
    (lam := lam) hord hrho hsigma
  rcases hord with ⟨_h01, h12, h23, h34, _h45⟩
  have hA : (sigma - lam 1) * (sigma - lam 2) ≠ 0 := by
    apply mul_ne_zero
    · exact (sub_pos.mpr ((h12.trans h23).trans_le hsigma.1)).ne'
    · exact (sub_pos.mpr (h23.trans_le hsigma.1)).ne'
  have hB : (lam 3 - rho) * (lam 4 - rho) ≠ 0 := by
    apply mul_ne_zero
    · exact (sub_pos.mpr (hrho.2.trans_lt h23)).ne'
    · exact (sub_pos.mpr (hrho.2.trans_lt (h23.trans h34))).ne'
  unfold sixNodeEndpointLowerCoupling sixNodeEndpointUpperCoupling
    sixNodeEndpointCrossRatio
  field_simp [hA, hB]

/-- In particular, the endpoint-normalized matrix has positive determinant
on the full closed root rectangle. -/
theorem sixNodeEndpointDifferenceMatrix_det_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeLowerNodalGapQuotient lam rho *
          sixNodeUpperNodalGapQuotient lam sigma -
        sixNodeEndpointLowerCoupling lam rho sigma *
          sixNodeEndpointUpperCoupling lam rho sigma := by
  rw [sixNodeEndpointDifferenceMatrix_det hord hrho hsigma]
  exact mul_pos
    (mul_pos (sixNodeLowerNodalGapQuotient_pos hord hrho)
      (sixNodeUpperNodalGapQuotient_pos hord hsigma))
    (sub_pos.mpr (sixNodeEndpointCrossRatio_lt_one hord hrho hsigma))

/-- Pointwise sharp determinant/Frobenius coercivity of the actual
endpoint-normalized six-node matrix.  Its coefficient is strictly positive
everywhere on the closed root rectangle. -/
theorem sixNodeEndpointDifferenceMatrix_coercive
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma zRho zSigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    ((sixNodeLowerNodalGapQuotient lam rho *
          sixNodeUpperNodalGapQuotient lam sigma -
        sixNodeEndpointLowerCoupling lam rho sigma *
          sixNodeEndpointUpperCoupling lam rho sigma) ^ 2 /
        sixNodeEndpointDifferenceFrobeniusSq lam rho sigma) *
        (zRho ^ 2 + zSigma ^ 2) ≤
      sixNodeEndpointDifferenceImageSq lam rho sigma zRho zSigma := by
  apply twoByTwo_det_coercive
  unfold twoByTwoFrobeniusSq
  have hL := sixNodeLowerNodalGapQuotient_pos hord hrho
  have hS := sixNodeUpperNodalGapQuotient_pos hord hsigma
  positivity

/-- The compactness-ready uniform specialization.  Later arguments need
only furnish `mu` and `M` uniformly over their chosen compact base family. -/
theorem sixNodeEndpointDifferenceMatrix_coercive_of_bounds
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma zRho zSigma mu M : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hmu : 0 ≤ mu)
    (hdet : mu ≤
      sixNodeLowerNodalGapQuotient lam rho *
          sixNodeUpperNodalGapQuotient lam sigma *
        (1 - sixNodeEndpointCrossRatio lam rho sigma))
    (hF : sixNodeEndpointDifferenceFrobeniusSq lam rho sigma ≤ M)
    (hM : 0 < M) :
    mu ^ 2 / M * (zRho ^ 2 + zSigma ^ 2) ≤
      sixNodeEndpointDifferenceImageSq lam rho sigma zRho zSigma := by
  apply twoByTwo_coercive_of_det_frobenius_bounds hmu
  · rw [sixNodeEndpointDifferenceMatrix_det hord hrho hsigma]
    rw [abs_of_pos]
    · exact hdet
    · exact mul_pos
        (mul_pos (sixNodeLowerNodalGapQuotient_pos hord hrho)
          (sixNodeUpperNodalGapQuotient_pos hord hsigma))
        (sub_pos.mpr (sixNodeEndpointCrossRatio_lt_one hord hrho hsigma))
  · exact hF
  · exact hM

end

end ProofProject
