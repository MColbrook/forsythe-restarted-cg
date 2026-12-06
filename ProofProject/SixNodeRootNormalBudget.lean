module

public import ProofProject.SixNodeRootNormal
public import ProofProject.ThreeStepChordSummability

@[expose] public section


/-!
# Chord budgets for the six-node root normals

This file separates the elementary summability step in chord estimate from the local analytic coercivity theorem which supplies.

The two gap factors are never divided out. Consequently all statements
below remain meaningful when either labelled root is at an endpoint. The
algebra also refers only to the second-kind roots and the affine normal, so a
common-root collision of the two cubic factors causes no change.

The exact boundary-generator the boundary-generator formula is included, together with an
endpoint-safe weighted inverse estimate. The analytic chart hypothesis
requires the actual same-parity chord to dominate the signed boundary
generators uniformly. This is the content of the collision identities, including
recovery of omitted signed amplitudes and compactness of the chart coefficients.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Set

/-- The vanishing factor attached to the root in the closed interval
`[lam 1, lam 2]`. -/
def sixNodeLowerRootGapWeight (lam : Fin 6 → ℝ) (rho : ℝ) : ℝ :=
  (rho - lam 1) * (lam 2 - rho)

/-- The vanishing factor attached to the root in the closed interval
`[lam 3, lam 4]`. -/
def sixNodeUpperRootGapWeight (lam : Fin 6 → ℝ) (sigma : ℝ) : ℝ :=
  (sigma - lam 3) * (lam 4 - sigma)

/-- The exact weighted root-normal quantity occurring in the chord estimate. -/
def sixNodeWeightedRootNormalSq
    (lam : Fin 6 → ℝ) (rho sigma zRho zSigma : ℝ) : ℝ :=
  sixNodeLowerRootGapWeight lam rho * zRho ^ 2 +
    sixNodeUpperRootGapWeight lam sigma * zSigma ^ 2

/-- The two-column quadratic form from `SixNodeRootNormal`, with the two
normal evaluations exposed as scalar arguments. -/
def sixNodeRootNormalQuadraticForm
    (lam weight : Fin 6 → ℝ) (D : Polynomial ℝ)
    (rho sigma zRho zSigma : ℝ) : ℝ :=
  ∑ i : Fin 6, weight i *
    (sixNodeRootNormalFirstColumn D rho sigma (lam i) * zRho +
      sixNodeRootNormalSecondColumn D rho sigma (lam i) * zSigma) ^ 2

/-- Specializing the two scalar normals to `U(rho),U(sigma)` recovers the
exact weighted square of `rem_K(DU)`. -/
theorem sixNodeRootNormalQuadraticForm_eq_remainderWeightedSquare
    (lam weight : Fin 6 → ℝ)
    {K D U : Polynomial ℝ} {rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma) :
    sixNodeRootNormalQuadraticForm lam weight D rho sigma
        (U.eval rho) (U.eval sigma) =
      ∑ i : Fin 6, weight i *
        (sixNodeFactorRemainder K (D * U)).eval (lam i) ^ 2 := by
  exact (sixNode_rootNormal_weightedSquare_eq
    lam weight hK hKfac hne).symm

/-- At a fixed interior state the quadratic form is pointwise positive in
every nonzero root-normal direction. This is collision-safe because it does
not split either cubic factor. Passing from this pointwise statement to a
uniform constant is exactly the compactness step. -/
theorem sixNodeRootNormalQuadraticForm_pos
    {lam weight : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hweight : ∀ i, 0 < weight i)
    {K D U : Polynomial ℝ} {rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma)
    (hDrho : D.eval rho ≠ 0) (hDsigma : D.eval sigma ≠ 0)
    (hnormal : U.eval rho ≠ 0 ∨ U.eval sigma ≠ 0) :
    0 < sixNodeRootNormalQuadraticForm lam weight D rho sigma
      (U.eval rho) (U.eval sigma) := by
  rw [sixNodeRootNormalQuadraticForm_eq_remainderWeightedSquare
    lam weight hK hKfac hne]
  exact sixNode_rootNormal_weightedSquare_pos hlam hweight hK hKfac hne
    hDrho hDsigma hnormal

theorem sixNodeLowerRootGapWeight_nonneg
    {lam : Fin 6 → ℝ} {rho : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2)) :
    0 ≤ sixNodeLowerRootGapWeight lam rho := by
  exact mul_nonneg (sub_nonneg.mpr hrho.1) (sub_nonneg.mpr hrho.2)

theorem sixNodeUpperRootGapWeight_nonneg
    {lam : Fin 6 → ℝ} {sigma : ℝ}
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 ≤ sixNodeUpperRootGapWeight lam sigma := by
  exact mul_nonneg (sub_nonneg.mpr hsigma.1) (sub_nonneg.mpr hsigma.2)

theorem sixNodeWeightedRootNormalSq_nonneg
    {lam : Fin 6 → ℝ} {rho sigma zRho zSigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 ≤ sixNodeWeightedRootNormalSq lam rho sigma zRho zSigma := by
  exact add_nonneg
    (mul_nonneg (sixNodeLowerRootGapWeight_nonneg hrho) (sq_nonneg _))
    (mul_nonneg (sixNodeUpperRootGapWeight_nonneg hsigma) (sq_nonneg _))

/-- Determinant of the coefficient vectors of two affine polynomials.  This
is the source's bracket `[f,g]`. -/
def sixNodeAffineBracket (f g : Polynomial ℝ) : ℝ :=
  f.coeff 1 * g.coeff 0 - f.coeff 0 * g.coeff 1

/-- For `K=(X-rho)(X-sigma)`, this is exactly
`(K-K(alpha))/(X-alpha)`.  It is written without polynomial division so it
also makes sense on an endpoint face. -/
def sixNodeBoundaryQuadraticQuotient
    (rho sigma alpha : ℝ) : Polynomial ℝ :=
  Polynomial.X + Polynomial.C (alpha - rho - sigma)

theorem sixNodeBoundaryQuadraticQuotient_identity
    (rho sigma alpha : ℝ) :
    (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma) -
        Polynomial.C ((alpha - rho) * (alpha - sigma)) =
      (Polynomial.X - Polynomial.C alpha) *
        sixNodeBoundaryQuadraticQuotient rho sigma alpha := by
  simp [sixNodeBoundaryQuadraticQuotient]
  ring

/-- Exact root-coordinate formula for the boundary bracket. Taking
`alpha=beta` gives `eta_gamma` in the boundary-generator formula, and taking `alpha=gamma` gives
`eta_beta`. -/
theorem sixNodeAffineBracket_boundary_eq_rootNormals
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho sigma alpha : ℝ} (hne : rho ≠ sigma) :
    sixNodeAffineBracket U
        (sixNodeBoundaryQuadraticQuotient rho sigma alpha) =
      -U.eval rho - (sigma - alpha) / (sigma - rho) *
        (U.eval sigma - U.eval rho) := by
  rw [affinePolynomial_eq_of_two_evals hU hne]
  simp [sixNodeAffineBracket, sixNodeBoundaryQuadraticQuotient]
  field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
  ring

/-- The symmetric spelling of the same boundary bracket, used for the
second root in the boundary-generator formula. -/
theorem sixNodeAffineBracket_boundary_eq_secondRootNormals
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho sigma alpha : ℝ} (hne : rho ≠ sigma) :
    sixNodeAffineBracket U
        (sixNodeBoundaryQuadraticQuotient rho sigma alpha) =
      -U.eval sigma - (rho - alpha) / (sigma - rho) *
        (U.eval sigma - U.eval rho) := by
  rw [sixNodeAffineBracket_boundary_eq_rootNormals hU hne]
  field_simp [sub_ne_zero.mpr hne.symm]
  ring

/-- The two boundary brackets have the exact nonzero determinant appearing
in the boundary-generator formula. The identities are stated without dividing by that determinant
so that the subsequent weighted estimate does not divide by a vanishing gap
factor. -/
theorem sixNode_boundaryBrackets_inverse_identities
    {rho sigma gamma beta zRho zSigma etaGamma etaBeta : ℝ}
    (hgap : rho ≠ sigma)
    (hgamma : etaGamma =
      -zRho - (sigma - beta) / (sigma - rho) * (zSigma - zRho))
    (hbeta : etaBeta =
      -zSigma - (rho - gamma) / (sigma - rho) * (zSigma - zRho)) :
    let a := (sigma - beta) / (sigma - rho)
    let b := (rho - gamma) / (sigma - rho)
    let delta := (beta - gamma) / (sigma - rho)
    delta * zRho = -(1 + b) * etaGamma + a * etaBeta ∧
      delta * zSigma = -b * etaGamma + (-1 + a) * etaBeta := by
  dsimp
  constructor <;> rw [hgamma, hbeta] <;>
    field_simp [sub_ne_zero.mpr hgap.symm] <;> ring

/-- Endpoint-safe weighted inverse estimate for the two-by-two transformation
in the boundary-generator formula.

The two `hcolumn` hypotheses are exactly boundedness of the columns of the
inverse after conjugation by `diag (sqrt dRho, sqrt dSigma)`, but are written
without square roots or division. Thus they remain meaningful if either
gap weight is zero. -/
theorem sixNode_weightedRootNormals_le_boundaryBrackets_of_scaledInverseBounds
    {dRho dSigma zRho zSigma etaGamma etaBeta a b delta c M : ℝ}
    (hdRho : 0 ≤ dRho) (hdSigma : 0 ≤ dSigma)
    (hdelta : c ≤ delta ^ 2)
    (hinvRho : delta * zRho = -(1 + b) * etaGamma + a * etaBeta)
    (hinvSigma : delta * zSigma =
      -b * etaGamma + (-1 + a) * etaBeta)
    (hcolumnRho :
      dRho * (1 + b) ^ 2 + dSigma * b ^ 2 ≤ M * dRho)
    (hcolumnSigma :
      dRho * a ^ 2 + dSigma * (1 - a) ^ 2 ≤ M * dSigma) :
    c * (dRho * zRho ^ 2 + dSigma * zSigma ^ 2) ≤
      2 * M * (dRho * etaGamma ^ 2 + dSigma * etaBeta ^ 2) := by
  have htarget : 0 ≤ dRho * zRho ^ 2 + dSigma * zSigma ^ 2 :=
    add_nonneg (mul_nonneg hdRho (sq_nonneg _))
      (mul_nonneg hdSigma (sq_nonneg _))
  have hsquareRho :
      (delta * zRho) ^ 2 ≤
        2 * ((1 + b) ^ 2 * etaGamma ^ 2) +
          2 * (a ^ 2 * etaBeta ^ 2) := by
    rw [hinvRho]
    nlinarith [sq_nonneg (-(1 + b) * etaGamma - a * etaBeta)]
  have hsquareSigma :
      (delta * zSigma) ^ 2 ≤
        2 * (b ^ 2 * etaGamma ^ 2) +
          2 * ((1 - a) ^ 2 * etaBeta ^ 2) := by
    rw [hinvSigma]
    nlinarith [sq_nonneg (-b * etaGamma - (-1 + a) * etaBeta)]
  have hweightedRho := mul_le_mul_of_nonneg_left hsquareRho hdRho
  have hweightedSigma := mul_le_mul_of_nonneg_left hsquareSigma hdSigma
  have hcolRho := mul_le_mul_of_nonneg_right hcolumnRho (sq_nonneg etaGamma)
  have hcolSigma := mul_le_mul_of_nonneg_right hcolumnSigma (sq_nonneg etaBeta)
  calc
    c * (dRho * zRho ^ 2 + dSigma * zSigma ^ 2) ≤
        delta ^ 2 * (dRho * zRho ^ 2 + dSigma * zSigma ^ 2) :=
      mul_le_mul_of_nonneg_right hdelta htarget
    _ = dRho * (delta * zRho) ^ 2 +
        dSigma * (delta * zSigma) ^ 2 := by ring
    _ ≤ 2 *
        ((dRho * (1 + b) ^ 2 + dSigma * b ^ 2) * etaGamma ^ 2 +
          (dRho * a ^ 2 + dSigma * (1 - a) ^ 2) * etaBeta ^ 2) := by
      nlinarith
    _ ≤ 2 *
        (M * dRho * etaGamma ^ 2 + M * dSigma * etaBeta ^ 2) := by
      nlinarith
    _ = 2 * M *
        (dRho * etaGamma ^ 2 + dSigma * etaBeta ^ 2) := by ring

/-- Recovery of the omitted signed amplitudes turns the bracket energy into
the weighted bracket energy without any division by the gap factors. -/
theorem sixNode_weightedBoundaryBrackets_le_recoveredAmplitudeBrackets
    {dRho dSigma x y uRho uSigma etaGamma etaBeta uMin : ℝ}
    (hdRho : 0 ≤ dRho) (hdSigma : 0 ≤ dSigma)
    (huRho : uMin ≤ uRho) (huSigma : uMin ≤ uSigma)
    (hx : x ^ 2 = uRho * dRho) (hy : y ^ 2 = uSigma * dSigma) :
    uMin * (dRho * etaGamma ^ 2 + dSigma * etaBeta ^ 2) ≤
      x ^ 2 * etaGamma ^ 2 + y ^ 2 * etaBeta ^ 2 := by
  rw [hx, hy]
  have hr := mul_le_mul_of_nonneg_right huRho
    (mul_nonneg hdRho (sq_nonneg etaGamma))
  have hs := mul_le_mul_of_nonneg_right huSigma
    (mul_nonneg hdSigma (sq_nonneg etaBeta))
  nlinarith

/-- Combine the scaled inverse estimate, the recovery identities `x²=uRho*dRho` and `y²=uSigma*dSigma`, and the signed-chart chord estimate for the return map. -/
theorem sixNode_rootNormal_chordCoercive_of_boundaryChart
    {dRho dSigma zRho zSigma etaGamma etaBeta a b delta c M : ℝ}
    {x y uRho uSigma uMin chordConstant chordSq : ℝ}
    (hdRho : 0 ≤ dRho) (hdSigma : 0 ≤ dSigma)
    (_hc : 0 < c) (hM : 0 < M) (huMin : 0 < uMin)
    (hchordConstant : 0 < chordConstant)
    (hdelta : c ≤ delta ^ 2)
    (hinvRho : delta * zRho = -(1 + b) * etaGamma + a * etaBeta)
    (hinvSigma : delta * zSigma =
      -b * etaGamma + (-1 + a) * etaBeta)
    (hcolumnRho :
      dRho * (1 + b) ^ 2 + dSigma * b ^ 2 ≤ M * dRho)
    (hcolumnSigma :
      dRho * a ^ 2 + dSigma * (1 - a) ^ 2 ≤ M * dSigma)
    (huRho : uMin ≤ uRho) (huSigma : uMin ≤ uSigma)
    (hx : x ^ 2 = uRho * dRho) (hy : y ^ 2 = uSigma * dSigma)
    (hchord : chordConstant *
      (x ^ 2 * etaGamma ^ 2 + y ^ 2 * etaBeta ^ 2) ≤ chordSq) :
    (c * uMin * chordConstant / (2 * M)) *
        (dRho * zRho ^ 2 + dSigma * zSigma ^ 2) ≤ chordSq := by
  let target := dRho * zRho ^ 2 + dSigma * zSigma ^ 2
  let bracket := dRho * etaGamma ^ 2 + dSigma * etaBeta ^ 2
  let amplitude := x ^ 2 * etaGamma ^ 2 + y ^ 2 * etaBeta ^ 2
  have hinverse : c * target ≤ 2 * M * bracket := by
    exact sixNode_weightedRootNormals_le_boundaryBrackets_of_scaledInverseBounds
      hdRho hdSigma hdelta hinvRho hinvSigma
      hcolumnRho hcolumnSigma
  have hrecovery : uMin * bracket ≤ amplitude := by
    exact sixNode_weightedBoundaryBrackets_le_recoveredAmplitudeBrackets
      hdRho hdSigma huRho huSigma hx hy
  have hfirst : c * uMin * target ≤ 2 * M * amplitude := by
    calc
      c * uMin * target = uMin * (c * target) := by ring
      _ ≤ uMin * (2 * M * bracket) :=
        mul_le_mul_of_nonneg_left hinverse huMin.le
      _ = 2 * M * (uMin * bracket) := by ring
      _ ≤ 2 * M * amplitude :=
        mul_le_mul_of_nonneg_left hrecovery (by positivity)
  have hsecond : c * uMin * chordConstant * target ≤
      2 * M * chordSq := by
    calc
      c * uMin * chordConstant * target =
          chordConstant * (c * uMin * target) := by ring
      _ ≤ chordConstant * (2 * M * amplitude) :=
        mul_le_mul_of_nonneg_left hfirst hchordConstant.le
      _ = 2 * M * (chordConstant * amplitude) := by ring
      _ ≤ 2 * M * chordSq :=
        mul_le_mul_of_nonneg_left hchord (by positivity)
  have hden : 0 < 2 * M := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).2
  simpa [target, mul_comm, mul_left_comm, mul_assoc] using hsecond

/-- The even same-parity chords form a summable subseries of the full chord
budget. -/
theorem threeStepOrbit_even_sameParity_chordSq_summable
    {iota : Type*} [Fintype iota]
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Summable (fun n ↦ threeStepSameParityChordSq y (2 * n)) := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := by
    intro m n hmn
    dsimp at hmn
    omega
  simpa [Function.comp_def] using
    (threeStepOrbit_sameParity_chordSq_summable hblock).comp_injective hinj

/-- The odd same-parity chords form the complementary summable subseries. -/
theorem threeStepOrbit_odd_sameParity_chordSq_summable
    {iota : Type*} [Fintype iota]
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Summable (fun n ↦ threeStepSameParityChordSq y (2 * n + 1)) := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := by
    intro m n hmn
    dsimp at hmn
    omega
  simpa [Function.comp_def] using
    (threeStepOrbit_sameParity_chordSq_summable hblock).comp_injective hinj

/-- Named form of the sole orbit-level analytic inequality needed for the
passage from the chord budget to the two weighted root-normal budgets. This
is exactly, with no division by `dRho` or `dSigma`. -/
def IsSixNodeRootNormalChordCoercive
    {iota : Type*} [Fintype iota]
    (y : ℕ → iota → ℝ)
    (dRho dSigma zRho zSigma : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ n, c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤
    threeStepSameParityChordSq y n

/-- Abstract nonnegative-budget version of chord estimate =>. Keeping
the budget as an argument makes the lemma reusable for either parity
subseries. -/
theorem sixNode_weightedRootNormalSq_summable_of_budget
    {budget dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hbudget : Summable budget) (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive : ∀ n,
      c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤ budget n) :
    Summable (fun n ↦ dRho n * zRho n ^ 2 +
      dSigma n * zSigma n ^ 2) := by
  have hbound : ∀ n,
      dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2 ≤
        c⁻¹ * budget n := by
    intro n
    apply (le_inv_mul_iff₀ hc).2
    simpa [mul_comm] using hcoercive n
  exact Summable.of_nonneg_of_le
    (fun n ↦ add_nonneg
      (mul_nonneg (hdRho n) (sq_nonneg _))
      (mul_nonneg (hdSigma n) (sq_nonneg _)))
    hbound (hbudget.mul_left c⁻¹)

/-- A nonnegative uniformly chord-coercive weighted root-normal budget is
summable. This is the exact formal bridge chord estimate =>. -/
theorem sixNode_weightedRootNormalSq_summable_of_chord
    {iota : Type*} [Fintype iota]
    {y : ℕ → iota → ℝ}
    {dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hchord : Summable (threeStepSameParityChordSq y))
    (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive :
      IsSixNodeRootNormalChordCoercive y dRho dSigma zRho zSigma c) :
    Summable (fun n ↦ dRho n * zRho n ^ 2 +
      dSigma n * zSigma n ^ 2) := by
  exact sixNode_weightedRootNormalSq_summable_of_budget
    hchord hc hdRho hdSigma hcoercive

/-- Componentwise form of the abstract budget lemma. -/
theorem sixNode_weightedRootNormals_summable_of_budget
    {budget dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hbudget : Summable budget) (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive : ∀ n,
      c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤ budget n) :
    Summable (fun n ↦ dRho n * zRho n ^ 2) ∧
      Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
  have hsum := sixNode_weightedRootNormalSq_summable_of_budget
    hbudget hc hdRho hdSigma hcoercive
  constructor
  · exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hdRho n) (sq_nonneg _))
      (fun n ↦ le_add_of_nonneg_right
        (mul_nonneg (hdSigma n) (sq_nonneg _))) hsum
  · exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hdSigma n) (sq_nonneg _))
      (fun n ↦ le_add_of_nonneg_left
        (mul_nonneg (hdRho n) (sq_nonneg _))) hsum

/-- Splitting the nonnegative sum gives exactly the two hypotheses consumed
by `sixNode_twoRoot_tendsto_of_positive_normal_form`. -/
theorem sixNode_weightedRootNormals_summable_of_chord
    {iota : Type*} [Fintype iota]
    {y : ℕ → iota → ℝ}
    {dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hchord : Summable (threeStepSameParityChordSq y))
    (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive :
      IsSixNodeRootNormalChordCoercive y dRho dSigma zRho zSigma c) :
    Summable (fun n ↦ dRho n * zRho n ^ 2) ∧
      Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
  exact sixNode_weightedRootNormals_summable_of_budget
    hchord hc hdRho hdSigma hcoercive

/-- Orbit specialization: the exact energy identity supplies chord
summability, so only the local analytic inequality remains as an
input. -/
theorem threeStepOrbit_sixNode_weightedRootNormals_summable
    {iota : Type*} [Fintype iota]
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    {dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive :
      IsSixNodeRootNormalChordCoercive y dRho dSigma zRho zSigma c) :
    Summable (fun n ↦ dRho n * zRho n ^ 2) ∧
      Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
  exact sixNode_weightedRootNormals_summable_of_chord
    (threeStepOrbit_sameParity_chordSq_summable hblock)
    hc hdRho hdSigma hcoercive

/-- Weighted root-normal summability along the even parity orbit. -/
theorem threeStepOrbit_even_sixNode_weightedRootNormals_summable
    {iota : Type*} [Fintype iota]
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    {dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive : ∀ n,
      c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤
        threeStepSameParityChordSq y (2 * n)) :
    Summable (fun n ↦ dRho n * zRho n ^ 2) ∧
      Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
  exact sixNode_weightedRootNormals_summable_of_budget
    (threeStepOrbit_even_sameParity_chordSq_summable hblock)
    hc hdRho hdSigma hcoercive

/-- Weighted root-normal summability along the odd parity orbit. -/
theorem threeStepOrbit_odd_sixNode_weightedRootNormals_summable
    {iota : Type*} [Fintype iota]
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    {dRho dSigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hc : 0 < c)
    (hdRho : ∀ n, 0 ≤ dRho n) (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hcoercive : ∀ n,
      c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤
        threeStepSameParityChordSq y (2 * n + 1)) :
    Summable (fun n ↦ dRho n * zRho n ^ 2) ∧
      Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
  exact sixNode_weightedRootNormals_summable_of_budget
    (threeStepOrbit_odd_sameParity_chordSq_summable hblock)
    hc hdRho hdSigma hcoercive

/-- Closed-root-rectangle specialization.  The endpoint factors are proved
nonnegative here, including exact endpoint incidences. -/
theorem threeStepOrbit_sixNode_rootRectangle_weightedNormals_summable
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    {rho sigma zRho zSigma : ℕ → ℝ} {c : ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hrho : ∀ n, rho n ∈ Icc (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Icc (lam 3) (lam 4))
    (hc : 0 < c)
    (hcoercive : ∀ n,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
        (zRho n) (zSigma n) ≤ threeStepSameParityChordSq y n) :
    Summable (fun n ↦
        sixNodeLowerRootGapWeight lam (rho n) * zRho n ^ 2) ∧
      Summable (fun n ↦
        sixNodeUpperRootGapWeight lam (sigma n) * zSigma n ^ 2) := by
  apply threeStepOrbit_sixNode_weightedRootNormals_summable
      hblock hc
      (fun n ↦ sixNodeLowerRootGapWeight_nonneg (hrho n))
      (fun n ↦ sixNodeUpperRootGapWeight_nonneg (hsigma n))
  intro n
  simpa [sixNodeWeightedRootNormalSq] using hcoercive n

end

end ProofProject
