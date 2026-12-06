module

public import ProofProject.SixNodeOrbitEndpointChordConvergence
public import ProofProject.SixNodeOrbitMovingBaseChartConstructor
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section


/-!
# Incoming-normal recurrence package for the six-node orbit

This module separates two issues which are logically distinct in the
one-crossing argument.

* The normal read intrinsically from the actual two-block returned weight is
  exactly the next incoming normal selected by the factor chain.
* A scalar cone decomposition turns the two one-face sign properties of the
  return into nonnegative multiplier and forcing coefficients.

The second statement is purely ordered-field algebra.  Thus the remaining
analytic input can be stated without committing to a choice of quotients.
-/

namespace ProofProject

noncomputable section

open Set Polynomial
open Filter SignType
open scoped Topology

namespace SixNodeOrbitNormalSequenceData

/-- The intrinsic lower moving-root normal of the actual two-block returned
weight is exactly the next lower incoming normal of the chosen factor chain. -/
theorem actualWeightMovingLowerRootNormalReturn_eq_next
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) :
    sixNodeActualWeightMovingLowerRootNormalReturn lam
        (spectralWeight (y (2 * (shift + n)))) =
      data.lowerIncomingNormal (n + 1) := by
  have hreturn :
      threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))) =
        spectralWeight (y (2 * (shift + (n + 1)))) := by
    have h := (threeStepOrbit_weight_return hblock (2 * (shift + n))).symm
    simpa [Nat.mul_add, Nat.add_assoc] using h
  have hKreturn :
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n))))) =
        (Polynomial.X - Polynomial.C (rho (n + 1))) *
          (Polynomial.X - Polynomial.C (sigma (n + 1))) := by
    rw [hreturn]
    exact data.explicitRecoveredQuadratic_factorization hord (n + 1)
  have hroot :
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitFactorCoordinates lam
            (threeStepWeightReturn lam
              (spectralWeight (y (2 * (shift + n)))))).2.1 =
        rho (n + 1) := by
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n)))))).coeff 0 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n)))))).coeff 1 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (data.root0 (n + 1)).2.1.2.trans
        (hord.2.2.1.trans (data.root0 (n + 1)).2.2.1)
  have hnormal :=
    data.factorCoordinateNormal_eq_normal0
      hord.injective hblock (n + 1)
  unfold sixNodeActualWeightMovingLowerRootNormalReturn
  dsimp only
  rw [hroot, hreturn]
  have heval := congrArg
    (fun U : Polynomial ℝ ↦ U.eval (rho (n + 1))) hnormal
  simpa [lowerIncomingNormal, sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients,
    sixNodeAffineCoefficientEval_apply] using heval

/-- The analogous exact identification at the upper labelled root. -/
theorem actualWeightMovingUpperRootNormalReturn_eq_next
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) :
    sixNodeActualWeightMovingUpperRootNormalReturn lam
        (spectralWeight (y (2 * (shift + n)))) =
      data.upperIncomingNormal (n + 1) := by
  have hreturn :
      threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))) =
        spectralWeight (y (2 * (shift + (n + 1)))) := by
    have h := (threeStepOrbit_weight_return hblock (2 * (shift + n))).symm
    simpa [Nat.mul_add, Nat.add_assoc] using h
  have hKreturn :
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n))))) =
        (Polynomial.X - Polynomial.C (rho (n + 1))) *
          (Polynomial.X - Polynomial.C (sigma (n + 1))) := by
    rw [hreturn]
    exact data.explicitRecoveredQuadratic_factorization hord (n + 1)
  have hroot :
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitFactorCoordinates lam
            (threeStepWeightReturn lam
              (spectralWeight (y (2 * (shift + n)))))).2.1 =
        sigma (n + 1) := by
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n)))))).coeff 0 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n)))))).coeff 1 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (data.root0 (n + 1)).2.1.2.trans
        (hord.2.2.1.trans (data.root0 (n + 1)).2.2.1)
  have hnormal :=
    data.factorCoordinateNormal_eq_normal0
      hord.injective hblock (n + 1)
  unfold sixNodeActualWeightMovingUpperRootNormalReturn
  dsimp only
  rw [hroot, hreturn]
  have heval := congrArg
    (fun U : Polynomial ℝ ↦ U.eval (sigma (n + 1))) hnormal
  simpa [upperIncomingNormal, sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients,
    sixNodeAffineCoefficientEval_apply] using heval

end SixNodeOrbitNormalSequenceData

/-- Scalar cone decomposition underlying the recurrence.

If `F` preserves the nonnegative `z` half-line, and its restriction to the
opposite face `y = 0` is a nonnegative multiple of `z`, then `F` is a sum of
a nonnegative multiple of `z` and a nonnegative multiple of `d * y²`.
No continuity, division choice, or analytic factorization is used here. -/
theorem exists_nonnegative_linear_square_decomposition
    {d z y F : ℝ} (hd : 0 < d)
    (hforward : 0 ≤ z → 0 ≤ F)
    (haxis : y = 0 → ∃ m : ℝ, 0 ≤ m ∧ F = m * z) :
    ∃ m q : ℝ, 0 ≤ m ∧ 0 ≤ q ∧
      F = m * z + d * y ^ 2 * q := by
  by_cases hy : y = 0
  · obtain ⟨m, hm, hF⟩ := haxis hy
    refine ⟨m, 0, hm, le_rfl, ?_⟩
    rw [hy]
    simpa using hF
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hdy : 0 < d * y ^ 2 := mul_pos hd hy2
  by_cases hz : 0 ≤ z
  · have hF : 0 ≤ F := hforward hz
    refine ⟨0, F / (d * y ^ 2), le_rfl,
      div_nonneg hF hdy.le, ?_⟩
    field_simp [hdy.ne']; ring
  have hzlt : z < 0 := lt_of_not_ge hz
  by_cases hF : F ≤ 0
  · refine ⟨F / z, 0,
      div_nonneg_of_nonpos hF hzlt.le, le_rfl, ?_⟩
    field_simp [hzlt.ne]; ring
  · have hFpos : 0 < F := lt_of_not_ge hF
    refine ⟨0, F / (d * y ^ 2), le_rfl,
      div_nonneg hFpos.le hdy.le, ?_⟩
    field_simp [hdy.ne']; ring

/-- A scalar return with derivative one at its fixed point is, on a small
axis segment, a nonnegative multiple of its input.  This is the precise
one-dimensional consequence of the actual first-jet calculation used below. -/
theorem exists_pos_radius_nonnegative_axis_multiplier
    {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (hf0 : f 0 = 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ z : ℝ, |z| < delta →
      ∃ m : ℝ, 0 ≤ m ∧ f z = m * z := by
  have hsignEventually : ∀ᶠ z in 𝓝 (0 : ℝ),
      sign (f z) = sign (z - 0) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos
      (by rw [hf.deriv]; norm_num) hf0
  obtain ⟨delta, hdelta, hsign⟩ :=
    Metric.eventually_nhds_iff.mp hsignEventually
  refine ⟨delta, hdelta, ?_⟩
  intro z hz
  have hdist : dist z 0 < delta := by
    simpa [Real.dist_eq] using hz
  have hs : sign (f z) = sign z := by
    simpa using hsign hdist
  by_cases hz0 : z = 0
  · subst z
    exact ⟨0, le_rfl, by simp [hf0]⟩
  rcases lt_or_gt_of_ne hz0 with hzneg | hzpos
  · have hfneg : f z < 0 := by
      rw [← sign_eq_neg_one_iff, hs, sign_eq_neg_one_iff]
      exact hzneg
    refine ⟨f z / z, div_nonneg_of_nonpos hfneg.le hzneg.le, ?_⟩
    field_simp [hz0]
  · have hfpos : 0 < f z := by
      rw [← sign_eq_one_iff, hs, sign_eq_one_iff]
      exact hzpos
    refine ⟨f z / z, div_nonneg hfpos.le hzpos.le, ?_⟩
    field_simp [hz0]

/-- The actual lower moving-root normal has derivative one along its own
root-value axis at every positive separated clean fixed-sheet base. -/
theorem hasDerivAt_sixNodeActualMovingLowerRootNormalReturn_pureLower
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    HasDerivAt
      (fun s : ℝ ↦ sixNodeActualMovingLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma ![s, 0]) 1 0 := by
  let F := sixNodeActualMovingLowerRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let e0 : Fin 2 → ℝ := ![1, 0]
  have hsmooth := contDiffAt_sixNodeActualMovingLowerRootNormalReturn
    hlam hw hsum hfixed hcoprime hK hrs
  have hF : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    hsmooth.differentiableAt (by simp) |>.hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F 0)
      (sixNodeCoordinateLine (0 : Fin 2 → ℝ) e0 0) := by
    simpa [sixNodeCoordinateLine] using hF
  have hline := hF'.comp_hasDerivAt 0
    (hasDerivAt_sixNodeCoordinateLine (0 : Fin 2 → ℝ) e0)
  have hfirst := sixNodeActualFactorNormalIncrement_fderiv_eq_zero
    hlam hw hsum hfixed hcoprime
  have hprojection :=
    sixNodeActualMovingLowerRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime hK hrs hfirst
  have hvalue : fderiv ℝ F 0 e0 = 1 := by
    rw [hprojection]
    simp [e0]
  rw [hvalue] at hline
  simpa [F, e0, sixNodeCoordinateLine, Function.comp_def] using hline

/-- The upper moving-root normal has the symmetric derivative-one axis. -/
theorem hasDerivAt_sixNodeActualMovingUpperRootNormalReturn_pureUpper
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    HasDerivAt
      (fun s : ℝ ↦ sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma ![0, s]) 1 0 := by
  let F := sixNodeActualMovingUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let e1 : Fin 2 → ℝ := ![0, 1]
  have hsmooth := contDiffAt_sixNodeActualMovingUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime hK hrs
  have hF : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    hsmooth.differentiableAt (by simp) |>.hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F 0)
      (sixNodeCoordinateLine (0 : Fin 2 → ℝ) e1 0) := by
    simpa [sixNodeCoordinateLine] using hF
  have hline := hF'.comp_hasDerivAt 0
    (hasDerivAt_sixNodeCoordinateLine (0 : Fin 2 → ℝ) e1)
  have hfirst := sixNodeActualFactorNormalIncrement_fderiv_eq_zero
    hlam hw hsum hfixed hcoprime
  have hprojection :=
    sixNodeActualMovingUpperRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime hK hrs hfirst
  have hvalue : fderiv ℝ F 0 e1 = 1 := by
    rw [hprojection]
    simp [e1]
  rw [hvalue] at hline
  simpa [F, e1, sixNodeCoordinateLine, Function.comp_def] using hline

/-- The canonical curvature barrier and the derivative-one axis jets together
give exactly the local cone properties needed by the scalar decomposition.
This is pointwise in the clean fixed-sheet base. -/
theorem exists_sixNodeActualMovingRootNormalReturn_local_coneControl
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
    (hrho : rho ∈ Set.Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Set.Ioo (lam 3) (lam 4)) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      |x| < delta → |y| < delta →
        (0 ≤ x → 0 ≤ sixNodeActualMovingLowerRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) ∧
        (0 ≤ y → 0 ≤ sixNodeActualMovingUpperRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) ∧
        (y = 0 → ∃ m : ℝ, 0 ≤ m ∧
          sixNodeActualMovingLowerRootNormalReturn
            hord.injective hw hsum hfixed hcoprime rho sigma ![x, y] =
              m * x) ∧
        (x = 0 → ∃ m : ℝ, 0 ≤ m ∧
          sixNodeActualMovingUpperRootNormalReturn
            hord.injective hw hsum hfixed hcoprime rho sigma ![x, y] =
              m * y) := by
  have hrs : rho < sigma :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)
  obtain ⟨deltaBarrier, hdeltaBarrier, hbarrier⟩ :=
    exists_sixNodeActualMovingRootNormalReturn_joint_nonneg_barrier
      hord hw hsum hfixed hcoprime hK hrho hsigma
  have hLowerDeriv :=
    hasDerivAt_sixNodeActualMovingLowerRootNormalReturn_pureLower
      hord.injective hw hsum hfixed hcoprime hK hrs
  have hLowerZero :
      (fun s : ℝ ↦ sixNodeActualMovingLowerRootNormalReturn
        hord.injective hw hsum hfixed hcoprime rho sigma ![s, 0]) 0 = 0 := by
    change sixNodeActualMovingLowerRootNormalReturn
      hord.injective hw hsum hfixed hcoprime rho sigma ![0, 0] = 0
    rw [show (![0, 0] : Fin 2 → ℝ) = 0 by
      funext i
      fin_cases i <;> rfl]
    exact sixNodeActualMovingLowerRootNormalReturn_zero
      hord.injective hw hsum hfixed hcoprime rho sigma
  obtain ⟨deltaLower, hdeltaLower, hlowerAxis⟩ :=
    exists_pos_radius_nonnegative_axis_multiplier hLowerDeriv hLowerZero
  have hUpperDeriv :=
    hasDerivAt_sixNodeActualMovingUpperRootNormalReturn_pureUpper
      hord.injective hw hsum hfixed hcoprime hK hrs
  have hUpperZero :
      (fun s : ℝ ↦ sixNodeActualMovingUpperRootNormalReturn
        hord.injective hw hsum hfixed hcoprime rho sigma ![0, s]) 0 = 0 := by
    change sixNodeActualMovingUpperRootNormalReturn
      hord.injective hw hsum hfixed hcoprime rho sigma ![0, 0] = 0
    rw [show (![0, 0] : Fin 2 → ℝ) = 0 by
      funext i
      fin_cases i <;> rfl]
    exact sixNodeActualMovingUpperRootNormalReturn_zero
      hord.injective hw hsum hfixed hcoprime rho sigma
  obtain ⟨deltaUpper, hdeltaUpper, hupperAxis⟩ :=
    exists_pos_radius_nonnegative_axis_multiplier hUpperDeriv hUpperZero
  let delta := min deltaBarrier (min deltaLower deltaUpper)
  have hdelta : 0 < delta := by
    exact lt_min hdeltaBarrier (lt_min hdeltaLower hdeltaUpper)
  refine ⟨delta, hdelta, ?_⟩
  intro x y hx hy
  have hleBarrier : delta ≤ deltaBarrier := min_le_left _ _
  have hleLower : delta ≤ deltaLower :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hleUpper : delta ≤ deltaUpper :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbar := hbarrier x y
    (hx.trans_le hleBarrier) (hy.trans_le hleBarrier)
  refine ⟨hbar.1, hbar.2, ?_, ?_⟩
  · intro hy0
    subst y
    simpa using hlowerAxis x (hx.trans_le hleLower)
  · intro hx0
    subst x
    simpa using hupperAxis y (hy.trans_le hleUpper)

/-- The two exact one-face properties needed to choose nonnegative
coefficients in both incoming-normal recurrences.

`lower_axis` and `upper_axis` are stated only on the opposite
normal face. They are strictly weaker than a full analytic factorization, but they retain the necessary sign at negative inputs and the
exact vanishing at the origin. -/
structure SixNodeIncomingNormalConeControl
    {lam : Fin 6 → ℝ} {weight : ℕ → Fin 6 → ℝ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma) : Prop where
  lower_forward : ∀ n, 0 ≤ data.lowerIncomingNormal n →
    0 ≤ data.lowerIncomingNormal (n + 1)
  upper_forward : ∀ n, 0 ≤ data.upperIncomingNormal n →
    0 ≤ data.upperIncomingNormal (n + 1)
  lower_axis : ∀ n, data.upperIncomingNormal n = 0 →
    ∃ m : ℝ, 0 ≤ m ∧
      data.lowerIncomingNormal (n + 1) =
        m * data.lowerIncomingNormal n
  upper_axis : ∀ n, data.lowerIncomingNormal n = 0 →
    ∃ m : ℝ, 0 ≤ m ∧
      data.upperIncomingNormal (n + 1) =
        m * data.upperIncomingNormal n

/-- The named coefficient package consumed by the positive one-crossing
convergence theorem. -/
structure SixNodeNonnegativeIncomingNormalRecurrence
    {lam : Fin 6 → ℝ} {weight : ℕ → Fin 6 → ℝ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma) where
  multiplierRho : ℕ → ℝ
  multiplierSigma : ℕ → ℝ
  forcingCoeffRho : ℕ → ℝ
  forcingCoeffSigma : ℕ → ℝ
  multiplierRho_nonneg : ∀ n, 0 ≤ multiplierRho n
  multiplierSigma_nonneg : ∀ n, 0 ≤ multiplierSigma n
  forcingCoeffRho_nonneg : ∀ n, 0 ≤ forcingCoeffRho n
  forcingCoeffSigma_nonneg : ∀ n, 0 ≤ forcingCoeffSigma n
  lower_recurrence : ∀ n, data.lowerIncomingNormal (n + 1) =
    multiplierRho n * data.lowerIncomingNormal n +
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2 * forcingCoeffRho n
  upper_recurrence : ∀ n, data.upperIncomingNormal (n + 1) =
    multiplierSigma n * data.upperIncomingNormal n +
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n

namespace SixNodeIncomingNormalConeControl

/-- Pointwise cone control canonically supplies all four nonnegative
coefficient sequences and both exact recurrences. -/
theorem exists_nonnegativeRecurrence
    {lam : Fin 6 → ℝ} {weight : ℕ → Fin 6 → ℝ}
    {rho sigma : ℕ → ℝ}
    {data : SixNodeOrbitNormalSequenceData lam weight rho sigma}
    (control : SixNodeIncomingNormalConeControl data) :
    Nonempty (SixNodeNonnegativeIncomingNormalRecurrence data) := by
  have hlower : ∀ n, ∃ m q : ℝ, 0 ≤ m ∧ 0 ≤ q ∧
      data.lowerIncomingNormal (n + 1) =
        m * data.lowerIncomingNormal n +
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2 * q := by
    intro n
    exact exists_nonnegative_linear_square_decomposition
      (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2)
      (control.lower_forward n) (control.lower_axis n)
  have hupper : ∀ n, ∃ m q : ℝ, 0 ≤ m ∧ 0 ≤ q ∧
      data.upperIncomingNormal (n + 1) =
        m * data.upperIncomingNormal n +
          sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2 * q := by
    intro n
    exact exists_nonnegative_linear_square_decomposition
      (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1)
      (control.upper_forward n) (control.upper_axis n)
  choose multiplierRho forcingCoeffRho hMultiplierRho
    hForcingCoeffRho hrecRho using hlower
  choose multiplierSigma forcingCoeffSigma hMultiplierSigma
    hForcingCoeffSigma hrecSigma using hupper
  exact ⟨{
    multiplierRho := multiplierRho
    multiplierSigma := multiplierSigma
    forcingCoeffRho := forcingCoeffRho
    forcingCoeffSigma := forcingCoeffSigma
    multiplierRho_nonneg := hMultiplierRho
    multiplierSigma_nonneg := hMultiplierSigma
    forcingCoeffRho_nonneg := hForcingCoeffRho
    forcingCoeffSigma_nonneg := hForcingCoeffSigma
    lower_recurrence := hrecRho
    upper_recurrence := hrecSigma }⟩

end SixNodeIncomingNormalConeControl

namespace SixNodeOrbitMovingBaseChartData

/-- Every selected moving base has a positive pointwise cone radius.  If the
actual orbit normals lie inside those radii, the intrinsic-return identities
transport the local curvature/first-jet result to the exact sequence-level
cone control.

The radii are intentionally pointwise: this theorem does not assert the
uniform compact-tube lower bound which is absent from the current chart API. -/
theorem exists_pointwise_incomingNormalConeRadii
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data) :
    ∃ delta : ℕ → ℝ, (∀ n, 0 < delta n) ∧
      ((∀ n, |data.lowerIncomingNormal n| < delta n ∧
          |data.upperIncomingNormal n| < delta n) →
        SixNodeIncomingNormalConeControl data) := by
  have hlocal : ∀ n, ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      |x| < delta → |y| < delta →
        (0 ≤ x → 0 ≤ sixNodeActualMovingLowerRootNormalReturn
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n) ![x, y]) ∧
        (0 ≤ y → 0 ≤ sixNodeActualMovingUpperRootNormalReturn
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n) ![x, y]) ∧
        (y = 0 → ∃ m : ℝ, 0 ≤ m ∧
          sixNodeActualMovingLowerRootNormalReturn
            hord.injective (chart.base_positive n) (chart.base_sum n)
              (chart.base_fixed n) (chart.base_coprime n)
              (rho n) (sigma n) ![x, y] = m * x) ∧
        (x = 0 → ∃ m : ℝ, 0 ≤ m ∧
          sixNodeActualMovingUpperRootNormalReturn
            hord.injective (chart.base_positive n) (chart.base_sum n)
              (chart.base_fixed n) (chart.base_coprime n)
              (rho n) (sigma n) ![x, y] = m * y) := by
    intro n
    exact exists_sixNodeActualMovingRootNormalReturn_local_coneControl
      hord (chart.base_positive n) (chart.base_sum n)
        (chart.base_fixed n) (chart.base_coprime n)
        (chart.base_quadratic n) (data.root0 n).2.1 (data.root0 n).2.2
  choose delta hdelta hcone using hlocal
  refine ⟨delta, hdelta, ?_⟩
  intro hsmall
  have hlowerEq (n : ℕ) :
      sixNodeActualMovingLowerRootNormalReturn
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
        data.lowerIncomingNormal (n + 1) := by
    calc
      sixNodeActualMovingLowerRootNormalReturn
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
          sixNodeActualWeightMovingLowerRootNormalReturn lam
            (spectralWeight (y (2 * (shift + n)))) :=
        sixNodeActualMovingLowerRootNormalReturn_eq_weight
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n]
            (chart.reconstruct n)
      _ = data.lowerIncomingNormal (n + 1) :=
        data.actualWeightMovingLowerRootNormalReturn_eq_next
          hord hblock n
  have hupperEq (n : ℕ) :
      sixNodeActualMovingUpperRootNormalReturn
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
        data.upperIncomingNormal (n + 1) := by
    calc
      sixNodeActualMovingUpperRootNormalReturn
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
          sixNodeActualWeightMovingUpperRootNormalReturn lam
            (spectralWeight (y (2 * (shift + n)))) :=
        sixNodeActualMovingUpperRootNormalReturn_eq_weight
          hord.injective (chart.base_positive n) (chart.base_sum n)
            (chart.base_fixed n) (chart.base_coprime n)
            (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n]
            (chart.reconstruct n)
      _ = data.upperIncomingNormal (n + 1) :=
        data.actualWeightMovingUpperRootNormalReturn_eq_next
          hord hblock n
  refine {
    lower_forward := ?_
    upper_forward := ?_
    lower_axis := ?_
    upper_axis := ?_ }
  · intro n hn
    have h := (hcone n (data.lowerIncomingNormal n)
      (data.upperIncomingNormal n) (hsmall n).1 (hsmall n).2).1 hn
    rwa [hlowerEq n] at h
  · intro n hn
    have h := (hcone n (data.lowerIncomingNormal n)
      (data.upperIncomingNormal n) (hsmall n).1 (hsmall n).2).2.1 hn
    rwa [hupperEq n] at h
  · intro n hn
    obtain ⟨m, hm, heq⟩ :=
      (hcone n (data.lowerIncomingNormal n)
        (data.upperIncomingNormal n) (hsmall n).1 (hsmall n).2).2.2.1 hn
    refine ⟨m, hm, ?_⟩
    rwa [hlowerEq n] at heq
  · intro n hn
    obtain ⟨m, hm, heq⟩ :=
      (hcone n (data.lowerIncomingNormal n)
        (data.upperIncomingNormal n) (hsmall n).1 (hsmall n).2).2.2.2 hn
    refine ⟨m, hm, ?_⟩
    rwa [hupperEq n] at heq

/-- Consumer: the exact cone-control package supplies precisely
the nonnegative recurrences required by the actual-boundary/chord endpoint
convergence theorem. -/
theorem roots_tendsto_of_actualBoundaryControl_endpointChordAlgebra_and_coneControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (boundary : ActualBoundaryDividedRootIncrementControl hord data chart)
    (control : SixNodeIncomingNormalConeControl data) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Set.Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Set.Icc (lam 3) (lam 4) ∧
      Filter.Tendsto rho Filter.atTop (nhds rhoStar) ∧
      Filter.Tendsto sigma Filter.atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  obtain ⟨recurrence⟩ := control.exists_nonnegativeRecurrence
  exact chart.roots_tendsto_of_actualBoundaryControl_and_endpointChordAlgebra
    hord hblock hnonzero data boundary
      recurrence.multiplierRho_nonneg
      recurrence.multiplierSigma_nonneg
      recurrence.forcingCoeffRho_nonneg
      recurrence.forcingCoeffSigma_nonneg
      recurrence.lower_recurrence recurrence.upper_recurrence

end SixNodeOrbitMovingBaseChartData

end

end ProofProject
