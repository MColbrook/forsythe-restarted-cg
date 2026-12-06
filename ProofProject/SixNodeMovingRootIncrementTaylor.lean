module

public import ProofProject.QuadraticRemainder
public import ProofProject.SixNodeMovingRootChordCoercivity

@[expose] public section


/-!
# First-order increments of the returned six-node roots

The transverse quadratic shear is diagonal when expressed in the values of
the incoming affine normal at the two separated roots.  Combining its exact
rootwise formula with the simple-root chain rule gives the complete first jet
of both returned roots.  The final lemmas package the remaining nonlinear
part as a local quadratic Taylor remainder.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 1000000

/-- Exact radial first derivative of the returned lower root. -/
theorem hasDerivAt_sixNodeActualReturnedLowerRoot_smul_exact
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
    (hrs : rho < sigma) (e : Fin 2 → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • e))
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho * e 0) /
        (sigma - rho)) 0 := by
  let c : ℝ → (Fin 2 → ℝ) := fun s ↦
    sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let dc := deriv c 0
  have hc : HasDerivAt c dc 0 := by
    dsimp [c, dc]
    exact hasDerivAt_sixNodeActualReturnedQuadraticCoefficients_smul
      hlam hw hsum hfixed hcoprime rho sigma e
  have hcbase : c 0 =
      sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    dsimp [c]
    rw [zero_smul, sixNodeActualReturnedQuadraticCoefficients_zero]
  have hk0 : c 0 0 = rho * sigma := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : c 0 1 = -(rho + sigma) := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hKrho : (sixNodeExplicitRecoveredQuadratic lam w).eval rho = 0 := by
    rw [hK]
    simp
  have hjet : dc 1 * rho + dc 0 =
      (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        (sixNodeNodalPolynomial lam).eval rho * e 0 := by
    have h :=
      sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_shear
        hlam hw hsum hfixed hcoprime rho sigma e hKrho
    rw [sixNodeAffineFromRootValues_eval_rho hrs.ne] at h
    simpa [c, dc] using h
  have hroot := HasDerivAt.sixNodeLowerRootOfCoefficients
    hc hk0 hk1 hrs
  rw [hjet] at hroot
  change HasDerivAt
    (fun s : ℝ ↦ sixNodeLowerRootOfCoefficients
      (sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • e))) _ 0
  simpa [c] using hroot

/-- Exact radial first derivative of the returned upper root. -/
theorem hasDerivAt_sixNodeActualReturnedUpperRoot_smul_exact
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
    (hrs : rho < sigma) (e : Fin 2 → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • e))
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma * e 1) /
        (rho - sigma)) 0 := by
  let c : ℝ → (Fin 2 → ℝ) := fun s ↦
    sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let dc := deriv c 0
  have hc : HasDerivAt c dc 0 := by
    dsimp [c, dc]
    exact hasDerivAt_sixNodeActualReturnedQuadraticCoefficients_smul
      hlam hw hsum hfixed hcoprime rho sigma e
  have hcbase : c 0 =
      sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    dsimp [c]
    rw [zero_smul, sixNodeActualReturnedQuadraticCoefficients_zero]
  have hk0 : c 0 0 = rho * sigma := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : c 0 1 = -(rho + sigma) := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hKsigma : (sixNodeExplicitRecoveredQuadratic lam w).eval sigma = 0 := by
    rw [hK]
    simp
  have hjet : dc 1 * sigma + dc 0 =
      (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        (sixNodeNodalPolynomial lam).eval sigma * e 1 := by
    have h :=
      sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_shear
        hlam hw hsum hfixed hcoprime rho sigma e hKsigma
    rw [sixNodeAffineFromRootValues_eval_sigma hrs.ne] at h
    simpa [c, dc] using h
  have hroot := HasDerivAt.sixNodeUpperRootOfCoefficients
    hc hk0 hk1 hrs
  rw [hjet] at hroot
  change HasDerivAt
    (fun s : ℝ ↦ sixNodeUpperRootOfCoefficients
      (sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • e))) _ 0
  simpa [c] using hroot

/-- The Fréchet derivative of the returned lower root is diagonal in the
two root-value coordinates. -/
theorem sixNodeActualReturnedLowerRoot_fderiv_apply_exact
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
    (hrs : rho < sigma) (e : Fin 2 → ℝ) :
    fderiv ℝ
        (sixNodeActualReturnedLowerRoot
          hlam hw hsum hfixed hcoprime rho sigma) 0 e =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho * e 0) /
        (sigma - rho) := by
  let f := sixNodeActualReturnedLowerRoot
    hlam hw hsum hfixed hcoprime rho sigma
  have hf : DifferentiableAt ℝ f 0 :=
    (contDiffAt_sixNodeActualReturnedLowerRoot
      hlam hw hsum hfixed hcoprime hK hrs).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ s • e) e 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const e)
  have hchain : HasDerivAt (fun s : ℝ ↦ f (s • e))
      (fderiv ℝ f 0 e) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hexact := hasDerivAt_sixNodeActualReturnedLowerRoot_smul_exact
    hlam hw hsum hfixed hcoprime hK hrs e
  change fderiv ℝ f 0 e = _
  exact hchain.unique (by simpa [f] using hexact)

/-- The Fréchet derivative of the returned upper root is diagonal in the
two root-value coordinates. -/
theorem sixNodeActualReturnedUpperRoot_fderiv_apply_exact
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
    (hrs : rho < sigma) (e : Fin 2 → ℝ) :
    fderiv ℝ
        (sixNodeActualReturnedUpperRoot
          hlam hw hsum hfixed hcoprime rho sigma) 0 e =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma * e 1) /
        (rho - sigma) := by
  let f := sixNodeActualReturnedUpperRoot
    hlam hw hsum hfixed hcoprime rho sigma
  have hf : DifferentiableAt ℝ f 0 :=
    (contDiffAt_sixNodeActualReturnedUpperRoot
      hlam hw hsum hfixed hcoprime hK hrs).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ s • e) e 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const e)
  have hchain : HasDerivAt (fun s : ℝ ↦ f (s • e))
      (fderiv ℝ f 0 e) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hexact := hasDerivAt_sixNodeActualReturnedUpperRoot_smul_exact
    hlam hw hsum hfixed hcoprime hK hrs e
  change fderiv ℝ f 0 e = _
  exact hchain.unique (by simpa [f] using hexact)

/-- The returned lower-root increment is its explicit diagonal linear drift
plus a locally uniform quadratic remainder. -/
theorem exists_sixNodeActualReturnedLowerRoot_quadratic_remainder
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
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z : Fin 2 → ℝ,
      ‖z‖ < r →
        |sixNodeActualReturnedLowerRoot
              hlam hw hsum hfixed hcoprime rho sigma z - rho -
            (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
                (sixNodeNodalPolynomial lam).eval rho * z 0) /
              (sigma - rho))| ≤
          C * ‖z‖ ^ 2 := by
  let f := sixNodeActualReturnedLowerRoot
    hlam hw hsum hfixed hcoprime rho sigma
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeActualReturnedLowerRoot
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num)
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hf
  refine ⟨C, r, hC, hr, ?_⟩
  intro z hz
  have h := hbound z (by simpa using hz)
  have hfzero : f 0 = rho := by
    exact sixNodeActualReturnedLowerRoot_zero
      hlam hw hsum hfixed hcoprime hK hrs
  have hdf : fderiv ℝ f 0 z =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho * z 0) /
        (sigma - rho) := by
    simpa [f] using sixNodeActualReturnedLowerRoot_fderiv_apply_exact
      hlam hw hsum hfixed hcoprime hK hrs z
  rw [sub_zero, hfzero, hdf, Real.norm_eq_abs] at h
  simpa [f] using h

/-- The returned upper-root increment is its explicit diagonal linear drift
plus a locally uniform quadratic remainder. -/
theorem exists_sixNodeActualReturnedUpperRoot_quadratic_remainder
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
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z : Fin 2 → ℝ,
      ‖z‖ < r →
        |sixNodeActualReturnedUpperRoot
              hlam hw hsum hfixed hcoprime rho sigma z - sigma -
            (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
                (sixNodeNodalPolynomial lam).eval sigma * z 1) /
              (rho - sigma))| ≤
          C * ‖z‖ ^ 2 := by
  let f := sixNodeActualReturnedUpperRoot
    hlam hw hsum hfixed hcoprime rho sigma
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeActualReturnedUpperRoot
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num)
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hf
  refine ⟨C, r, hC, hr, ?_⟩
  intro z hz
  have h := hbound z (by simpa using hz)
  have hfzero : f 0 = sigma := by
    exact sixNodeActualReturnedUpperRoot_zero
      hlam hw hsum hfixed hcoprime hK hrs
  have hdf : fderiv ℝ f 0 z =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma * z 1) /
        (rho - sigma) := by
    simpa [f] using sixNodeActualReturnedUpperRoot_fderiv_apply_exact
      hlam hw hsum hfixed hcoprime hK hrs z
  rw [sub_zero, hfzero, hdf, Real.norm_eq_abs] at h
  simpa [f] using h

end

end ProofProject
