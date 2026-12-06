module

public import ProofProject.SixNodeRootNormal

@[expose] public section


/-!
# Affine normal polynomials in root-value coordinates

For two distinct labelled roots `rho` and `sigma`, an affine polynomial is
equivalently specified by its two evaluations there.  These coordinates are
the ones used by the six-node one-crossing argument.
-/

namespace ProofProject

noncomputable section

/-- The affine polynomial with prescribed values `z 0` at `rho` and `z 1`
at `sigma`. -/
def sixNodeAffineFromRootValues
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Polynomial ℝ :=
  Polynomial.C (z 0 / (rho - sigma)) *
      (Polynomial.X - Polynomial.C sigma) +
    Polynomial.C (z 1 / (sigma - rho)) *
      (Polynomial.X - Polynomial.C rho)

theorem sixNodeAffineFromRootValues_natDegree_le_one
    (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    (sixNodeAffineFromRootValues rho sigma z).natDegree ≤ 1 := by
  unfold sixNodeAffineFromRootValues
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_X_sub_C_le sigma)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_X_sub_C_le rho)

@[simp]
theorem sixNodeAffineFromRootValues_eval_rho
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    (sixNodeAffineFromRootValues rho sigma z).eval rho = z 0 := by
  unfold sixNodeAffineFromRootValues
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, add_zero]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hne)

@[simp]
theorem sixNodeAffineFromRootValues_eval_sigma
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    (sixNodeAffineFromRootValues rho sigma z).eval sigma = z 1 := by
  unfold sixNodeAffineFromRootValues
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, zero_add]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)

/-- Root-value reconstruction is inverse to evaluation on affine
polynomials. -/
theorem sixNodeAffineFromRootValues_evals_eq
    {rho sigma : ℝ} (hne : rho ≠ sigma) {U : Polynomial ℝ}
    (hU : U.natDegree ≤ 1) :
    sixNodeAffineFromRootValues rho sigma ![U.eval rho, U.eval sigma] = U := by
  symm
  simpa [sixNodeAffineFromRootValues] using
    affinePolynomial_eq_of_two_evals hU hne

@[simp]
theorem sixNodeAffineFromRootValues_zero (rho sigma : ℝ) :
    sixNodeAffineFromRootValues rho sigma 0 = 0 := by
  simp [sixNodeAffineFromRootValues]

@[simp]
theorem sixNodeAffineFromRootValues_add
    (rho sigma : ℝ) (z z' : Fin 2 → ℝ) :
    sixNodeAffineFromRootValues rho sigma (z + z') =
      sixNodeAffineFromRootValues rho sigma z +
        sixNodeAffineFromRootValues rho sigma z' := by
  unfold sixNodeAffineFromRootValues
  simp only [Pi.add_apply, add_div, map_add]
  ring_nf

@[simp]
theorem sixNodeAffineFromRootValues_smul
    (rho sigma a : ℝ) (z : Fin 2 → ℝ) :
    sixNodeAffineFromRootValues rho sigma (a • z) =
      a • sixNodeAffineFromRootValues rho sigma z := by
  unfold sixNodeAffineFromRootValues
  rw [Polynomial.smul_eq_C_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show a * z 0 / (rho - sigma) = a * (z 0 / (rho - sigma)) by ring,
    show a * z 1 / (sigma - rho) = a * (z 1 / (sigma - rho)) by ring,
    map_mul, map_mul]
  ring

/-- The first coordinate direction is the normalized polynomial vanishing
at `sigma`. -/
theorem sixNodeAffineFromRootValues_firstBasis
    {rho sigma : ℝ} (_hne : rho ≠ sigma) (x : ℝ) :
    sixNodeAffineFromRootValues rho sigma ![x, 0] =
      Polynomial.C (x / (rho - sigma)) *
        (Polynomial.X - Polynomial.C sigma) := by
  simp [sixNodeAffineFromRootValues]

/-- The second coordinate direction is the normalized polynomial vanishing
at `rho`. -/
theorem sixNodeAffineFromRootValues_secondBasis
    {rho sigma : ℝ} (_hne : rho ≠ sigma) (y : ℝ) :
    sixNodeAffineFromRootValues rho sigma ![0, y] =
      Polynomial.C (y / (sigma - rho)) *
        (Polynomial.X - Polynomial.C rho) := by
  simp [sixNodeAffineFromRootValues]

/-- Linear conversion from the two root evaluations to the two affine
polynomial coefficients. -/
def sixNodeRootValuesToAffineCoefficientsLinear
    (rho sigma : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := fun j ↦
    (sixNodeAffineFromRootValues rho sigma z).coeff (j : ℕ)
  map_add' z z' := by
    funext j
    rw [sixNodeAffineFromRootValues_add, Polynomial.coeff_add]
    rfl
  map_smul' a z := by
    funext j
    rw [sixNodeAffineFromRootValues_smul, Polynomial.coeff_smul]
    rfl

/-- The root-value-to-coefficient map as a continuous linear map. -/
noncomputable def sixNodeRootValuesToAffineCoefficients
    (rho sigma : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (sixNodeRootValuesToAffineCoefficientsLinear rho sigma).toContinuousLinearMap

@[simp]
theorem sixNodeRootValuesToAffineCoefficients_apply
    (rho sigma : ℝ) (z : Fin 2 → ℝ) (j : Fin 2) :
    sixNodeRootValuesToAffineCoefficients rho sigma z j =
      (sixNodeAffineFromRootValues rho sigma z).coeff (j : ℕ) := rfl

end

end ProofProject
