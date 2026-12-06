module

public import ProofProject.SixNodeQuadraticGcdAllocationBranches
public import ProofProject.SixNodeQuadraticGcdCubicStateChart

@[expose] public section


/-!
# First jets of the two quadratic-gcd allocation branches

The oriented Morse roots in `SixNodeQuadraticGcdSplitRootData` give two
incoming-cubic tangent polynomials.  The same allocation takes the two
positive Morse branches, while the mixed allocation reverses the second
one.  Evaluation at the two distinct tied roots proves that these tangent
polynomials are independent.  This is the two-dimensional crossing plane
inside the collision-safe cubic state chart.
-/

namespace ProofProject

noncomputable section

open Polynomial

@[simp]
theorem threeLinearFactorProduct_coeff_zero (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 0 = -x * y * z := by
  simp [Polynomial.coeff_zero_eq_eval_zero]

@[simp]
theorem threeLinearFactorProduct_coeff_one (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 1 =
      x * y + x * z + y * z := by
  have hpoly :
      (X - C x) * (X - C y) * (X - C z) =
        X ^ 3 - C (x + y + z) * X ^ 2 +
          C (x * y + x * z + y * z) * X - C (x * y * z) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly]
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X, coeff_C, if_false, if_true]
  norm_num

@[simp]
theorem threeLinearFactorProduct_coeff_two (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 2 =
      -(x + y + z) := by
  have hpoly :
      (X - C x) * (X - C y) * (X - C z) =
        X ^ 3 - C (x + y + z) * X ^ 2 +
          C (x * y + x * z + y * z) * X - C (x * y * z) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly]
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X, coeff_C, if_false, if_true]
  norm_num

@[simp]
theorem twoLinearFactorProduct_coeff_zero (x y : ℝ) :
    ((X - C x) * (X - C y)).coeff 0 = x * y := by
  simp [Polynomial.coeff_zero_eq_eval_zero]

@[simp]
theorem twoLinearFactorProduct_coeff_one (x y : ℝ) :
    ((X - C x) * (X - C y)).coeff 1 = -(x + y) := by
  have hpoly :
      (X - C x) * (X - C y) = X ^ 2 - C (x + y) * X + C (x * y) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X,
    coeff_C, if_false, if_true]
  norm_num

@[simp]
theorem twoLinearFactorProduct_coeff_two (x y : ℝ) :
    ((X - C x) * (X - C y)).coeff 2 = 1 := by
  have hpoly :
      (X - C x) * (X - C y) = X ^ 2 - C (x + y) * X + C (x * y) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X,
    coeff_C, if_false, if_true]
  norm_num

/-- Positive-sign tangent polynomial of the same allocation.  The actual
derivative of the incoming cubic is its negative. -/
def SixNodeQuadraticGcdSplitRootData.sameIncomingTangent
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    Polynomial ℝ :=
  (X - C a) *
    (C (deriv (fun q ↦ d.root q 0) 0) * (X - C r₁) +
      C (deriv (fun q ↦ d.root q 2) 0) * (X - C r₀))

/-- Positive-sign tangent polynomial of the mixed allocation.  The actual
derivative of the incoming cubic is its negative. -/
def SixNodeQuadraticGcdSplitRootData.mixedIncomingTangent
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    Polynomial ℝ :=
  (X - C a) *
    (C (deriv (fun q ↦ d.root q 0) 0) * (X - C r₁) -
      C (deriv (fun q ↦ d.root q 2) 0) * (X - C r₀))

@[simp]
theorem SixNodeQuadraticGcdSplitRootData.sameIncomingTangent_coeff_zero
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.sameIncomingTangent.coeff 0 =
      deriv (fun q ↦ d.root q 0) 0 * a * r₁ +
        deriv (fun q ↦ d.root q 2) 0 * a * r₀ := by
  have ht :
      d.sameIncomingTangent =
        C (deriv (fun q ↦ d.root q 0) 0) * ((X - C a) * (X - C r₁)) +
          C (deriv (fun q ↦ d.root q 2) 0) * ((X - C a) * (X - C r₀)) := by
    unfold sameIncomingTangent
    ring
  rw [ht, coeff_add, coeff_C_mul, coeff_C_mul,
    twoLinearFactorProduct_coeff_zero, twoLinearFactorProduct_coeff_zero]
  ring

@[simp]
theorem SixNodeQuadraticGcdSplitRootData.sameIncomingTangent_coeff_one
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.sameIncomingTangent.coeff 1 =
      -(deriv (fun q ↦ d.root q 0) 0 * (a + r₁) +
        deriv (fun q ↦ d.root q 2) 0 * (a + r₀)) := by
  have ht :
      d.sameIncomingTangent =
        C (deriv (fun q ↦ d.root q 0) 0) * ((X - C a) * (X - C r₁)) +
          C (deriv (fun q ↦ d.root q 2) 0) * ((X - C a) * (X - C r₀)) := by
    unfold sameIncomingTangent
    ring
  rw [ht, coeff_add, coeff_C_mul, coeff_C_mul,
    twoLinearFactorProduct_coeff_one, twoLinearFactorProduct_coeff_one]
  ring

@[simp]
theorem SixNodeQuadraticGcdSplitRootData.sameIncomingTangent_coeff_two
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.sameIncomingTangent.coeff 2 =
      deriv (fun q ↦ d.root q 0) 0 + deriv (fun q ↦ d.root q 2) 0 := by
  have ht :
      d.sameIncomingTangent =
        C (deriv (fun q ↦ d.root q 0) 0) * ((X - C a) * (X - C r₁)) +
          C (deriv (fun q ↦ d.root q 2) 0) * ((X - C a) * (X - C r₀)) := by
    unfold sameIncomingTangent
    ring
  rw [ht, coeff_add, coeff_C_mul, coeff_C_mul,
    twoLinearFactorProduct_coeff_two, twoLinearFactorProduct_coeff_two]
  ring

@[simp]
theorem SixNodeQuadraticGcdSplitRootData.mixedIncomingTangent_coeff_zero
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.mixedIncomingTangent.coeff 0 =
      deriv (fun q ↦ d.root q 0) 0 * a * r₁ -
        deriv (fun q ↦ d.root q 2) 0 * a * r₀ := by
  have ht :
      d.mixedIncomingTangent =
        C (deriv (fun q ↦ d.root q 0) 0) * ((X - C a) * (X - C r₁)) -
          C (deriv (fun q ↦ d.root q 2) 0) * ((X - C a) * (X - C r₀)) := by
    unfold mixedIncomingTangent
    ring
  rw [ht, coeff_sub, coeff_C_mul, coeff_C_mul,
    twoLinearFactorProduct_coeff_zero, twoLinearFactorProduct_coeff_zero]
  ring

@[simp]
theorem SixNodeQuadraticGcdSplitRootData.mixedIncomingTangent_coeff_one
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.mixedIncomingTangent.coeff 1 =
      -(deriv (fun q ↦ d.root q 0) 0 * (a + r₁) -
        deriv (fun q ↦ d.root q 2) 0 * (a + r₀)) := by
  have ht :
      d.mixedIncomingTangent =
        C (deriv (fun q ↦ d.root q 0) 0) * ((X - C a) * (X - C r₁)) -
          C (deriv (fun q ↦ d.root q 2) 0) * ((X - C a) * (X - C r₀)) := by
    unfold mixedIncomingTangent
    ring
  rw [ht, coeff_sub, coeff_C_mul, coeff_C_mul,
    twoLinearFactorProduct_coeff_one, twoLinearFactorProduct_coeff_one]
  ring

@[simp]
theorem SixNodeQuadraticGcdSplitRootData.mixedIncomingTangent_coeff_two
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.mixedIncomingTangent.coeff 2 =
      deriv (fun q ↦ d.root q 0) 0 - deriv (fun q ↦ d.root q 2) 0 := by
  have ht :
      d.mixedIncomingTangent =
        C (deriv (fun q ↦ d.root q 0) 0) * ((X - C a) * (X - C r₁)) -
          C (deriv (fun q ↦ d.root q 2) 0) * ((X - C a) * (X - C r₀)) := by
    unfold mixedIncomingTangent
    ring
  rw [ht, coeff_sub, coeff_C_mul, coeff_C_mul,
    twoLinearFactorProduct_coeff_two, twoLinearFactorProduct_coeff_two]
  ring

theorem SixNodeQuadraticGcdSplitRootData.sameIncomingTangent_natDegree_le_two
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.sameIncomingTangent.natDegree ≤ 2 := by
  unfold sameIncomingTangent
  have hout : (X - C a).natDegree ≤ 1 :=
    (isMonicOfDegree_X_sub_one a).natDegree_eq.le
  have h₀ : (C (deriv (fun q ↦ d.root q 0) 0) *
      (X - C r₁)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₁).natDegree_eq.le
  have h₁ : (C (deriv (fun q ↦ d.root q 2) 0) *
      (X - C r₀)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₀).natDegree_eq.le
  exact Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add hout
      ((Polynomial.natDegree_add_le _ _).trans (max_le h₀ h₁))).trans
        (by omega))

theorem SixNodeQuadraticGcdSplitRootData.mixedIncomingTangent_natDegree_le_two
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.mixedIncomingTangent.natDegree ≤ 2 := by
  unfold mixedIncomingTangent
  have hout : (X - C a).natDegree ≤ 1 :=
    (isMonicOfDegree_X_sub_one a).natDegree_eq.le
  have h₀ : (C (deriv (fun q ↦ d.root q 0) 0) *
      (X - C r₁)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₁).natDegree_eq.le
  have h₁ : (C (deriv (fun q ↦ d.root q 2) 0) *
      (X - C r₀)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₀).natDegree_eq.le
  exact Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add hout
      ((Polynomial.natDegree_sub_le _ _).trans (max_le h₀ h₁))).trans
        (by omega))

/-! ## Identification with the actual allocation first jets -/

/-- The lower three coefficients of the same-allocation cubic have exactly
the first jet represented by the negative explicit tangent polynomial. -/
theorem SixNodeQuadraticGcdSplitRootData.hasDerivAt_sameLeft_coefficients
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    HasDerivAt
      (fun q ↦ fun j : Fin 3 ↦
        (sixNodeQuadraticGcdSameLeft (d.root q)).coeff (j : ℕ))
      (fun j : Fin 3 ↦ (-d.sameIncomingTangent).coeff (j : ℕ)) 0 := by
  rw [hasDerivAt_pi]
  intro j
  have h₀ := (d.root_analyticAt 0).differentiableAt.hasDerivAt
  have h₂ := (d.root_analyticAt 2).differentiableAt.hasDerivAt
  have h₄ := (d.root_analyticAt 4).differentiableAt.hasDerivAt
  fin_cases j
  · have hraw := ((h₀.mul h₂).mul h₄).neg
    convert hraw using 1
    · funext q
      simp [sixNodeQuadraticGcdSameLeft]
    · simp [d.root_zero, d.simple_firstJets.1] <;> ring
  · have hraw := ((h₀.mul h₂).add (h₀.mul h₄)).add
      (h₂.mul h₄)
    convert hraw using 1
    · funext q
      simp [sixNodeQuadraticGcdSameLeft]
    · simp [d.root_zero, d.simple_firstJets.1] <;> ring
  · have hraw := ((h₀.add h₂).add h₄).neg
    convert hraw using 1
    · funext q
      simp [sixNodeQuadraticGcdSameLeft]
    · simp [d.root_zero, d.simple_firstJets.1] <;> ring

/-- The mixed-allocation coefficient curve has the sign-reversed second
Morse slope, hence the negative mixed tangent polynomial. -/
theorem SixNodeQuadraticGcdSplitRootData.hasDerivAt_mixedLeft_coefficients
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    HasDerivAt
      (fun q ↦ fun j : Fin 3 ↦
        (sixNodeQuadraticGcdMixedLeft (d.root q)).coeff (j : ℕ))
      (fun j : Fin 3 ↦ (-d.mixedIncomingTangent).coeff (j : ℕ)) 0 := by
  rw [hasDerivAt_pi]
  intro j
  have h₀ := (d.root_analyticAt 0).differentiableAt.hasDerivAt
  have h₃raw := (d.root_analyticAt 3).differentiableAt.hasDerivAt
  have h₃ := h₃raw.congr_deriv d.tied_firstJets.2.2.2
  have h₄ := (d.root_analyticAt 4).differentiableAt.hasDerivAt
  fin_cases j
  · have hraw := ((h₀.mul h₃).mul h₄).neg
    convert hraw using 1
    · funext q
      simp [sixNodeQuadraticGcdMixedLeft]
    · simp [d.root_zero, d.simple_firstJets.1] <;> ring
  · have hraw := ((h₀.mul h₃).add (h₀.mul h₄)).add
      (h₃.mul h₄)
    convert hraw using 1
    · funext q
      simp [sixNodeQuadraticGcdMixedLeft]
    · simp [d.root_zero, d.simple_firstJets.1] <;> ring
  · have hraw := ((h₀.add h₃).add h₄).neg
    convert hraw using 1
    · funext q
      simp [sixNodeQuadraticGcdMixedLeft]
    · simp [d.root_zero, d.simple_firstJets.1] <;> ring

/-- The two allocation directions are transverse.  This is the
coefficient-free first-jet form used to make the `(u,v)` block of the full
five-dimensional chart invertible. -/
theorem SixNodeQuadraticGcdSplitRootData.allocationTangents_linearCombination_eq_zero
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {x y : ℝ}
    (hlin : C x * d.sameIncomingTangent +
        C y * d.mixedIncomingTangent = 0) :
    x = 0 ∧ y = 0 := by
  apply polynomial_twoTiedAllocation_tangent_coefficients_eq_zero
    (A := X - C a) (r₀ := r₀) (r₁ := r₁)
    (c₀ := deriv (fun q ↦ d.root q 0) 0)
    (c₁ := deriv (fun q ↦ d.root q 2) 0)
    hr₀r₁
  · simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using hr₀a
  · simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using hr₁a
  · exact d.tied_firstJets.1
  · exact d.tied_firstJets.2.2.1
  · simpa only [sameIncomingTangent, mixedIncomingTangent] using hlin

/-! ## Factorisation-kernel membership -/

/-- The outgoing tangent paired with the same-allocation incoming tangent. -/
def SixNodeQuadraticGcdSplitRootData.sameOutgoingTangent
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    Polynomial ℝ :=
  (X - C b) *
    (C (deriv (fun q ↦ d.root q 0) 0) * (X - C r₁) +
      C (deriv (fun q ↦ d.root q 2) 0) * (X - C r₀))

/-- The outgoing tangent paired with the mixed-allocation incoming tangent. -/
def SixNodeQuadraticGcdSplitRootData.mixedOutgoingTangent
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    Polynomial ℝ :=
  (X - C b) *
    (C (deriv (fun q ↦ d.root q 0) 0) * (X - C r₁) -
      C (deriv (fun q ↦ d.root q 2) 0) * (X - C r₀))

theorem SixNodeQuadraticGcdSplitRootData.sameOutgoingTangent_natDegree_le_two
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.sameOutgoingTangent.natDegree ≤ 2 := by
  unfold sameOutgoingTangent
  have hout : (X - C b).natDegree ≤ 1 :=
    (isMonicOfDegree_X_sub_one b).natDegree_eq.le
  have h₀ : (C (deriv (fun q ↦ d.root q 0) 0) *
      (X - C r₁)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₁).natDegree_eq.le
  have h₁ : (C (deriv (fun q ↦ d.root q 2) 0) *
      (X - C r₀)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₀).natDegree_eq.le
  exact Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add hout
      ((Polynomial.natDegree_add_le _ _).trans (max_le h₀ h₁))).trans
        (by omega))

theorem SixNodeQuadraticGcdSplitRootData.mixedOutgoingTangent_natDegree_le_two
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.mixedOutgoingTangent.natDegree ≤ 2 := by
  unfold mixedOutgoingTangent
  have hout : (X - C b).natDegree ≤ 1 :=
    (isMonicOfDegree_X_sub_one b).natDegree_eq.le
  have h₀ : (C (deriv (fun q ↦ d.root q 0) 0) *
      (X - C r₁)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₁).natDegree_eq.le
  have h₁ : (C (deriv (fun q ↦ d.root q 2) 0) *
      (X - C r₀)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_sub_one r₀).natDegree_eq.le
  exact Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add hout
      ((Polynomial.natDegree_sub_le _ _).trans (max_le h₀ h₁))).trans
        (by omega))

/-- The same-allocation first jet is tangent to the proper quadratic-gcd
factorisation sheet. -/
theorem SixNodeQuadraticGcdSplitRootData.sameIncomingTangent_mem_factorizationKernel
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    let P := (X - C r₀) * (X - C r₁) * (X - C a)
    let Q := (X - C r₀) * (X - C r₁) * (X - C b)
    let p : SixNodeCubicCoefficientVariation :=
      ⟨-d.sameIncomingTangent,
        mem_degreeLT_three_of_natDegree_le_two
          (by simpa using d.sameIncomingTangent_natDegree_le_two)⟩
    p ∈ LinearMap.ker (sixNodeCubicFactorizationNormalMap P Q) := by
  dsimp only
  rw [mem_ker_sixNodeCubicFactorizationNormalMap_iff
    (((isMonicOfDegree_X_sub_one r₀).mul
      (isMonicOfDegree_X_sub_one r₁)).mul
        (isMonicOfDegree_X_sub_one a))
    (((isMonicOfDegree_X_sub_one r₀).mul
      (isMonicOfDegree_X_sub_one r₁)).mul
        (isMonicOfDegree_X_sub_one b))]
  let q : SixNodeCubicCoefficientVariation :=
    ⟨d.sameOutgoingTangent,
      mem_degreeLT_three_of_natDegree_le_two
        d.sameOutgoingTangent_natDegree_le_two⟩
  refine ⟨q, 0, ?_⟩
  dsimp only [q]
  unfold sameIncomingTangent sameOutgoingTangent
  ring_nf
  simp

/-- The mixed-allocation first jet is the second tangent direction of the
same factorisation sheet. -/
theorem SixNodeQuadraticGcdSplitRootData.mixedIncomingTangent_mem_factorizationKernel
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    let P := (X - C r₀) * (X - C r₁) * (X - C a)
    let Q := (X - C r₀) * (X - C r₁) * (X - C b)
    let p : SixNodeCubicCoefficientVariation :=
      ⟨-d.mixedIncomingTangent,
        mem_degreeLT_three_of_natDegree_le_two
          (by simpa using d.mixedIncomingTangent_natDegree_le_two)⟩
    p ∈ LinearMap.ker (sixNodeCubicFactorizationNormalMap P Q) := by
  dsimp only
  rw [mem_ker_sixNodeCubicFactorizationNormalMap_iff
    (((isMonicOfDegree_X_sub_one r₀).mul
      (isMonicOfDegree_X_sub_one r₁)).mul
        (isMonicOfDegree_X_sub_one a))
    (((isMonicOfDegree_X_sub_one r₀).mul
      (isMonicOfDegree_X_sub_one r₁)).mul
        (isMonicOfDegree_X_sub_one b))]
  let q : SixNodeCubicCoefficientVariation :=
    ⟨d.mixedOutgoingTangent,
      mem_degreeLT_three_of_natDegree_le_two
        d.mixedOutgoingTangent_natDegree_le_two⟩
  refine ⟨q, 0, ?_⟩
  dsimp only [q]
  unfold mixedIncomingTangent mixedOutgoingTangent
  ring_nf
  simp

end

end ProofProject
