module

public import ProofProject.SixNodeFactorUpdate
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section


/-!
# Six-node affine root-normal coordinates

This file contains the exact algebra behind the two root normals
`z_rho = U(rho)` and `z_sigma = U(sigma)`.  It does not use a local factor
splitting of the cubic pair, so common-root collisions of `P` and `Q` remain
allowed.  Uniform analytic estimates and collision promotion of quadratic
return jets are outside its scope.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- First column of multiplication by `D` followed by remainder modulo the
quadratic with roots `rho,sigma`, in root-evaluation coordinates. -/
def sixNodeRootNormalFirstColumn
    (D : Polynomial ℝ) (rho sigma t : ℝ) : ℝ :=
  D.eval rho * (t - sigma) / (rho - sigma)

/-- Second column of multiplication by `D` followed by remainder modulo the
quadratic with roots `rho,sigma`, in root-evaluation coordinates. -/
def sixNodeRootNormalSecondColumn
    (D : Polynomial ℝ) (rho sigma t : ℝ) : ℝ :=
  D.eval sigma * (t - rho) / (sigma - rho)

/-- Taking a monic remainder does not change evaluation at a root of the
divisor. -/
theorem sixNodeFactorRemainder_eval_of_root
    {K F : Polynomial ℝ} {x : ℝ} (hx : K.eval x = 0) :
    (sixNodeFactorRemainder K F).eval x = F.eval x := by
  unfold sixNodeFactorRemainder
  rw [Polynomial.modByMonic_eq_sub_mul_div, Polynomial.eval_sub,
    Polynomial.eval_mul, hx, zero_mul, sub_zero]

theorem sixNodeFactorRemainder_natDegree_le_one
    {K F : Polynomial ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2) :
    (sixNodeFactorRemainder K F).natDegree ≤ 1 := by
  have hKneone : K ≠ 1 := by
    intro hKone
    have := hK.natDegree_eq
    rw [hKone, Polynomial.natDegree_one] at this
    omega
  have hlt := Polynomial.natDegree_modByMonic_lt F hK.monic hKneone
  rw [hK.natDegree_eq] at hlt
  exact Nat.le_of_lt_succ hlt

/-- An affine polynomial is recovered from its values at two distinct
points. -/
theorem affinePolynomial_eq_of_two_evals
    {R : Polynomial ℝ} (hR : R.natDegree ≤ 1)
    {rho sigma : ℝ} (hne : rho ≠ sigma) :
    R = Polynomial.C (R.eval rho / (rho - sigma)) *
          (Polynomial.X - Polynomial.C sigma) +
        Polynomial.C (R.eval sigma / (sigma - rho)) *
          (Polynomial.X - Polynomial.C rho) := by
  let S := Polynomial.C (R.eval rho / (rho - sigma)) *
          (Polynomial.X - Polynomial.C sigma) +
        Polynomial.C (R.eval sigma / (sigma - rho)) *
          (Polynomial.X - Polynomial.C rho)
  have hS : S.natDegree ≤ 1 := by
    dsimp [S]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_sub_C_le sigma)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_sub_C_le rho)
  have hf : Function.Injective (![rho, sigma] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have heval : ∀ i : Fin 2, R.eval (![rho, sigma] i) =
      S.eval (![rho, sigma] i) := by
    intro i
    fin_cases i
    · dsimp [S]
      simp only [Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, sub_self, mul_zero, add_zero]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hne)).symm
    · dsimp [S]
      simp only [Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, sub_self, mul_zero, zero_add]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)).symm
  change R = S
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq R S hf heval
  change max R.natDegree S.natDegree < 2
  omega

/-- Exact interpolation formula for `rem_K(D U)` in the two root normals. -/
theorem sixNodeFactorRemainder_eq_rootNormals
    {K D U : Polynomial ℝ} {rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma) :
    sixNodeFactorRemainder K (D * U) =
      Polynomial.C
          (D.eval rho * U.eval rho / (rho - sigma)) *
            (Polynomial.X - Polynomial.C sigma) +
        Polynomial.C
          (D.eval sigma * U.eval sigma / (sigma - rho)) *
            (Polynomial.X - Polynomial.C rho) := by
  have hrho : K.eval rho = 0 := by
    rw [hKfac]
    simp
  have hsigma : K.eval sigma = 0 := by
    rw [hKfac]
    simp
  have hinterp := affinePolynomial_eq_of_two_evals
    (R := sixNodeFactorRemainder K (D * U))
    (sixNodeFactorRemainder_natDegree_le_one (F := D * U) hK) hne
  rw [sixNodeFactorRemainder_eval_of_root hrho,
    sixNodeFactorRemainder_eval_of_root hsigma] at hinterp
  simpa only [Polynomial.eval_mul] using hinterp

/-- Evaluation form of the two-column root-normal matrix. -/
theorem sixNodeFactorRemainder_eval_rootNormals
    {K D U : Polynomial ℝ} {rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma) (t : ℝ) :
    (sixNodeFactorRemainder K (D * U)).eval t =
      sixNodeRootNormalFirstColumn D rho sigma t * U.eval rho +
        sixNodeRootNormalSecondColumn D rho sigma t * U.eval sigma := by
  rw [sixNodeFactorRemainder_eq_rootNormals hK hKfac hne]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  unfold sixNodeRootNormalFirstColumn sixNodeRootNormalSecondColumn
  ring

/-- The exact factor update, evaluated at an arbitrary point, is the same
two-column matrix scaled by `-1/H₁`. -/
theorem sixNode_factorUpdate_eval_rootNormals
    {P Q D K K₁ U : Polynomial ℝ} {H₁ rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hK₁ : Polynomial.IsMonicOfDegree K₁ 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + Polynomial.C H₁ * K₁)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma) (t : ℝ) :
    (K₁ - K).eval t = -(1 / H₁) *
      (sixNodeRootNormalFirstColumn D rho sigma t * U.eval rho +
        sixNodeRootNormalSecondColumn D rho sigma t * U.eval sigma) := by
  have hup := sixNode_factor_update hK hK₁ hH₁ hfactor
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval t) hup
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at heval
  rw [sixNodeFactorRemainder_eval_rootNormals hK hKfac hne t] at heval
  simpa using heval

/-- Exact first-root increment in the normal `U(rho)`.  Only the displayed
cross-root denominator is required to be nonzero. -/
theorem sixNode_firstRoot_increment_rootNormal
    {P Q D K K₁ U : Polynomial ℝ} {H₁ rho sigma rho₁ sigma₁ : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hK₁ : Polynomial.IsMonicOfDegree K₁ 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + Polynomial.C H₁ * K₁)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hK₁fac : K₁ = (Polynomial.X - Polynomial.C rho₁) *
      (Polynomial.X - Polynomial.C sigma₁))
    (hcross : rho ≠ sigma₁) :
    rho₁ - rho = D.eval rho * U.eval rho /
      (H₁ * (rho - sigma₁)) := by
  have h := sixNode_firstRoot_increment hK hK₁ hH₁ hfactor
    hKfac hK₁fac hcross
  have hrho : K.eval rho = 0 := by
    rw [hKfac]
    simp
  rw [sixNodeFactorRemainder_eval_of_root hrho,
    Polynomial.eval_mul] at h
  exact h

/-- Exact second-root increment in the normal `U(sigma)`. -/
theorem sixNode_secondRoot_increment_rootNormal
    {P Q D K K₁ U : Polynomial ℝ} {H₁ rho sigma rho₁ sigma₁ : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hK₁ : Polynomial.IsMonicOfDegree K₁ 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + Polynomial.C H₁ * K₁)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hK₁fac : K₁ = (Polynomial.X - Polynomial.C rho₁) *
      (Polynomial.X - Polynomial.C sigma₁))
    (hcross : sigma ≠ rho₁) :
    sigma₁ - sigma = D.eval sigma * U.eval sigma /
      (H₁ * (sigma - rho₁)) := by
  have h := sixNode_secondRoot_increment hK hK₁ hH₁ hfactor
    hKfac hK₁fac hcross
  have hsigma : K.eval sigma = 0 := by
    rw [hKfac]
    simp
  rw [sixNodeFactorRemainder_eval_of_root hsigma,
    Polynomial.eval_mul] at h
  exact h

/-- Changing both roots of a monic quadratic has two linear displacement
terms and exactly one quadratic cross term. -/
theorem monicQuadratic_rootIncrement_crossTerm
    (rho sigma rho₁ sigma₁ : ℝ) :
    (Polynomial.X - Polynomial.C rho₁) *
          (Polynomial.X - Polynomial.C sigma₁) -
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma) =
      -Polynomial.C (rho₁ - rho) * (Polynomial.X - Polynomial.C sigma) -
        Polynomial.C (sigma₁ - sigma) * (Polynomial.X - Polynomial.C rho) +
          Polynomial.C ((rho₁ - rho) * (sigma₁ - sigma)) := by
  simp only [map_sub, map_mul]
  ring

theorem sixNode_quadraticUpdate_crossTerm
    {K K₁ : Polynomial ℝ} {rho sigma rho₁ sigma₁ : ℝ}
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hK₁fac : K₁ = (Polynomial.X - Polynomial.C rho₁) *
      (Polynomial.X - Polynomial.C sigma₁)) :
    K₁ - K =
      -Polynomial.C (rho₁ - rho) * (Polynomial.X - Polynomial.C sigma) -
        Polynomial.C (sigma₁ - sigma) * (Polynomial.X - Polynomial.C rho) +
          Polynomial.C ((rho₁ - rho) * (sigma₁ - sigma)) := by
  rw [hKfac, hK₁fac]
  exact monicQuadratic_rootIncrement_crossTerm rho sigma rho₁ sigma₁

/-- Qualitative invertibility of multiplication by `D` modulo `K` in the
two root-normal coordinates. -/
theorem sixNodeFactorRemainder_eq_zero_iff_rootNormals
    {K D U : Polynomial ℝ} {rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma)
    (hDrho : D.eval rho ≠ 0) (hDsigma : D.eval sigma ≠ 0) :
    sixNodeFactorRemainder K (D * U) = 0 ↔
      U.eval rho = 0 ∧ U.eval sigma = 0 := by
  have hrho : K.eval rho = 0 := by
    rw [hKfac]
    simp
  have hsigma : K.eval sigma = 0 := by
    rw [hKfac]
    simp
  constructor
  · intro hzero
    constructor
    · have heval := sixNodeFactorRemainder_eval_of_root
          (F := D * U) hrho
      rw [hzero] at heval
      simp only [Polynomial.eval_zero, Polynomial.eval_mul] at heval
      exact (mul_eq_zero.mp heval.symm).resolve_left hDrho
    · have heval := sixNodeFactorRemainder_eval_of_root
          (F := D * U) hsigma
      rw [hzero] at heval
      simp only [Polynomial.eval_zero, Polynomial.eval_mul] at heval
      exact (mul_eq_zero.mp heval.symm).resolve_left hDsigma
  · rintro ⟨hzrho, hzsigma⟩
    have hinterp := sixNodeFactorRemainder_eq_rootNormals hK hKfac hne
      (D := D) (U := U)
    rw [hzrho, hzsigma] at hinterp
    simpa using hinterp

/-- Exact quadratic-form identity obtained by evaluating the two root-normal
columns on six spectral nodes. -/
theorem sixNode_rootNormal_weightedSquare_eq
    (lam weight : Fin 6 → ℝ)
    {K D U : Polynomial ℝ} {rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma) :
    (∑ i : Fin 6, weight i *
        (sixNodeFactorRemainder K (D * U)).eval (lam i) ^ 2) =
      ∑ i : Fin 6, weight i *
        (sixNodeRootNormalFirstColumn D rho sigma (lam i) * U.eval rho +
          sixNodeRootNormalSecondColumn D rho sigma (lam i) * U.eval sigma) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [sixNodeFactorRemainder_eval_rootNormals hK hKfac hne]

/-- With positive evaluation weights, the preceding root-normal quadratic
form is positive away from the origin.  This is the exact qualitative core of
chord coercivity; a uniform lower eigenvalue additionally needs compactness. -/
theorem sixNode_rootNormal_weightedSquare_pos
    {lam weight : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hweight : ∀ i, 0 < weight i)
    {K D U : Polynomial ℝ} {rho sigma : ℝ}
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hne : rho ≠ sigma)
    (hDrho : D.eval rho ≠ 0) (hDsigma : D.eval sigma ≠ 0)
    (hnormal : U.eval rho ≠ 0 ∨ U.eval sigma ≠ 0) :
    0 < ∑ i : Fin 6, weight i *
      (sixNodeFactorRemainder K (D * U)).eval (lam i) ^ 2 := by
  let R := sixNodeFactorRemainder K (D * U)
  have hRne : R ≠ 0 := by
    intro hRzero
    have hz := (sixNodeFactorRemainder_eq_zero_iff_rootNormals
      hK hKfac hne hDrho hDsigma).mp hRzero
    exact hnormal.elim (fun h ↦ h hz.1) (fun h ↦ h hz.2)
  have hexists : ∃ i : Fin 6, R.eval (lam i) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hRne
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hlam hnone
    have hRdeg : R.natDegree ≤ 1 :=
      sixNodeFactorRemainder_natDegree_le_one (F := D * U) hK
    simpa using hRdeg.trans_lt (by omega)
  obtain ⟨i, hi⟩ := hexists
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hweight j).le (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ i,
      mul_pos (hweight i) (sq_pos_of_ne_zero hi)⟩

/-- The five-node/six-node boundary coordinates of five-node estimates are another
orientation of the same two-point interpolation formula. -/
theorem affinePolynomial_eq_boundaryCoordinates
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {theta alpha : ℝ} (hne : theta ≠ alpha) :
    U = Polynomial.C ((-U.eval theta) / (alpha - theta)) *
          (Polynomial.X - Polynomial.C alpha) -
        Polynomial.C ((-U.eval alpha) / (alpha - theta)) *
          (Polynomial.X - Polynomial.C theta) := by
  have h := affinePolynomial_eq_of_two_evals hU hne
  have ha : U.eval theta / (theta - alpha) =
      (-U.eval theta) / (alpha - theta) := by
    field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
    ring
  have hb : U.eval alpha / (alpha - theta) =
      -((-U.eval alpha) / (alpha - theta)) := by ring
  calc
    U = Polynomial.C (U.eval theta / (theta - alpha)) *
          (Polynomial.X - Polynomial.C alpha) +
        Polynomial.C (U.eval alpha / (alpha - theta)) *
          (Polynomial.X - Polynomial.C theta) := h
    _ = Polynomial.C ((-U.eval theta) / (alpha - theta)) *
          (Polynomial.X - Polynomial.C alpha) -
        Polynomial.C ((-U.eval alpha) / (alpha - theta)) *
          (Polynomial.X - Polynomial.C theta) := by
      rw [ha, hb]
      simp only [map_neg]
      ring

/-- Exact punctured six-to-five coordinate relation
`q = e + (alpha-sigma)/(g*Delta) * a` from the six-node estimates. -/
theorem affinePolynomial_boundaryRootNormal
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {theta alpha sigma : ℝ}
    (hThetaAlpha : theta ≠ alpha) (hSigmaTheta : sigma ≠ theta) :
    -U.eval sigma / (sigma - theta) =
      (-U.eval alpha) / (alpha - theta) +
        (alpha - sigma) / ((alpha - theta) * (sigma - theta)) *
          (-U.eval theta) := by
  have hpoly := affinePolynomial_eq_boundaryCoordinates hU hThetaAlpha
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval sigma) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at heval
  rw [heval]
  field_simp [sub_ne_zero.mpr hThetaAlpha,
    sub_ne_zero.mpr hThetaAlpha.symm, sub_ne_zero.mpr hSigmaTheta]
  ring

end

end ProofProject
